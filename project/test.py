#!/usr/bin/env python3
"""Run actual native tests, or explicitly report a toolchain blocker."""
import argparse, json, re, shutil, subprocess, sys, unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parent
ALLOWED={'propext','Quot.sound','Classical.choice'}
EXPORTS={'Assurance.compose','Assurance.trace_preserves','Assurance.Payment.charge_safe',
         'Assurance.Payment.verifiedPayment','twiceVerified','Assurance.gate','exampleReusable',
         'incrementCorrect','Assurance.Payment.Workflow.execute_iff',
         'Assurance.Payment.Workflow.refines_verifiedPayment',
         'AssuranceLib.accepted_guard',
         'Assurance.Payment.Workflow.payment_guard',
         'Assurance.Deployment.accept_iff',
         'Assurance.Deployment.request_guard','Assurance.Deployment.reachable_sound',
         'Assurance.Deployment.rejected_stays_empty','Assurance.Deployment.accepted_stays_one',
         'Assurance.Deployment.plan_creates_iff','Assurance.Deployment.fresh_plan_refines_commit',
         'Assurance.Deployment.journal_complete'}

# Lean 4.35.0 diagnostics. An unrelated error in the right file must fail the run.
NEGATIVE_DIAGNOSTICS = {
    'DuplicateCharge': ('Tactic `decide`', 'audit := true', '[Effect.charge, Effect.audit, Effect.charge, Effect.audit]', 'isSome', 'is false'),
    'MissingAudit': ('Tactic `decide`', 'audit := true', '[Effect.charge]', 'isSome', 'is false'),
    'UnauthorizedEffect': ('Tactic `decide`', 'audit := false', '[Effect.charge, Effect.audit]', 'isSome', 'is false'),
    'Expired': ('Tactic `decide`', 'expires := 20', 'snapshot := 3 } 20', 'is false'),
    'FalseGuarantee': ('Tactic `rfl` failed', '⊢ n = n + 1'),
    'HiddenEffect': ('Tactic `decide`', 'authorized := false', 'effects := ["charge"]', 'is false'),
    'IncompatibleSkill': ('Tactic `decide`', '0 > 0', 'is false'),
    'ScopeArtifact': ('Type mismatch', 'Permit p 1 7 3', 'Permit p 1 8 3'),
    'ScopeSnapshot': ('Type mismatch', 'Permit p 1 7 3', 'Permit p 1 7 4'),
    'Sorry': ('declaration uses `sorry`',),
    'UndeclaredEffect': ('Tactic `decide`', '["debug", "audit"] = ["audit"]', 'is false'),
    'WrongTenant': ('Type mismatch', 'Permit p 1 7 3', 'Permit p 2 7 3'),
}

def audit(output, expected):
    found={}
    for m in re.finditer(r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",output):
        name=m[1]
        if name in found: raise ValueError('duplicate audit: '+name)
        found[name]={x.strip() for x in (m[3] or '').split(',') if x.strip()}
    if set(found)!=set(expected): raise ValueError(f'audit scope mismatch: {set(found)} vs {set(expected)}')
    for name, axioms in found.items():
        if axioms-ALLOWED: raise ValueError(f'{name} forbidden axioms: {axioms-ALLOWED}')
    return found

class AuditTests(unittest.TestCase):
    def test_empty(self): self.assertEqual(audit("'x' does not depend on any axioms", {'x'}),{'x':set()})
    def test_standard(self): self.assertEqual(audit("'x' depends on axioms: [propext,\n Quot.sound]",{'x'}),{'x':{'propext','Quot.sound'}})
    def test_custom(self):
        with self.assertRaises(ValueError): audit("'x' depends on axioms: [externalOracle]",{'x'})
    def test_sorry(self):
        with self.assertRaises(ValueError): audit("'x' depends on axioms: [sorryAx]",{'x'})
    def test_missing(self):
        with self.assertRaises(ValueError): audit('',{'x'})
    def test_duplicate(self):
        with self.assertRaises(ValueError): audit("'x' does not depend on any axioms\n'x' does not depend on any axioms",{'x'})
    def test_extra(self):
        with self.assertRaises(ValueError): audit("'x' does not depend on any axioms\n'y' does not depend on any axioms",{'x'})


def native(results_path):
    results=[]
    last_command={}
    def record(name,status,**extra):
        results.append(dict(name=name,status=status,**last_command,**extra)); print(name,status,flush=True)
    def save():
        with results_path.open('x',encoding='utf-8') as f:
            f.write(json.dumps(results,indent=2)+'\n')
    def run(args):
        try:
            r=subprocess.run(args,cwd=ROOT,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                             timeout=1800 if args[0]==sys.executable else 180)
            rc,out=r.returncode,r.stdout
        except (OSError,subprocess.TimeoutExpired) as e: rc,out=-1,str(e)
        last_command.update(command=args,returncode=rc)
        return rc,out
    if not shutil.which('lake') or not shutil.which('lean'):
        record('Lean/Lake toolchain','BLOCKED',detail='lean or lake missing from PATH')
        save(); return 2
    rc,out=run(['lake','env','lean','--version'])
    pinned=rc==0 and 'version 4.35.0,' in out
    record('toolchain','PASS' if pinned else 'BLOCKED',output=out)
    if not pinned: save(); return 2
    rc,out=run(['lake','build']); record('library build','PASS' if rc==0 else 'FAIL',output=out)
    if rc: save(); return 1
    rc,out=run([sys.executable,'-X','utf8','-B','release_test.py'])
    record('increment statement regression','PASS' if rc==0 else 'FAIL',output=out)
    rc,out=run(['lake','env','lean','Tests/Positive.lean']); record('positive fixture','PASS' if rc==0 else 'FAIL',output=out)
    if rc: save(); return 1
    try:
        found=audit(out,EXPORTS)
        record('export axiom audit','PASS',axioms={n:sorted(v) for n,v in found.items()})
    except ValueError as e: record('export axiom audit','FAIL',detail=str(e))
    rc,out=run(['lake','env','lean','Tests/Deployment.lean'])
    record('deployment controls','PASS' if rc==0 else 'FAIL',output=out)
    rc,out=run(['lake','env','lean','Tests/LanguageControls.lean'])
    record('language extension controls','PASS' if rc==0 else 'FAIL',output=out)
    rc,out=run(['lake','env','lean','Tests/RequirementSetControls.lean'])
    record('requirement set controls','PASS' if rc==0 else 'FAIL',output=out)
    fixtures=sorted((ROOT/'Tests/negative').glob('*.lean'))
    if {p.stem for p in fixtures} != set(NEGATIVE_DIAGNOSTICS) | {'CustomAxiom'}:
        results.append(dict(name='negative fixture inventory',status='FAIL',files=[p.name for p in fixtures]))
        save(); return 1
    for p in fixtures:
        rc,out=run(['lake','env','lean',str(p.relative_to(ROOT))])
        if p.stem=='CustomAxiom':
            ok=False
            detail='expected rejection for externalOracle'
            if rc==0:
                try: audit(out,{'untrustedExport'})
                except ValueError as e:
                    detail=str(e)
                    ok=detail=="untrustedExport forbidden axioms: {'externalOracle'}"
            record(p.stem,'PASS' if ok else 'FAIL',output=out,audit=detail)
        else:
            location=re.escape(p.name)+r':\d+:\d+: error: '
            ok=(rc==1 and len(re.findall(r': error:',out))==1 and re.search(location,out)
                and all(text in out for text in NEGATIVE_DIAGNOSTICS[p.stem]))
            record(p.stem,'PASS' if ok else 'FAIL',output=out)
    save(); return int(any(r['status']!='PASS' for r in results))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--self-test',action='store_true')
    ap.add_argument('--results',type=Path,default=ROOT/'native_results.json',
                    help='new JSON results file (existing reports are preserved)')
    args=ap.parse_args()
    if args.self_test: unittest.main(argv=[sys.argv[0]],verbosity=2)
    elif args.results.exists(): ap.error('choose a fresh --results path')
    else: sys.exit(native(args.results))
