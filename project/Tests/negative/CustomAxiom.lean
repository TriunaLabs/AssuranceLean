import AssuranceLean
axiom externalOracle : False
theorem untrustedExport : False := externalOracle
#print axioms untrustedExport
