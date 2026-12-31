'use strict'
const assert = require('node:assert/strict')
const fs = require('node:fs')
const { ReviewView, hash } = require('./view')
const file = 'service.py'
for (const path of process.argv.slice(2)) {
  const p = JSON.parse(fs.readFileSync(path, 'utf8'))
  const review = new ReviewView()
  const omitted = p.profile === 'research' ? 'authorized and ' : 'observed and '
  const text = 'def debit(authorized, same_tenant, current, observed, used):\n' +
    '    return authorized and same_tenant and current and observed and not used\n'.replace(omitted, '')
  assert.equal(p.files[file], hash(text))
  review.load(p)
  assert.equal(review.inspect(file, text, false).inline.length, 1)
  assert.equal(review.inspect(file, text + '# edit', true).inline.length, 0)
  assert.equal(review.inspect(file, text, false).state, 'stale')
  assert.equal(review.inspect(file, text, false).inline.length, 0)
  assert(review.tree().some(s => s.includes('guard-mismatch')))
  assert.throws(() => review.load(p))
  assert.throws(() => review.load({...p, authority: true}))
  console.log(p.profile, 'diagnostic withdrawal and undo checked')
}
