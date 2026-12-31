'use strict'
const crypto = require('node:crypto')
const hash = text => crypto.createHash('sha256').update(text, 'utf8').digest('hex')

class ReviewView {
  constructor() {
    this.packet = null
    this.stale = false
    this.history = []
  }
  load(packet) {
    if (packet.schema !== 'codeguard-view/1' || packet.authority !== false ||
        !/^[a-f0-9]{64}$/.test(packet.snapshot) || !Array.isArray(packet.findings) ||
        packet.findings.length > 80 || !packet.files || !packet.coverage) throw Error('Invalid advisory view')
    if (this.packet && this.packet.snapshot === packet.snapshot && this.stale) {
      throw Error('A new CodeGuard review is required')
    }
    this.packet = packet
    this.stale = this.history.includes(packet.snapshot)
  }
  edit() {
    if (this.packet && !this.stale) this.history.push(this.packet.snapshot)
    this.stale = true
  }
  inspect(path, text, dirty) {
    const p = this.packet
    if (!p || !Object.hasOwn(p.files, path)) return { state: 'unknown', inline: [] }
    const same = hash(text) === p.files[path]
    if (!same || dirty) this.edit()
    const lines = text.split(/\r?\n/)
    const inline = this.stale ? [] : p.findings.filter(f =>
      f.side === 'candidate' && f.path === path && Number.isInteger(f.line) && Number.isInteger(f.end) &&
      f.line > 0 && f.end >= f.line && f.end <= lines.length &&
      hash(lines.slice(f.line - 1, f.end).join('\n')) === f.anchor)
    return { state: this.stale ? 'stale' : 'byte match', inline }
  }
  tree() {
    const p = this.packet
    if (!p) return ['Load a CodeGuard advisory report']
    const label = this.stale ? 'Stale history' : 'Historical CI result'
    return [label + ' · ' + p.status, p.profile + ' · ' + p.requirement,
      'Revision · ' + p.merge, ...Object.entries(p.coverage).map(([k,v]) => k + ' · ' + v),
      ...p.findings.map(f => f.path + ':' + f.line + ' · ' + f.rule),
      p.route.join(' → '), p.challenge, 'Affected · ' + p.affected.join(' → '),
      'Proposal · restore the required checks and request a fresh CI run',
      'Replay · python -B project/validate_codeguard.py OUT --source AL02',
      'Guide · project/CODEGUARD.md']
  }
}
module.exports = { ReviewView, hash }
