'use strict'
const vscode = require('vscode')
const { ReviewView } = require('./view')

exports.activate = function activate(context) {
  const view = new ReviewView()
  const diagnostics = vscode.languages.createDiagnosticCollection('assurancelean-codeguard')
  const changed = new vscode.EventEmitter()
  const provider = {
    onDidChangeTreeData: changed.event,
    getChildren: item => item ? [] : view.tree().map(label => new vscode.TreeItem(String(label))),
    getTreeItem: item => item
  }
  function refresh() {
    diagnostics.clear()
    const folders = vscode.workspace.workspaceFolders || []
    if (folders.length !== 1) view.edit()
    for (const doc of vscode.workspace.textDocuments) {
      if (doc.uri.scheme !== 'file' || !vscode.workspace.getWorkspaceFolder(doc.uri)) continue
      const file = vscode.workspace.asRelativePath(doc.uri, false).replaceAll('\\', '/')
      const result = view.inspect(file, doc.getText(), doc.isDirty)
      if (result.inline.length) diagnostics.set(doc.uri, result.inline.map(f => {
        const range = new vscode.Range(f.line - 1, 0, f.end - 1, doc.lineAt(f.end - 1).text.length)
        const d = new vscode.Diagnostic(range, f.rule + ' · ' + view.packet.requirement +
          ' · byte match only, request fresh review', vscode.DiagnosticSeverity.Warning)
        d.source = 'CodeGuard advisory'
        return d
      }))
    }
    if (view.stale) diagnostics.clear()
    changed.fire(undefined)
  }
  const invalidate = () => { view.edit(); refresh() }
  context.subscriptions.push(diagnostics, changed,
    vscode.window.registerTreeDataProvider('assuranceleanReview', provider),
    vscode.workspace.onDidChangeTextDocument(e => {
      if (e.contentChanges.length && vscode.workspace.getWorkspaceFolder(e.document.uri)) invalidate()
    }),
    vscode.workspace.onDidOpenTextDocument(refresh),
    vscode.workspace.onDidChangeWorkspaceFolders(invalidate),
    vscode.commands.registerCommand('assurancelean.loadReview', async () => {
      const files = await vscode.window.showOpenDialog({canSelectMany: false, filters: {JSON: ['json']}})
      if (!files || files[0].scheme !== 'file') return
      try {
        if ((await vscode.workspace.fs.stat(files[0])).size > 131072) throw Error('Too large')
        view.load(JSON.parse(Buffer.from(await vscode.workspace.fs.readFile(files[0])).toString('utf8')))
        refresh()
      } catch {
        invalidate()
        vscode.window.showWarningMessage('Could not load a fresh CodeGuard advisory report.')
      }
    }))
}
