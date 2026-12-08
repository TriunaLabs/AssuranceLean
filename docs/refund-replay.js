(() => {
  const picker = document.querySelector('#refund-run');
  const chart = document.querySelector('#refund-chart');
  const boundaries = document.querySelector('#refund-boundaries');
  const verbs = {book: 'booked', refuse: 'refused', replay: 'replayed'};
  function el(tag, text) {
    const node = document.createElement(tag);
    node.textContent = text;
    return node;
  }
  function step(title, total, baseline, cap) {
    const row = document.createElement('div');
    row.className = 'refund-step';
    const bar = document.createElement('div');
    bar.className = 'refund-bar';
    bar.setAttribute('aria-hidden', 'true');
    for (const [style, units] of [['refund-prior', baseline], ['refund-new', total - baseline]]) {
      const segment = document.createElement('span');
      segment.className = style;
      segment.style.width = (100 * units / cap) + '%';
      bar.append(segment);
    }
    row.append(el('strong', title), el('small', total + ' refunded · ' + (cap - total) + ' remaining'), bar);
    return row;
  }
  function render() {
    const run = refundControls.races[picker.value];
    const cap = run.final.captured;
    const baseline = run.opening.after;
    const steps = [step('Before either request', baseline, baseline, cap)];
    for (const r of run.requests) {
      steps.push(step(r.id + ' requests ' + r.units + ' · ' + verbs[r.decision], r.after, baseline, cap));
    }
    const final = el('p', 'Committed rows: ' + run.final.rows.map(row => row.id + ' (' + row.units + ')').join(', ') + '.');
    final.className = 'refund-final';
    chart.replaceChildren(...steps, final);
  }
  for (const r of refundControls.boundaries.requests) {
    boundaries.append(el('li', r.capture + ' / ' + r.id + ' · ' + r.units + ' units · ' +
      verbs[r.decision] + ' · total ' + r.before + ' → ' + r.after));
  }
  picker.addEventListener('change', render);
  render();
})();
