/* Scientific relationships recorded in the catalogue. */
(function () {
  'use strict';
  window.KG = window.KG || {};
  window.KG.science = function ({ sky, id, tr, limit }) {
    const theories = (sky && sky.theories) || [];
    const byId = new Map(theories.map(t => [t.id, t]));
    const parent = new Map();
    theories.forEach(t => (t.propositions || []).forEach(p => parent.set(p.id, t.id)));
    const focus = byId.has(id) ? id : parent.get(id);
    const translate = tr || ((zh, en) => en);
    if (!focus) return { nodes: [], edges: [], title: translate('科学关系', 'Scientific relations'), summary: translate('未找到理论', 'Theory not found'), details: [], legend: [] };
    const kinds = ['depends', 'generalizes', 'approximates', 'equivalent'];
    const all = [];
    theories.forEach(t => kinds.forEach(kind => (t[kind] || []).forEach(target => {
      if (!byId.has(target) || target === t.id) return;
      all.push({ from: t.id, to: target, kind });
    })));
    const neighbours = new Map(theories.map(t => [t.id, new Set()]));
    all.forEach(e => { neighbours.get(e.from).add(e.to); neighbours.get(e.to).add(e.from); });
    const direct = [...neighbours.get(focus)].sort();
    const second = new Set();
    direct.forEach(n => neighbours.get(n).forEach(x => { if (x !== focus && !neighbours.get(focus).has(x)) second.add(x); }));
    const max = Math.max(1, Math.min(22, Number.isFinite(limit) ? Math.floor(limit) : 22));
    const chosen = [focus, ...direct, ...[...second].sort()].slice(0, max);
    const selected = new Set(chosen);
    const edges = all.filter(e => selected.has(e.from) && selected.has(e.to));
    const nodes = chosen.map((key, i) => {
      let x = 500, y = 325;
      if (i) {
        const ring = i <= 8 ? 1 : 2;
        const start = ring === 1 ? 1 : 9;
        const count = ring === 1 ? Math.min(8, chosen.length - 1) : chosen.length - 9;
        const angle = -Math.PI / 2 + 2 * Math.PI * (i - start) / count + (ring === 2 ? 0.12 : 0.21);
        const offset = Math.sin(i * 2.4) * 20;
        x += Math.cos(angle) * ((ring === 1 ? 220 : 405) + offset);
        y += Math.sin(angle) * ((ring === 1 ? 150 : 270) + offset * .45);
      }
      const t = byId.get(key);
      return { id: key, x: Math.round(x), y: Math.round(y), label: key, kind: 'theory', focus: key === focus, title: t.name || key };
    });
    const total = 1 + direct.length + second.size;
    return { nodes, edges,
      groups: [direct, [...second].sort()].map((ids,i) => ({
        label:i ? translate('相隔两步','Two steps away') : translate('直接相连','Direct neighbours'),
        rows:ids.map(id => ({id, name:byId.get(id).name}))
      })), title: byId.get(focus).name || focus,
      summary: translate(`显示 ${chosen.length} 个理论、${edges.length} 条关系`, `${chosen.length} theories · ${edges.length} relations`),
      details: [translate(`直接相连 ${direct.length} 个；两跳范围共 ${total} 个`, `${direct.length} direct neighbours; ${total} theories within two hops`), ...(total > chosen.length ? [translate(`限额内显示 ${chosen.length} 个`, `Showing ${chosen.length} within the limit`)] : [])],
      legend: kinds.filter(k => edges.some(e => e.kind === k)) };
  };
})();
