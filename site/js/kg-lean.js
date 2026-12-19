// A local neighbourhood of direct references recorded in the compiled snapshot.
window.KG = window.KG || {};
window.KG.lean = (() => {
  const snapshots = new WeakMap();
  const leaf = name => name.slice(name.lastIndexOf('.') + 1);
  const shorten = (name, max) => name.length > max ? name.slice(0, max - 1) + '…' : name;

  function index(sky, proof) {
    const saved = snapshots.get(proof);
    if (saved?.sky === sky) return saved;
    const aliases = new Map();
    const byProposition = new Map();
    const byTheory = new Map();
    for (const theory of sky.theories) {
      for (const prop of theory.propositions || []) {
        const name = prop.lean;
        if (prop.retired || !name || proof.propositionRoots?.[prop.id] !== name ||
            !proof.roots?.[theory.id]?.includes(name) || !Object.hasOwn(proof.nodes, name)) continue;
        const record = {id: prop.id, name};
        byProposition.set(prop.id, record);
        if (!byTheory.has(theory.id)) byTheory.set(theory.id, record);
        if (!aliases.has(name)) aliases.set(name, []);
        aliases.get(name).push(prop.id);
      }
    }
    const callers = new Map();
    for (const [name, node] of Object.entries(proof.nodes)) {
      for (const ref of new Set(node.deps)) {
        if (ref === name || !Object.hasOwn(proof.nodes, ref)) continue;
        if (!callers.has(ref)) callers.set(ref, []);
        callers.get(ref).push(name);
      }
    }
    const result = {sky, aliases, byProposition, byTheory, callers};
    snapshots.set(proof, result);
    return result;
  }

  function column(names, side, makeNode) {
    // The inner column is closest to the declaration, and gets the first six results.
    return names.map((name, i) => {
      const offset = i < 6 ? 210 : 395;
      const count = i < 6 ? Math.min(names.length, 6) : names.length - 6;
      const step = count > 1 ? Math.min(94, 500 / (count - 1)) : 0;
      return makeNode(name, 500 + side * offset, 325 + ((i % 6) - (count - 1) / 2) * step);
    });
  }

  return function lean({sky, proof, id, tr, limit = 22}) {
    const title = tr('Lean 编译引用', 'Lean compiled references');
    const empty = summary => ({nodes: [], edges: [], title, summary, details: [], legend: []});
    if (proof === false) return empty(tr('无法载入编译快照。', 'Could not load the compiled snapshot.'));
    if (!proof?.nodes) return empty(tr('正在载入编译快照…', 'Loading the compiled snapshot…'));
    const {aliases, byTheory, byProposition, callers} = index(sky, proof);
    const selected = byProposition.get(id) || byTheory.get(id);
    const name = selected?.name ?? (id?.startsWith('lean:') ? id.slice(5) : '');
    if (!Object.hasOwn(proof.nodes, name)) {
      return empty(tr('该条目暂无精确匹配的编译声明。', 'No exactly matching compiled declaration for this entry.'));
    }
    function makeNode(fullName, x, y, focus = false) {
      const ids = aliases.get(fullName) || [];
      const prop = (focus && selected?.id) || ids[0];
      const declaration = proof.nodes[fullName];
      const note = declaration.truncated ? tr('引用有省略', 'References truncated') : '';
      return {
        id: prop || 'lean:' + fullName, x, y, focus, kind: prop ? 'prop' : 'helper',
        label: shorten(prop || leaf(fullName), 16),
        sub: shorten(prop ? leaf(fullName) : declaration.kind || '', 18),
        title: [fullName, ids.join(', '), note].filter(Boolean).join('\n')
      };
    }

    const focus = makeNode(name, 500, 325, true);
    const order = (a, b) => Number(aliases.has(b)) - Number(aliases.has(a)) || a.localeCompare(b, 'en');
    const node = proof.nodes[name];
    const references = [...new Set(node.deps)].filter(ref => ref !== name && Object.hasOwn(proof.nodes, ref)).sort(order);
    const incoming = (callers.get(name) || []).slice().sort(order);
    const left = [], right = [];
    const budget = Math.max(0, Math.min(24, limit - 1));
    while (left.length + right.length < budget) {
      const caller = left.length < 12 ? incoming[left.length] : undefined;
      const ref = right.length < 12 ? references[right.length] : undefined;
      if (!caller && !ref) break;
      // Show both directions when possible, then give numbered propositions priority.
      const takeCaller = caller && (!ref || !left.length || (right.length &&
        (aliases.has(caller) !== aliases.has(ref) ? aliases.has(caller) : left.length <= right.length)));
      if (takeCaller) left.push(caller);
      else right.push(ref);
    }
    const upstream = column(left, -1, makeNode);
    const downstream = column(right, 1, makeNode);
    const nodes = [focus, ...upstream, ...downstream];
    const edges = [
      ...upstream.map(n => ({from: n.id, to: focus.id, kind: 'calls'})),
      ...downstream.map(n => ({from: focus.id, to: n.id, kind: 'calls'}))
    ];
    const details = [name];
    const ids = aliases.get(name) || [];
    if (ids.length > 1) details.push(tr('同一声明对应 ' + ids.join('、'), 'Catalogue IDs for this declaration include ' + ids.join(', ')));
    if (node.truncated) details.push(tr('编译快照省略了此声明的部分引用。', 'The compiled snapshot omits some references from this declaration.'));
    if (node.truncated || focus.kind === 'helper') details.push(tr(
      '引用此声明的条目仅统计快照已记录的直接引用。',
      'Incoming counts include direct references recorded in the snapshot.'
    ));
    if (left.length + right.length < incoming.length + references.length) {
      details.push(tr(
        '图中显示 ' + left.length + ' 个引用方、' + right.length + ' 个被引用方。',
        'Showing ' + left.length + ' callers and ' + right.length + ' referenced declarations.'
      ));
    }
    return {
      nodes, edges, title, details,
      // The plate is bounded, but every recorded neighbour stays reachable.
      groups: [[tr('引用此声明','Callers'), incoming], [tr('此声明引用','References'), references]]
        .map(([label,names]) => ({label, rows:names.map(name => ({id:aliases.get(name)?.[0] || 'lean:'+name, name}))})),
      summary: tr(
        '快照记录了 ' + incoming.length + ' 个直接引用方和 ' + references.length + ' 个直接引用的声明。',
        'The snapshot records ' + incoming.length + ' direct caller' + (incoming.length === 1 ? '' : 's') +
          ' and ' + references.length + ' directly referenced declaration' + (references.length === 1 ? '' : 's') + '.'
      ),
      legend: [...new Set([...nodes.map(n => n.kind), ...edges.map(e => e.kind)])]
    };
  };
})();
