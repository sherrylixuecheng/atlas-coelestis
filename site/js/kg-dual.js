/* Local comparison of catalogue relations and compiled numbered references. */
(() => {
  'use strict';
  const relations = ['depends', 'generalizes', 'approximates', 'equivalent'];
  const pair = (from, to) => `${from}>${to}`;
  const order = (a, b) => a.localeCompare(b, 'en', {numeric: true});

  function index(theories, proof) {
    const props = new Map();
    const roots = new Map();
    const failures = new Set();
    for (const theory of theories.values()) {
      for (const prop of theory.propositions || []) {
        if (prop.retired) continue;
        const record = {prop, parent: theory.id};
        props.set(prop.id, record);
        const name = proof?.propositionRoots?.[prop.id];
        const node = proof?.nodes?.[name];
        if (!name || name !== prop.lean || !Array.isArray(node?.deps) || node.truncated) {
          failures.add(prop.id);
          continue;
        }
        if (!roots.has(name)) roots.set(name, {name, deps: new Set(node.deps), records: [], parents: new Set()});
        const root = roots.get(name);
        root.records.push(record);
        root.parents.add(theory.id);
        record.root = root;
      }
    }
    for (const root of roots.values()) {
      if (root.parents.size === 1) root.parent = root.records[0].parent;
    }
    return {props, roots, failures};
  }

  function localComparison(theories, roots, focus) {
    const curated = new Set();
    const edgeIds = new Set();
    const edges = [];
    for (const theory of theories.values()) {
      for (const kind of relations) {
        for (const to of theory[kind] || []) {
          const from = theory.id;
          if (from === to || !theories.has(to) || (from !== focus && to !== focus)) continue;
          const key = pair(from, to) + kind;
          if (edgeIds.has(key)) continue;
          edgeIds.add(key);
          curated.add(pair(from, to));
          if (kind === 'equivalent') {
            edgeIds.add(pair(to, from) + kind);
            curated.add(pair(to, from));
          }
          edges.push({from, to, kind});
        }
      }
    }
    const calls = [];
    const projected = new Map();
    const counts = {within: 0, ambiguous: 0};
    for (const caller of roots.values()) {
      for (const name of caller.deps) {
        const callee = roots.get(name);
        if (!callee || caller === callee || !(caller.parents.has(focus) || callee.parents.has(focus))) continue;
        calls.push({caller, callee});
        if (!caller.parent || !callee.parent) {
          counts.ambiguous++;
        } else if (caller.parent === callee.parent) {
          counts.within++;
        } else {
          const direct = pair(caller.parent, callee.parent);
          const reverse = pair(callee.parent, caller.parent);
          projected.set(direct, {
            from: caller.parent, to: callee.parent,
            status: curated.has(direct) ? 'same' : curated.has(reverse) ? 'reverse' : 'unlinked'
          });
        }
      }
    }
    return {edges, calls, projected, counts};
  }

  function diagram({theories, local, focus, selected, focusRoots, limit, tr}) {
    const {edges, calls, projected} = local;
    const nodes = [];
    const links = [];
    const neighboring = new Map();
    const addNeighbor = (id, weight) => {
      neighboring.set(id, (neighboring.get(id) || 0) | weight);
    };
    for (const edge of edges) addNeighbor(edge.from === focus ? edge.to : edge.from, 1);
    for (const edge of projected.values()) addNeighbor(edge.from === focus ? edge.to : edge.from, 2);
    const neighbors = [...neighboring.keys()].sort((a, b) =>
      neighboring.get(b) - neighboring.get(a) || order(a, b));
    const reserve = Math.min(limit - 1, calls.length ? 2 : selected || focusRoots.length ? 1 : 0);
    const neighborSlots = Math.max(0, Math.min(limit - 1 - reserve, Math.floor(limit / 3), 7));
    const shownNeighbors = neighbors.slice(0, neighborSlots);
    const theoryPositions = new Map([[focus, 500]]);
    const theoryNode = (id, x, y) => ({
      id, x, y, label: id, kind: 'theory', focus: id === focus,
      title: tr(theories.get(id).zh || theories.get(id).name, theories.get(id).name)
    });
    nodes.push(theoryNode(focus, 500, 120));
    shownNeighbors.forEach((id, i) => {
      const x = shownNeighbors.length === 1 ? 750 : 100 + 800 * i / (shownNeighbors.length - 1);
      theoryPositions.set(id, x);
      nodes.push(theoryNode(id, x, 225));
    });
    links.push(...edges.filter(edge => theoryPositions.has(edge.from) && theoryPositions.has(edge.to)));

    const proofSlots = Math.min(24, limit - nodes.length);
    const shown = new Map();
    const choose = root => {
      const record = selected?.root === root ? selected :
        root.records.find(row => row.parent === focus) || root.records[0];
      shown.set(root.name, {root, ...record});
    };
    if (selected && proofSlots) {
      if (selected.root) choose(selected.root);
      else shown.set(selected.prop.id, selected);
    }

    const hasSelected = call => Number(!!selected?.root &&
      (call.caller === selected.root || call.callee === selected.root));
    const priority = call => Number(theoryPositions.has(call.caller.parent) && theoryPositions.has(call.callee.parent));
    for (const {caller, callee} of calls.slice().sort((a, b) =>
      hasSelected(b) - hasSelected(a) || priority(b) - priority(a) ||
      order(a.caller.name, b.caller.name) || order(a.callee.name, b.callee.name))) {
      const needed = Number(!shown.has(caller.name)) + Number(!shown.has(callee.name));
      if (shown.size + needed <= proofSlots) {
        choose(caller);
        choose(callee);
      }
    }
    for (const root of focusRoots) {
      if (shown.size >= proofSlots) break;
      choose(root);
    }

    const shownCalls = calls.filter(({caller, callee}) => shown.has(caller.name) && shown.has(callee.name));
    const ranks = new Map();
    for (const {caller, callee} of shownCalls) {
      ranks.set(caller.name, (ranks.get(caller.name) || 0) - 1);
      ranks.set(callee.name, (ranks.get(callee.name) || 0) + 1);
      links.push({from: shown.get(caller.name).prop.id, to: shown.get(callee.name).prop.id, kind: 'calls'});
    }
    const group = [...shown.values()].sort((a, b) =>
      (ranks.get(a.root?.name) || 0) - (ranks.get(b.root?.name) || 0) || order(a.prop.id, b.prop.id));
    const rows = group.length > 16 ? 3 : group.length > 3 ? 2 : 1;
    const columns = Math.ceil(group.length / rows);
    for (let row = 0; row < rows; row++) {
      const records = group.slice(row * columns, (row + 1) * columns).sort((a, b) =>
        (theoryPositions.get(a.root?.parent) || 500) - (theoryPositions.get(b.root?.parent) || 500) ||
        order(a.prop.id, b.prop.id));
      const spacing = Math.min(210, 800 / Math.max(1, records.length - 1));
      records.forEach(({prop, root, parent}, i) => {
        const title = tr(prop.zh || prop.name, prop.name) || prop.id;
        const aliases = root?.records.map(record => record.prop.id) || [];
        const notes = aliases.length > 1 ? `\n${tr('同一声明', 'Same declaration')} · ${aliases.join(', ')}` : '';
        const mappedParent = root ? root.parent : parent;
        nodes.push({
          id: prop.id, label: prop.id, kind: 'prop', focus: prop.id === selected?.prop.id,
          x: 500 + spacing * (i - (records.length - 1) / 2),
          y: rows === 1 ? 454 : 375 + row * 200 / (rows - 1),
          title: root ? `${title}\n${root.name}${notes}` : title + '\n' + tr('无匹配的证明根节点', 'No matched proof root')
        });
        if (theoryPositions.has(mappedParent)) links.push({from: mappedParent, to: prop.id, kind: 'membership'});
      });
    }
    return {nodes, edges: links, hiddenNeighbors: neighbors.length - shownNeighbors.length,
      hiddenCalls: calls.length - shownCalls.length};
  }

  function coverage({local, roots, failures, focusProps, focus, proof, tr}) {
    if (proof === false) return [tr('编译证明数据暂不可用。', 'Compiled proof data is unavailable.')];
    if (!proof?.nodes) return [tr('正在载入编译快照…', 'Loading the compiled snapshot…')];
    const {calls, counts, edges, projected} = local;
    const details = [
      tr(`直接编号引用 ${calls.length} 条，其中同一理论内 ${counts.within} 条。`,
        `Direct numbered references · ${calls.length} total · ${counts.within} within a theory`)
    ];
    const items = [...projected.values()];
    for (const [status, zh, en] of [
      ['same', '同向编目关系', 'Same-direction catalogue relation'],
      ['reverse', '仅反向编目关系', 'Reverse catalogue relation only'],
      ['unlinked', '两个方向均无编目关系', 'No catalogue relation in either direction']
    ]) {
      const pairs = items.filter(edge => edge.status === status)
        .map(({from, to}) => `${from} → ${to}`).sort(order);
      const sample = pairs.length ? ` · ${pairs.slice(0, 4).join(', ')}${pairs.length > 4 ? ', …' : ''}` : '';
      details.push(`${tr(zh, en)} · ${pairs.length}${sample}`);
    }
    if (counts.ambiguous) details.push(tr(
      `${counts.ambiguous} 条引用涉及归属多个理论的声明，仅保留在命题层。`,
      `References involving declarations with multiple catalogue parents · ${counts.ambiguous}. Shown at the proposition level.`));

    const mapped = new Set([...roots.values()].map(root => root.parent).filter(Boolean));
    const uncovered = [...new Set(edges.flatMap(({from, to}) => [from, to]))]
      .filter(id => !mapped.has(id)).sort(order);
    const catalogueOnly = new Set(edges.filter(({from, to}) =>
      mapped.has(from) && mapped.has(to) &&
      !projected.has(pair(from, to)) && !projected.has(pair(to, from)))
      .map(({from, to}) => order(from, to) > 0 ? pair(to, from) : pair(from, to)));
    if (catalogueOnly.size) details.push(tr(
      `${catalogueOnly.size} 组已映射的编目关系在两个方向均未观察到直接编号引用。`,
      `Mapped catalogue pairs with no observed direct numbered reference in either direction · ${catalogueOnly.size}`));
    if (uncovered.length) {
      const ids = uncovered.slice(0, 6).join(', ') + (uncovered.length > 6 ? ', …' : '');
      details.push(tr(`缺少归属明确的编译命题的理论 · ${uncovered.length} · ${ids}`,
        `Theories without an unambiguously mapped compiled proposition · ${uncovered.length} · ${ids}`));
    } else if (!mapped.has(focus)) {
      details.push(tr('所选理论缺少归属明确的编译命题。', 'The focused theory lacks an unambiguously mapped compiled proposition.'));
    }
    const unmapped = focusProps.filter(({prop}) => failures.has(prop.id));
    if (unmapped.length) {
      const ids = unmapped.slice(0, 5).map(({prop}) => prop.id).join(', ') + (unmapped.length > 5 ? ', …' : '');
      details.push(tr(`缺少名称一致且完整的编译证明根节点的编号命题 · ${unmapped.length} · ${ids}`,
        `Numbered propositions without a complete, name-matched compiled root · ${unmapped.length} · ${ids}`));
    }
    return details;
  }

  function dual({sky, proof, id, tr = (_zh, en) => en, limit = 22}) {
    const theories = new Map((sky?.theories || []).map(theory => [theory.id, theory]));
    const {props, roots, failures} = index(theories, proof);
    const selected = props.get(id);
    const focus = selected?.parent || id;
    const title = tr('目录与编译证明', 'Catalogue and compiled proof');
    if (!theories.has(focus)) {
      return {title, summary: tr('请选择理论或编号命题。', 'Choose a theory or numbered proposition.'),
        nodes: [], edges: [], legend: [], details: []};
    }
    const local = localComparison(theories, roots, focus);
    const focusProps = (theories.get(focus).propositions || []).flatMap(prop => props.has(prop.id) ? [props.get(prop.id)] : []);
    const focusRoots = [...new Set(focusProps.map(record => record.root).filter(Boolean))];
    const budget = Number.isFinite(limit) ? Math.max(1, Math.floor(limit)) : 22;
    const {nodes, edges, hiddenNeighbors, hiddenCalls} = diagram({
      theories, local, focus, selected, focusRoots, limit: budget, tr
    });
    const details = coverage({local, roots, failures, focusProps, focus, proof, tr});
    if (hiddenNeighbors || hiddenCalls) details.push(tr(
      `图中未显示 · 相邻理论 ${hiddenNeighbors} 个 · 直接编号引用 ${hiddenCalls} 条`,
      `Omitted from diagram · neighboring theories ${hiddenNeighbors} · direct numbered references ${hiddenCalls}`));
    return {
      title,
      summary: tr(`围绕 ${focus} 对照目录关系与直接编译引用。虚线将编号命题连到所属理论。`,
        `Compare catalogue relations and direct compiled references around ${focus}. Dotted lines connect numbered propositions to their parent theories.`),
      nodes, edges, details, legend: [...new Set(edges.map(edge => edge.kind))],
      captions: [
        {x: 500, y: 58, text: tr('理论 · 目录关系', 'Theories · catalogue relations')},
        {x: 500, y: 307, text: tr('编号命题 · 编译证明的直接引用', 'Numbered propositions · direct compiled references')}
      ]
    };
  }

  (window.KG ||= {}).dual = dual;
  window.KG.indexRoots = index;
})();
