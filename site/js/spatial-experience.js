// Keep one selection across the sky, the observatory and the proof browser.
window.SpatialExperience = {
  mount(options) {
    const {data, scene, lang, select} = options;
    const tr = Atlas.translator(() => lang);
    const tools = document.getElementById('spatial-tools');
    const detail = document.getElementById('star-tools');
    const stars = new Map(data.theories.map(t => [t.id,t]));
    let current = null, propositionId = null;
    function button(host,label,run) {
      const b = document.createElement('button');
      b.type = 'button';
      b.textContent = label;
      b.onclick = run;
      host.append(b);
    }
    button(tools,tr('观象台','Observatory'),() => GalleryWalk.open(current,options));
    Nocturne.init({container:tools,tr});
    function approach(theory,companionIndex) {
      if (!theory?.propositions?.length || document.querySelector('dialog[open]')) return;
      StellarOrbits.open(theory,{...options,propositionId,companionIndex,onProposition:select});
    }
    function show(theory,pid) {
      propositionId=pid;
      current = theory;
      detail.replaceChildren();
      if (!theory) return;
      if (theory.propositions?.length) {
        button(detail,tr('命题轨道','Propositions') + ' · ' + theory.propositions.length,() => approach(theory));
      }
      button(detail,tr('证明与路径','Proofs & paths'),()=>ProofSpace.open(theory,{...options,propositionId}));
      const links = document.createElement('select');
      links.setAttribute('aria-label',tr('沿目录关系飞往相邻理论','Fly to a linked theory'));
      links.add(new Option(tr('相邻理论','Linked theories'),''));
      const labels = {
        depends:[tr('前置','Prerequisite'),tr('后续','Builds on this')],
        generalizes:[tr('特例或极限','Special case or limit'),tr('推广','Generalization')],
        approximates:[tr('原理论','Approximated theory'),tr('近似','Approximation')]
      };
      for (const {from,to,type} of scene.edges) {
        if (from !== theory.id && to !== theory.id) continue;
        const outgoing = from === theory.id;
        const other = stars.get(outgoing ? to : from);
        if (!other) continue;
        const relation = labels[type]?.[outgoing ? 0 : 1] ?? (type === 'equivalent' ? tr('等价','Equivalent') : type);
        links.add(new Option(relation + ' · ' + other.id + ' ' + spatialTitle(other,lang),other.id));
      }
      links.onchange = () => { if (links.value) select(links.value); };
      if (links.length > 1) detail.append(links);
    }
    return {show,approach};
  }
};
