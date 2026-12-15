// Proposition families, editorial examples and compiled proof references are distinct.
window.StellarOrbits = (() => {
  const esc = Atlas.escape;
  let dialog, theory, options, prop, selected, proof, stack, request, generation = 0;
  const text = Atlas.translator(() => typeof options.lang === 'function' ? options.lang() : options.lang);
  const entries = () => Array.isArray(options.data) ? options.data : options.data?.theories || [];
  const indexed = () => new Map(entries().flatMap(t => (t.propositions || []).filter(p => !p.retired).map(p => [p.id,{theory:t,prop:p}])));
  function source(p,t,line) {
    if (p.url) return p.url.split('#')[0] + (line ? '#L'+line : p.url.includes('#') ? '#'+p.url.split('#')[1] : '');
    return 'source.html?id='+encodeURIComponent(t.id)+'&lang='+encodeURIComponent(typeof options.lang === 'function' ? options.lang() : options.lang || 'en') + ((line || p.line) ? '#L'+(line || p.line) : '');
  }
  function link(url,label) { return `<a href="${esc(url)}" target="_blank" rel="noopener">${esc(label)} ↗</a>`; }
  function relations() {
    const index=indexed(), results=[];
    for (const id of prop?.depends || []) {
      const found=index.get(id);
      results.push({kind:'prior',title:id,description:found?.prop.name || id, found});
    }
    for (const [line,title,kind,description,refs] of OrbitData.companions[prop?.id] || [])
      results.push({kind:'case',title,line,label:text(...kind),description:text(...description),refs});
    return results;
  }
  function formula() {
    // Only show a concordance formula when its declaration is this proposition.
    if (typeof concordance === 'undefined' || typeof Notation === 'undefined') return '';
    const c=concordance[theory.id];
    if (!c || !prop?.lean || prop.lean.split('.').at(-1)!==c.name || !Notation.source(theory)) return '';
    return `<div class="so-formula"><small>${text('此命题的选读公式','Selected notation for this proposition')}</small>${Notation.plate(theory,text)}</div>`;
  }
  function draw() {
    const props=(theory.propositions || []).filter(p=>!p.retired), items=relations(), item=items[selected];
    const orbs=items.map((r,i)=>{
      const a=2*Math.PI*i/Math.max(items.length,1)-Math.PI/2;
      return `<button class="so-planet ${r.kind}" data-item="${i}" aria-pressed="${i===selected}" style="--x:${50+39*Math.cos(a)}%;--y:${50+36*Math.sin(a)}%"><i></i><span>${esc(r.title)}</span></button>`;
    }).join('');
    const heading=prop ? (text(OrbitData.titles[prop.id] || prop.name,prop.name)) : text('尚无编号命题','No numbered propositions');
    const detail=item ? `<strong>${esc(item.title)}</strong><p>${esc(item.description)}</p>${item.kind==='prior' && item.found ? `<button data-navigate="${esc(item.found.theory.id)}" data-proposition="${esc(item.found.prop.id)}">${text('前往所属理论','Visit theory')} ↗</button> ${link(source(item.found.prop,item.found.theory),text('前置命题源码','Prerequisite source'))}` : item.kind==='case' ? `${link(source(prop,theory,item.line),item.label)} ${(item.refs||[]).map(([line,zh,en])=>link(source(prop,theory,line),text(zh,en))).join(' · ')}` : ''}` : `<p>${items.length ? text('选择轨道上的星体，查看前置命题或编辑选例。','Select an orbiting body to inspect a prerequisite or editorial example.') : text('目录未记录此命题的前置命题或编辑选例。','No prerequisite propositions or editorial examples are recorded for this proposition.')}</p>`;
    const root=proof?.propositionRoots?.[prop?.id], valid=SpatialProof.valid(proof,theory,prop);
    if(valid && !stack.length) stack=[root];
    const name=valid && stack.at(-1), node=name && proof.nodes[name];
    const refs=node ? (node.deps || []).filter(id=>proof.nodes[id]) : [];
    let proofBody = request ? text('正在载入证明引用…','Loading proof references…') : proof === false ? `<button data-retry>${text('载入失败，重试','Load failed; retry')}</button>` : !valid ? text('此命题暂无匹配的证明引用快照。','No matching proof-reference snapshot for this proposition.') : `<div class="so-proof-current"><code>${esc(name)}</code> <small>${esc(node.kind || '')}${node.truncated ? ' · '+text('引用有省略','references truncated') : ''}</small></div>${stack.length>1?`<button data-back>← ${text('上层引用','Previous reference')}</button>`:''}<div class="so-refs">${refs.length ? refs.map((id,i)=>`<button data-ref="${i}">${esc(id)}</button>`).join('') : text('没有导出的直接引用。','No exported direct references.')}</div>`;
    dialog.innerHTML=`<header class="so-header"><div><small>ATLAS COELESTIS · ${esc(theory.id)}</small><h2 id="so-title">${esc(typeof spatialTitle === 'function' ? spatialTitle(theory,text('zh','en')) : theory.name)}</h2></div><button data-close aria-label="${text('关闭','Close')}">×</button></header><div class="so-layout"><section class="so-sky"><div class="so-intro"><span>✦ ${text('命题星系','PROPOSITION SYSTEM')}</span><label>${text('中心命题','Central proposition')} <select aria-label="${text('中心命题','Central proposition')}" ${props.length?'':'disabled'}>${props.map(p=>`<option value="${esc(p.id)}" ${p.id===prop?.id?'selected':''}>${esc(p.id)} · ${esc(p.name)}</option>`).join('')}</select></label></div><div class="so-orbit"><div class="so-ring"></div>${orbs}<div class="so-sun"><i></i><strong>${esc(prop?.id || theory.id)}</strong></div></div><p class="so-legend"><span>● ${text('前置命题','Prerequisite')}</span><span>● ${text('编辑选例','Editorial example')}</span> · ${text('位置仅用于布局','Positions are illustrative')}</p></section><section class="so-reading"><p class="so-kicker">${esc(prop?.id || theory.id)} · ${text('星体档案','STELLAR RECORD')}</p><h3>${esc(heading)}</h3>${prop ? `<p class="so-lean"><code>${esc(prop.lean || '')}</code></p>${link(source(prop,theory),text('查看 Lean 声明','Open Lean declaration'))}` : ''}${theory.setting?`<p class="so-scope">${text('适用范围','Scope')}: ${esc(theory.setting)}</p>`:''}${theory.note?`<p class="so-scope">${esc(theory.note)}</p>`:''}${formula()}<div class="so-detail" aria-live="polite">${detail}</div>${items.some(r=>r.kind==='case')?`<small>${text('编辑选例没有独立命题编号，也不代表已通过人工科学审核。','Editorial examples have no independent proposition ID and do not imply human scientific review.')}</small>`:''}<section class="so-proof"><h4>${text('证明引用','Proof references')}</h4><p>${text('编译证明项中的直接引用，与目录前置关系不同。','Direct references in the compiled proof term are distinct from catalogue prerequisites.')}</p><div aria-live="polite">${proofBody}</div></section></section></div>`;
    dialog.querySelector('select').onchange=e=>{prop=props.find(p=>p.id===e.target.value);selected=null;stack=[];options.onProposition?.(prop?.id);draw();};
    dialog.onclick=e=>{const b=e.target.closest('button'); if(!b)return;
      if(b.hasAttribute('data-close'))dialog.close();
      else if(b.dataset.item!==undefined){selected=Number(b.dataset.item);draw();dialog.querySelector(`[data-item="${selected}"]`)?.focus();}
      else if(b.dataset.navigate){const id=b.dataset.navigate;dialog.close();options.select?.(b.dataset.proposition || id);}
      else if(b.hasAttribute('data-back')){stack.pop();draw();}
      else if(b.dataset.ref!==undefined){stack.push(refs[Number(b.dataset.ref)]);draw();}
      else if(b.hasAttribute('data-retry')) load();
    };
  }
  async function load() {
    const run=++generation; request=true; proof=null; draw();
    let result;
    try {
      result=await SpatialProof.load(options.scene);
    } catch { result=false; }
    if(run!==generation)return;
    proof=result; request=false; if(dialog.open)draw();
  }
  function open(t,opts={}) {
    theory=t; options=opts; stack=[];
    const props=(t.propositions || []).filter(p=>!p.retired);
    prop=props.find(p=>p.id===opts.propositionId) || props[0];
    const cases=OrbitData.companions[prop?.id] || [];
    selected=Number.isInteger(opts.companionIndex) && opts.companionIndex>=0 && opts.companionIndex<cases.length
      ? (prop.depends || []).length + opts.companionIndex : null;
    proof=null; request=false;
    if(!dialog){dialog=document.createElement('dialog');dialog.className='stellar-orbits';dialog.setAttribute('aria-labelledby','so-title');document.body.append(dialog);}
    draw(); if(!dialog.open)dialog.showModal(); load();
  }
  return {open};
})();
