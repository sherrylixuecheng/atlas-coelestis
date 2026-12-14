// The printed chart is immutable. The alternative embedding starts from its
// anchors and applies short, bounded displacements, never a second taxonomy.
window.Cosmos=(()=>{
  const esc=Atlas.escape,frame=document.createElement('dialog'),system=document.createElement('section');
  system.hidden=true;  // hidden until init, so exit() before boot is a no-op
  let api,tr,manual,organic,layout='charted',motion,focus,page=0,language;
  const labels={
    prior:['前置理论','Prerequisite'],next:['后续理论','Dependent'],
    case:['特例','Special case'],broader:['推广','Generalization'],
    target:['近似对象','Target'],model:['近似模型','Approximation'],equal:['等价','Equivalent']
  };
  // Editorial companions are not catalogue propositions or inferred dependencies.
  // Source anchors below are relative to the parent's pinned upstream file.
  const companions={
    'AN-02.1':[
      [179,'c = 0',['边界值','Boundary'],['1∶1 盐没有外加同离子时，正溶度积给出 s = √Kₛₚ。','For a 1:1 salt with no added common ion and positive Kₛₚ, s = √Kₛₚ.']]
    ],
    'AN-02.2':[
      [152,'a = b = 1',['特例','Special case'],['Kₛₚ > 0 时，1∶1 盐的溶解度随非负同离子浓度严格递减。证明调用一般定理，并核对正根与离子积。','For positive Kₛₚ, solubility of a 1:1 salt strictly decreases with nonnegative common-ion concentration. The proof applies the general theorem after checking positivity and the ion product.'],
        [[127,'正根','Positive root'],[135,'离子积','Ion product']]],
      [182,'s(c) / s(0)',['推论','Corollary'],['对 1∶1 盐，Kₛₚ > 0 且 c > 0 时，剩余比例小于 1。分母为正，分子由严格递减性控制。','For a 1:1 salt with Kₛₚ > 0 and c > 0, the residual fraction is below one by positivity at zero and strict decrease.'],
        [[127,'正根','Positive root'],[152,'严格递减','Strict decrease']]]
    ],
    'DF-05.4':[
      [218,'x = ¼',['数值基准','Benchmark'],['Hubbard 二聚体取 t = 1、U = 4，占据数为 (5/4, 3/4)。Lieb 泛函严格介于 −0.415961 与 −0.415960 之间。','At t = 1, U = 4 and occupations (5/4, 3/4), the Hubbard dimer Lieb functional lies strictly between −0.415961 and −0.415960.'],
        [[56,'根的唯一性','Root uniqueness']]]
    ]
  };
  const titles={
    'AN-02.1':'溶度积方程的正解唯一性',
    'AN-02.2':'同离子效应 · 溶解度随同离子浓度严格递减',
    'DF-05.4':'Hubbard 二聚体 · 从驻点方程的物理解求 Lieb 泛函与势'
  };
  const indexed=new Map();
  let root,chosen;
  function families(th){
    return (th.propositions||[]).filter(p=>companions[p.id]||p.depends?.length);
  }
  function source(prop,line){
    if(prop.url)return line?prop.url.split('#')[0]+'#L'+line:prop.url;
    return 'source.html?id='+encodeURIComponent(indexed.get(prop.id).th.id)+'&lang='+api.lang()+(prop.line?'#L'+prop.line:'');
  }
  function paintFamily(){
    const cases=companions[root.id]||[];
    const items=cases.map(([line,title,kind,description,refs])=>({
      title,label:tr(...kind),description:tr(...description),href:source(root,line),refs
    }));
    for(const id of root.depends||[]){
      const entry=indexed.get(id);
      if(entry)items.push({title:id,label:tr('前置命题','Prerequisite'),description:entry.prop.name,href:source(entry.prop),prior:true});
    }
    const current=items[chosen];
    const link=(href,text)=>`<a target="_blank" rel="noopener" href="${esc(href)}">${esc(text)} ↗</a>`;
    const orbs=items.map((item,i)=>{
      const angle=2*Math.PI*i/items.length+(items.length===2?Math.PI/2:0);
      const x=50+34*Math.sin(angle),y=50-36*Math.cos(angle);
      return `<button data-body="${i}" data-kind="${item.prior?'prior':'case'}" aria-pressed="${i===chosen}" style="left:${x}%;top:${y}%"><i></i>${esc(item.title)}<small>${item.label}</small></button>`;
    });
    system.innerHTML=`<header><button class="btn" data-to="back">↙ ${tr('星图','Map')}</button>
      <button class="btn" data-to="neighbours">${tr('相邻理论','Neighbours')}</button>
      <select aria-label="${tr('中心命题','Central proposition')}">${families(focus).map(p=>`<option ${root===p?'selected':''}>${esc(p.id)}</option>`).join('')}</select></header>
      <div class="co-orbit co-family"><svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">
      <ellipse cx="50" cy="50" rx="35" ry="37"/><ellipse cx="50" cy="50" rx="34" ry="36"/>
      <ellipse cx="50" cy="50" rx="24" ry="25"/></svg>${orbs.join('')}
      <button class="co-sun" data-to="proof"><i></i>${esc(root.id)}<small>${tr('证明网络','Proof network')}</small></button></div>
      <footer class="co-caption" aria-live="polite"><h2 id="planet-title">${esc(tr(titles[root.id]||root.name,root.name))}</h2>
      <div>${current?esc(current.description):tr('选择轨道上的星体查看内容，点中央恒星追溯证明。','Select an orbiting body to read it, or the star to trace its proof.')}</div>
      <div>${link(source(root),tr('中心命题','Central proposition'))}
      ${current?' · '+link(current.href,current.label):''}
      ${current?.refs?' · '+tr('源码引用','Source calls')+' '+current.refs.map(([line,zh,en])=>link(source(root,line),tr(zh,en))).join(' · '):''}</div>
      ${cases.length?'<small>'+tr('金色为编辑选例，未独立编目或经人工科学审核。','Gold marks editorial examples without separate IDs or human scientific review.')+'</small>':''}</footer>`;
    system.querySelector('select').onchange=e=>{
      root=indexed.get(e.target.value).prop;chosen=null;paint();system.querySelector('select').focus();
    };
  }
  function capture(){
    return api.dirs.map(d=>({cx:d.cx,cy:d.cy,points:d.stars.map(s=>({x:s.x,y:s.y}))}));
  }
  function relax(){
    const result=capture(),points=new Map(),groups=new Map();
    api.dirs.forEach((d,i)=>{
      const group=result[i];group.radius=d.rc*1.28;
      groups.set(d.n,group);
      d.stars.forEach((s,j)=>points.set(s.id,group.points[j]));
    });
    // A direction can lean toward its neighbours by at most one third of its
    // distance to the nearest other centre. Cross-field anchors stay in place.
    api.dirs.forEach((d,i)=>{
      const near=Math.min(...api.dirs.filter(other=>other!==d).map(o=>Math.hypot(d.cx-o.cx,d.cy-o.cy)));
      let x=0,y=0,n=0;
      for(const s of d.stars)for(const {id} of api.neighbours.get(s.id)){
        const other=api.byId.get(id);
        if(other.dir===d.n)continue;
        const dx=other.x-d.cx,dy=other.y-d.cy,dist=Math.hypot(dx,dy)||1;
        x+=dx/dist;y+=dy/dist;n++;
      }
      const bound=Math.min(110,near*.31)/Math.max(n,3);
      result[i].cx+=x*bound;result[i].cy+=y*bound;
      for(const pt of result[i].points){pt.x+=x*bound;pt.y+=y*bound;}
    });
    const bodies=api.stars.map(s=>({
      home:s,pt:points.get(s.id),group:groups.get(s.dir),
      linked:api.neighbours.get(s.id).map(l=>points.get(l.id))
    }));
    // Jacobi iteration. Each step sees the previous positions of all stars.
    for(let pass=0;pass<22;pass++){
      for(const b of bodies){
        const {pt,home,linked}=b;
        let x=.1*(home.x-pt.x),y=.1*(home.y-pt.y);
        for(const other of linked){
          const dx=other.x-pt.x,dy=other.y-pt.y,d=Math.hypot(dx,dy)||1;
          const pull=Math.min(10,Math.max(0,d-28)*.1)/(d*Math.sqrt(linked.length));
          x+=dx*pull;y+=dy*pull;
        }
        b.dx=x;b.dy=y;
      }
      for(let i=0;i<bodies.length;i++)for(let j=0;j<i;j++){
        const a=bodies[i],b=bodies[j],x=a.pt.x-b.pt.x;
        if(Math.abs(x)>31)continue;
        const y=a.pt.y-b.pt.y,d=Math.hypot(x,y);
        if(d>=31||!d)continue;
        const repel=(31-d)*.43/d;
        a.dx+=x*repel;a.dy+=y*repel;b.dx-=x*repel;b.dy-=y*repel;
      }
      for(const b of bodies){
        const {pt,group}=b;
        const x=pt.x+b.dx-group.cx,y=pt.y+b.dy-group.cy;
        const keep=Math.min(1,group.radius/Math.hypot(x,y));
        pt.x=group.cx+x*keep;pt.y=group.cy+y*keep;
      }
    }
    return result;
  }
  function tick(now){
    if(!motion)return;
    const {from,to,start}=motion;
    const t=api.reduce.matches?1:Math.min(1,Math.max(0,(now-start)/950));
    const k=t*t*(3-2*t),mix=(a,b)=>a+(b-a)*k;
    api.dirs.forEach((d,i)=>{
      const a=from[i],b=to[i];
      d.cx=mix(a.cx,b.cx);d.cy=mix(a.cy,b.cy);
      d.stars.forEach((s,j)=>{
        s.x=mix(a.points[j].x,b.points[j].x);s.y=mix(a.points[j].y,b.points[j].y);
        s.driftX=(d.cx-s.x)*.30;s.driftY=(d.cy-s.y)*.30;
      });
      if(t===1)d.figure=api.figure(d.stars);
    });
    if(t===1)motion=null;
    else api.redraw();
  }
  function setLayout(next,animate){
    if(layout===next)return;
    layout=next;
    if(next==='organic')organic??=relax();
    motion={from:capture(),to:next==='organic'?organic:manual,start:performance.now()};
    if(!animate||api.reduce.matches)tick(motion.start+951);
    api.redraw();
    try{localStorage.setItem('atlas-layout',next);}catch{}
  }
  function init(bindings){
    api=bindings;tr=api.tr;manual=capture();
    for(const th of api.stars)for(const prop of th.propositions||[])indexed.set(prop.id,{th,prop});
    frame.id='cosmos';frame.className='atlas-instrument';
    frame.setAttribute('aria-labelledby','cosmos-title');
    system.id='planetarium';system.setAttribute('aria-labelledby','planet-title');
    document.body.append(frame,system);
    try{if(localStorage.getItem('atlas-layout')==='organic')setLayout('organic',false);}catch{}
    system.onclick=async e=>{
      const button=e.target.closest('button');
      if(!button)return;
      const {to,step,body}=button.dataset;
      if(body!==undefined){
        chosen=chosen===+body?null:+body;paint();
        system.querySelector('[data-body="'+body+'"]').focus();return;
      }
      if(to==='proof'){
        const name=root.lean;
        const data=await api.interiorData().catch(()=>null);
        if(!button.isConnected||system.hidden)return;
        if(data?.propositionRoots?.[root.id]===name&&data.nodes[name]&&data.roots[focus.id]?.includes(name)){
          Metamorphosis.open('interior',focus,root.id);
        }else{
          system.querySelector('.co-caption div').textContent=data
            ?tr('当前快照暂无此命题的引用网络。可从下方中心命题查看 Lean 源码。','No reference network in this snapshot. Open the central proposition below for Lean source.')
            :tr('引用快照加载失败。可重试或查看下方源码。','Could not load references. Retry or open the source below.');
        }
        return;
      }
      if(to==='family'||to==='neighbours'){
        root=to==='family'?families(focus)[0]:null;chosen=null;paint();
        system.querySelector(root?'select':'[data-to=family]').focus();return;
      }
      if(step){page+=Number(step);paint();system.querySelector('[data-step]:enabled')?.focus();return;}
      if(to==='back'){exit();return;}
      if(to==='lean'){api.zoom(focus,7);return;}
      if(to==='manuscript'){api.select(focus);return;}
      if(to==='lab'){Experimentum.open('lab',focus);return;}
      if(to==='hypotheses'||to==='symbols'){Lexicon.open(to,focus);return;}
      if(to==='setting'){open();return;}
      if(api.byId.has(to))api.select(api.byId.get(to));
    };
  }
  function open(){
    const star=focus||AtlasSelection.suggest('cosmos',t=>Research.hasFormula(t.id)&&t.depends.length);
    const dir=api.dirs.find(d=>d.n===star.dir),lang=api.lang();
    const choices=(list,id,label)=>list.map(t=>new Option(label(t),t.id,t.id===id,t.id===id));
    frame.innerHTML=`<header><span>Universum</span><h2 id="cosmos-title">${tr('宇宙尺度','Cosmic scales')}</h2>
      <button data-close aria-label="${tr('合上','Close')}" autofocus>×</button></header>
      <div class="co-layout"><button data-map="charted">${tr('原图','Charted')}</button>
      <button data-map="organic">${tr('自然星云','Natural clouds')}</button></div>
      <p>${tr('原图按学科归属布置。自然星云保留方向锚点，让有目录关联的星彼此靠近。间距仅用于阅读。','The chart follows field membership. Natural clouds pull linked entries together around their direction anchors. Distance is illustrative.')}</p>
      <div class="co-scales">
        <button data-jump="sky">Ⅰ　${tr('宇宙','Universe')}</button><span>${tr('物质科学','Physical sciences')} · ${api.stars.length}</span>
        <button data-jump="field">Ⅱ　${tr('星系','Galaxy')}</button><select aria-label="${tr('学科','Field')}"></select>
        <button data-jump="dir">Ⅲ　${tr('星座','Constellation')}</button><select aria-label="${tr('方向','Direction')}"></select>
        <button data-jump="star">Ⅳ　${tr('行星系','Planets')}</button><select aria-label="${tr('条目','Entry')}"></select>
        <button data-jump="lean">Ⅴ　Lean</button><span data-coverage></span>
      </div><p>${tr('在右栏选星，点击左栏的尺度前往。交叉方向可从多个星系进入。','Select on the right, then travel with the scales on the left. Shared directions appear in multiple galaxies.')}</p>`;
    const [field,group,item]=frame.querySelectorAll('select');
    const lean=frame.querySelector('[data-jump=lean]');
    field.replaceChildren(...Atlas.fields.map(f=>new Option(f[lang],f.key)));
    field.value=dir.fields[0];
    function sync(){
      lean.disabled=!item.value||!Research.hasFormula(item.value);
      frame.querySelector('[data-coverage]').textContent=lean.disabled?tr('暂无选读快照','No selected snapshot'):tr('证明项的两层引用','Two layers of references');
      frame.querySelector('[data-jump=star]').disabled=!item.value;
    }
    function populate(){
      const list=api.dirs.find(d=>d.n===+group.value)?.stars||[];
      const candidate=AtlasSelection.pick('cosmos',list,star);
      item.replaceChildren(...choices(list,candidate?.id,t=>t.id+' · '+t.name));sync();
    }
    function directions(){
      group.replaceChildren(...api.dirs.filter(d=>d.fields.includes(field.value)).map(d=>new Option(d.n+' · '+d[lang],d.n,d===dir,d===dir)));
      populate();
    }
    field.onchange=directions;group.onchange=populate;item.onchange=sync;directions();
    for(const b of frame.querySelectorAll('[data-map]'))b.setAttribute('aria-pressed',String(b.dataset.map===layout));
    frame.onclick=e=>{
      const b=e.target.closest('button');if(!b)return;
      frame.close();
      const {jump,map}=b.dataset;
      if(map){setLayout(map,true);api.travel('sky');}
      else if(jump)api.travel(jump,Atlas.fields.find(f=>f.key===field.value),api.dirs.find(d=>d.n===+group.value),api.byId.get(item.value));
    };
    frame.showModal();
  }
  function paint(){
    if(root)return paintFamily();
    const th=focus;
    const planets=api.neighbours.get(th.id).map(({kind,id})=>[id,tr(...labels[kind]),id,api.byId.get(id).name,kind]);
    if(Experimentum.has(th.id))planets.push(['lab',tr('实验','Model'),'✧',tr('数学实验室','Experimentum')]);
    if(Lexicon.hasHypotheses(th.id))planets.push(['hypotheses',tr('假设','Hypotheses'),'∴']);
    if(Lexicon.hasSymbols(th.id))planets.push(['symbols',tr('符号','Symbols'),'β']);
    const n=Math.max(1,Math.ceil(planets.length/6)),visible=planets.slice(page*6,page*6+6);
    const orbs=visible.map(([id,label,title,tip,kind],i)=>{
      const a=Math.PI*2*i/visible.length;
      const x=50+34*Math.sin(a),y=50-37*Math.cos(a);
      return `<button data-to="${esc(id)}" data-kind="${kind||'tool'}" title="${esc(tip||label)}" style="left:${x}%;top:${y}%">
        <i></i>${esc(title)}<small>${esc(label)}</small></button>`;
    });
    system.innerHTML=`<header><button data-to="back" class="btn">↙ ${tr('退回星图','Zoom out')}</button>
      <button data-to="setting" class="btn">Ⅳ　${tr('行星系','Planetary system')}</button>
      ${families(th).length?'<button data-to="family" class="btn">'+tr('命题轨道','Propositions')+'</button>':''}
      ${Research.hasFormula(th.id)?'<button data-to="lean" class="btn">Ⅴ　Lean ↗</button>':''}</header>
      <div class="co-orbit"><svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">
      <ellipse cx="50" cy="50" rx="35" ry="38"/><ellipse cx="50" cy="50" rx="34" ry="37"/>
      <ellipse cx="50" cy="50" rx="26" ry="28"/><ellipse cx="50" cy="50" rx="17" ry="19"/>
      </svg>${orbs.join('')}
      <button class="co-sun" data-to="manuscript"><i></i>${esc(th.id)}<small>${tr('读手稿','Read folio')}</small></button></div>
      <footer><h2 id="planet-title">${esc(th.name)}</h2><div>${esc(api.setting(th.setting))} · ${planets.length?tr('轨道按目录关系与阅读工具编排','Orbits show catalogue links and reading tools'):tr('暂无相邻条目','No recorded neighbours')}</div>
      ${n>1?`<nav><button class="btn" data-step="-1" ${!page?'disabled':''} aria-label="${tr('上一页','Previous')}">‹</button>　${page+1} / ${n}　<button class="btn" data-step="1" ${page===n-1?'disabled':''} aria-label="${tr('下一页','Next')}">›</button></nav>`:''}</footer>`;
  }
  let lastZoom;
  function update(star,k,flight){
    const visible=star&&k>3.6&&(k<5.9||!Research.hasFormula(star.id));
    if(!visible){
      if(!system.hidden){system.hidden=true;document.body.classList.remove('cosmic-depth');}
      focus=null;lastZoom=undefined;return;
    }
    if(focus!==star||language!==api.lang()){
      focus=star;language=api.lang();page=0;
      root=families(star).filter(p=>companions[p.id]).sort((a,b)=>companions[b.id].length-companions[a.id].length)[0];chosen=null;paint();
    }
    if(system.hidden){system.hidden=false;document.body.classList.add('cosmic-depth');}
    if(lastZoom!==k){
      const entering=Math.min(1,(k-3.6)/.8);
      system.style.opacity=entering;
      system.style.setProperty('--co-focus',.4+.6*entering);
      lastZoom=k;
    }
    const inert=!!flight||SkyFlow.active();
    if(system.inert!==inert)system.inert=inert;
  }
  function exit(){if(system.hidden)return false;api.frame(focus);return true;}
  return {init,open,tick,update,exit,active:()=>!system.hidden,orbit:th=>api.travel('star',null,null,th)};
})();
