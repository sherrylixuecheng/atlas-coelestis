// A local plate over the same catalogue and compiled snapshot as the Atlas.
(() => {
  const $ = selector => document.querySelector(selector);
  const esc = Atlas.escape, tr = Atlas.translator(() => lang);
  const chart = $('#chart'), port = $('#viewport'), field = $('#find'), matches = $('#matches');
  const views = {global:['全图','Overview'],science:['科学关系','Science'],lean:['Lean 证明','Lean proofs'],dual:['双层对照','Compare']};
  const inks = {
    depends:['#acd4f4','','依赖','Depends on'],
    generalizes:['#edba79','10 4','推广了','Generalizes'],
    approximates:['#e8a995','3 4','近似于','Approximates'],
    equivalent:['#c9b8f4','9 3 2 3','等价','Equivalent'],
    calls:['#8cdac7','','直接引用','Direct reference'],
    membership:['#dec295','2 5','所属理论','Membership']
  };
  const shapes = {theory:['✦','理论','Theory'],prop:['◇','编号命题','Proposition'],helper:['●','其他声明','Other declaration']};
  const entries = new Map();
  let overview, sky, proof, lang, view, id, anchor, generation=0, zoom=1;
  const glyph = StarGlyphs.glyphCanvas(0, 54).toDataURL();
  function plate() {
    let seed=79, dust='';
    const random=()=> (seed=seed*16807%2147483647)/2147483647;
    for(let i=0;i<760;i++) dust+=`<circle cx="${random()*1000}" cy="${random()*650}" r="${.2+random()*.86}" opacity="${.12+random()*.53}"/>`;
    return `<g pointer-events="none" aria-hidden="true" fill="#d4e6fd">${dust}
      <g fill="none" stroke="#d3b47b" transform="translate(500 325) rotate(-12)" opacity=".2">
        <ellipse rx="482" ry="294"/><ellipse rx="478" ry="290" stroke-dasharray="1 5" stroke-width="6"/>
        <ellipse rx="514" ry="153" transform="rotate(24)" stroke-width=".8"/>
        <ellipse rx="495" ry="245" stroke-dasharray="3 9"/>
      </g></g>`;
  }
  const backdrop=plate();
  function edge(a,b,kind) {
    const [ink,dash]=inks[kind], dx=b.x-a.x, dy=b.y-a.y;
    const length=Math.hypot(dx,dy)||1, x=dx/length, y=dy/length;
    const curve=Math.min(length*.12,42);
    const endX=b.x-x*15, endY=b.y-y*15;
    const arrow=kind!=='membership'&&kind!=='equivalent';
    return `<path class="connection" data-from="${esc(a.id)}" data-to="${esc(b.id)}" d="M${a.x+x*13} ${a.y+y*13} Q${(a.x+b.x)/2-y*curve} ${(a.y+b.y)/2+x*curve} ${endX} ${endY}"
      fill="none" stroke="${ink}" stroke-width="1.35" stroke-dasharray="${dash}" opacity="${(a.focus||b.focus) ? 1 : .7}"
      ${arrow?`marker-end="url(#end-${kind})"`:''}><title>${esc(a.label)} · ${tr(...inks[kind].slice(2))} · ${esc(b.label)}</title></path>`;
  }
  function star(n) {
    const title=esc(n.title||n.label);
    const symbol=n.kind==='theory'?`<image x="-27" y="-27" width="54" height="54" href="${glyph}"/>`:
      n.kind==='prop'?'<path d="M0-9 7 0 0 9-7 0Z" stroke="#abeede" fill="#194957" stroke-width="1.6"/><circle r="2" fill="#fff9e4"/>':
      '<circle r="4" fill="#d2e4fc"/>';
    return `<g class="node ${n.focus?'focus':''}" data-id="${esc(n.id)}" transform="translate(${n.x} ${n.y})"
      tabindex="0" role="button" aria-label="${esc(n.label)} · ${title}"><title>${title}</title>
      <circle class="hit" r="21" fill="transparent"/>${n.focus?'<circle r="17" fill="#0d1e31" stroke="#ebc57f"/><circle r="21" fill="none" stroke="#ebc57f77" stroke-dasharray="2 4"/>':''}
      ${symbol}<text y="${n.focus?38:28}">${esc(n.label)}</text>
      ${n.sub?`<text class="sub" y="${n.focus?56:45}">${esc(n.sub)}</text>`:''}</g>`;
  }
  function directory(groups) {
    for(const {label,rows} of groups){
      if(!rows.length)continue;
      const heading=document.createElement('h2'), batch=document.createElement('div');
      heading.textContent=label+' · '+rows.length;
      const next=document.createElement('button');
      next.textContent=tr('继续查看','Show more')+' ↓';
      let offset=0;
      function append(){
        for(const {id,name} of rows.slice(offset,offset+16)){
          const button=document.createElement('button');
          button.dataset.id=id;
          button.innerHTML=(id.startsWith('lean:')?'':'<b>'+esc(id)+'</b>　')+esc(name);
          batch.append(button);
        }
        offset+=16;
        next.hidden=offset>=rows.length;
      }
      next.onclick=append;
      append();
      $('#neighbours').append(heading,batch,next);
    }
  }
  function showPremises(subject) {
    const labels={
      incompatible:['前提冲突','Incompatible premises'], restricted:['适用限制','Scope restriction'],
      discharged_by:['前提来源','Premise supplied'], witness:['具体构造','Construction'],
      open_obligation:['仍需证明','Proof needed'], physical_assumption:['模型假设','Model assumption'],
      requires_bridge:['尚需桥接','Bridge needed']
    };
    const record=entries.get(subject);
    if(!record)return;
    const ids=new Set([subject,...(record.propositions||[]).filter(p=>!p.retired).map(p=>p.id)]);
    const notes=(KG.premises||[]).filter(row=>row.targets.some(k=>ids.has(k)));
    if(!notes.length)return;
    const section=document.createElement('section');
    section.className='premises';
    section.innerHTML='<h2>'+tr('科学前提','Scientific premises')+'</h2><p>'+
      tr('选录的源码解读，尚待专家复核。与编译引用分列。','Selected source notes pending expert review. Separate from compiled references.')+'</p>';
    for(const row of notes){
      const targets=row.targets.filter(k=>ids.has(k)).join(' · ');
      const item=document.createElement('div');
      item.innerHTML='<b>'+esc(targets)+' · '+tr(...labels[row.kind])+'</b><p>'+esc(tr(row.zh,row.en))+'</p>';
      for(const key of row.evidence){
        const ref=entries.get(key);
        if(!ref)continue;
        const link=document.createElement('button');
        link.dataset.id=key;
        link.textContent='↗ '+key+' · '+ref.name;
        item.append(link);
      }
      section.append(item);
    }
    $('#neighbours').append(section);
  }
  function draw(g) {
    const byId=new Map(g.nodes.map(n=>[n.id,n]));
    const kinds=[...new Set([...g.nodes.map(n=>n.kind),...g.edges.map(e=>e.kind)])];
    const markers=Object.entries(inks).map(([k,[ink]])=>`<marker id="end-${k}" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path fill="${ink}" d="M0 1L7 4 0 7 2 4Z"/></marker>`).join('');
    chart.innerHTML=`<defs>${markers}</defs>${backdrop}<g text-anchor="middle">
      ${g.edges.map(e=>edge(byId.get(e.from),byId.get(e.to),e.kind)).join('')}
      ${(g.captions||[]).map(c=>`<text class="caption" x="${c.x}" y="${c.y}">${esc(c.text)}</text>`).join('')}
      ${g.nodes.map(star).join('')}${!g.nodes.length?`<text x="500" y="325" class="caption">${esc(g.summary)}</text>`:''}</g>`;
    $('#legend').innerHTML=kinds.map(k=>{
      if(shapes[k])return `<span>${shapes[k][0]} ${tr(...shapes[k].slice(1))}</span>`;
      const [ink,dash,zh,en]=inks[k];
      return `<span><svg width="30" height="12"><path d="M0 6H28" stroke="${ink}" stroke-dasharray="${dash}"/>${['membership','equivalent'].includes(k)?'':`<path d="M22 2L29 6 22 10" fill="${ink}"/>`}</svg>${tr(zh,en)}</span>`;
    }).join('');
    scale(1,true);
    const focus=g.nodes.find(n=>n.focus);
    const current=view!=='dual'&&focus?focus.id:id;
    $('#serial').textContent=`${({science:'I',lean:'II',dual:'III'})[view]}  ·  ${current.startsWith('lean:')?'Lean':current}`;
    $('h1').textContent=entries.get(current)?.name||g.title;
    $('#info').innerHTML=[g.summary,...g.details].map(t=>`<p>${esc(t)}</p>`).join('');
    const read=$('#read');
    read.hidden=!entries.has(current);
    read.textContent=tr('翻开手稿','Open folio')+'  ↗';
    read.href=`index.html?lang=${lang}&star=${encodeURIComponent(current)}`;
    const others=g.nodes.filter(n=>!n.focus);
    showPremises(view==='science'?id:current);
    directory(g.groups||[{label:tr('移向另一颗星','Follow a star'),
      rows:others.map(n=>({id:n.id,name:entries.get(n.id)?.name||n.title}))}]);
    $('aside').scrollTop=0;
    if(matchMedia('(max-width:1000px)').matches)window.scrollTo(0,0);
  }
  function scale(value,reset=false){
    if(view==='global')return;
    const x=(port.scrollLeft+port.clientWidth/2-chart.offsetLeft)/chart.clientWidth;
    const y=(port.scrollTop+port.clientHeight/2-chart.offsetTop)/chart.clientHeight;
    zoom=Math.max(.35,Math.min(3,value));
    chart.style.width=Math.max(port.clientWidth,Math.min(800,port.clientHeight*1.54))*zoom+'px';
    chart.style.height=port.clientHeight*zoom+'px';
    chart.style.left=Math.max(0,(port.clientWidth-chart.clientWidth)/2)+'px';
    chart.style.top=Math.max(0,(port.clientHeight-chart.clientHeight)/2)+'px';
    port.scrollLeft=(reset ? .5 : x)*chart.clientWidth-port.clientWidth/2;
    port.scrollTop=(reset ? .5 : y)*chart.clientHeight-port.clientHeight/2;
  }
  // Hover and keyboard focus isolate incident edges without changing the subject.
  function trace(target){
    const id=target?.closest('.node')?.dataset.id;
    for(const path of chart.querySelectorAll('.connection')){
      path.classList.toggle('dim',!!id && path.dataset.from!==id && path.dataset.to!==id);
      path.classList.toggle('lit',!!id && (path.dataset.from===id || path.dataset.to===id));
    }
  }
  chart.onpointerover=chart.onfocusin=e=>trace(e.target);
  chart.onpointerleave=chart.onfocusout=()=>trace(null);
  let drag;
  port.onpointerdown=e=>{
    if(view==='global'||e.pointerType!=='mouse'||e.button!==0||e.target.closest('.node'))return;
    drag={x:e.clientX+port.scrollLeft,y:e.clientY+port.scrollTop};
    port.setPointerCapture(e.pointerId);
  };
  port.onpointermove=e=>{
    if(!drag)return;
    port.scrollLeft=drag.x-e.clientX;
    port.scrollTop=drag.y-e.clientY;
  };
  port.onlostpointercapture=()=>{drag=null;};
  $('#minus').onclick=()=>overview ? overview.zoom(.75) : scale(zoom-.25);
  $('#plus').onclick=()=>overview ? overview.zoom(1.4) : scale(zoom+.25);
  $('#fit').onclick=()=>overview ? overview.fit() : scale(Math.min(1,port.clientWidth/Math.min(800,port.clientHeight*1.54)),true);
  window.addEventListener('resize',()=>scale(zoom,true));
  function visit(star,mode=view,language=lang) {
    if(overview && mode==='global' && language===lang && star){
      overview.locate(star);
      return;
    }
    if(overview)history.replaceState(overview.camera(),'');
    if(!star.startsWith('lean:'))anchor=star;
    const params=new URLSearchParams({lang:language,view:mode,star});
    if(!star)params.delete('star');
    if(star.startsWith('lean:'))params.set('anchor',anchor);
    history.pushState(overview && mode==='global' ? overview.camera() : null,'','?'+params);
    render();
  }
  function universeLinks(star){
    const title=tr('知识宇宙','Knowledge Universe');
    $('#space-links span').textContent=title;
    for(const link of document.querySelectorAll('#space-links a')){
      const url=new URL(link.href);
      url.search=new URLSearchParams({lang,layout:'universe'});
      if(star)url.searchParams.set('star',star);
      link.href=url;
      link.title=title+' · '+link.textContent;
      link.setAttribute('aria-label',link.title);
    }
  }
  async function render(){
    overview?.destroy();
    overview=null;
    const token=++generation;
    const params=new URLSearchParams(location.search);
    lang=params.get('lang')==='en'?'en':'zh';
    view=Object.hasOwn(views,params.get('view'))?params.get('view'):(params.has('star')?'science':'global');
    id=params.get('star')||(view==='global'?'':'MB-07.2');
    anchor=id.startsWith('lean:')?params.get('anchor')||'MB-07.2':id;
    if(view!=='lean')id=anchor;
    universeLinks(anchor);
    document.documentElement.lang=lang;
    document.title=tr('知识图谱','Knowledge graph')+' · Atlas Coelestis';
    $('#home small').textContent='← '+tr('返回天穹星图','Return to the Atlas');
    $('#home').href=`index.html?lang=${lang}`+(params.has('star')?'&star='+encodeURIComponent(anchor):'');
    $('#lang').textContent=tr('EN','中文');
    field.placeholder=tr('编号、理论或声明','ID, theory or declaration');
    field.setAttribute('aria-label',field.placeholder);
    for(const button of document.querySelectorAll('[data-view]')){
      const key=button.dataset.view;
      button.textContent=tr(...views[key]);
      button.setAttribute('aria-pressed',key===view);
      button.onclick=()=>{
        if(key==='global'&&overview){overview.fit();return;}
        visit(overview ? overview.subject() : anchor,key);
      };
    }
    for(const [key,zh,en] of [['minus','缩小','Zoom out'],['fit','显示全图','Fit graph'],['plus','放大','Zoom in']]){
      $('#'+key).title=tr(zh,en);$('#'+key).setAttribute('aria-label',tr(zh,en));
    }
    chart.style.display=view==='global'?'none':'';
    $('#network').hidden=view!=='global';
    chart.setAttribute('aria-label',tr(...views[view]));
    matches.hidden=true;field.value='';
    $('h1').textContent=tr('正在展图…','Unfolding the chart…');
    chart.replaceChildren();
    for(const sel of ['#info','#legend','#neighbours','#serial'])$(sel).replaceChildren();
    $('#read').hidden=true;
    try{
      if(!sky){
        const response=await fetch('sky.json');
        if(!response.ok)throw Error('HTTP '+response.status);
        const data=await response.json();
        if(token!==generation)return;
        sky=data;
        for(const t of sky.theories){
          entries.set(t.id,t);
          for(const p of t.propositions||[])if(!p.retired)entries.set(p.id,p);
        }
      }
      if(view==='global'){
        overview=KG.overview({sky,tr,inks,visit,anchor,universeLinks});
        return;
      }
      if(view!=='science')proof=await SpatialProof.load();
      if(token!==generation)return;
      draw(KG[view]({sky,proof,id,tr,limit:22}));
    } catch(error){
      if(token!==generation)return;
      $('h1').textContent=tr('图谱载入失败','Graph unavailable');
      $('#info').textContent=tr('图谱数据暂时无法读取，请稍后重试。','The graph data is temporarily unavailable. Please try again.');
      const retry=document.createElement('button');
      retry.textContent=tr('重新载入','Retry');retry.onclick=render;$('#info').append(retry);
    }
  }
  field.oninput=()=>{
    const q=field.value.toLowerCase().trim();
    matches.hidden=!q;
    if(!q)return;
    const rows=[...entries.values()].filter(r=>[r.id,r.name,r.lean].some(s=>String(s||"").toLowerCase().includes(q)));
    rows.sort((a,b)=>Number(b.id.toLowerCase()===q)-Number(a.id.toLowerCase()===q));
    matches.innerHTML=rows.slice(0,20).map(r=>`<button type="button" data-id="${esc(r.id)}">${esc(r.id)} · ${esc(r.name)}</button>`).join('')||tr('未找到条目','No entries found');
  };
  field.onkeydown=e=>{
    if(e.key==='Enter'&&!matches.hidden)matches.querySelector('button')?.click();
  };
  document.addEventListener('keydown',e=>{
    if(e.key==='Escape')matches.hidden=true;
    if(e.target.matches('.node')&&['Enter',' '].includes(e.key)){
      e.preventDefault();visit(e.target.dataset.id);
    }
  });
  document.addEventListener('click',e=>{
    if(!e.target.closest('.lookup'))matches.hidden=true;
    const node=e.target.closest('[data-id]');
    if(node){matches.hidden=true;field.value='';visit(node.dataset.id);}
  });
  $('#lang').onclick=()=>visit(overview ? overview.subject() : id,view,tr('en','zh'));
  window.addEventListener('popstate',render);
  render();
})();
