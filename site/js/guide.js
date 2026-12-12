// Plain-language glosses share the Observatory's bilingual tool catalogue.
window.AtlasGuide=(()=>{
  const hints={
    hall:['打开四个空间，或用中文、英文查找工具。','Open the four spaces or find a tool in English or Chinese.'],
    sky:['转动星图，找一条理论的前提、后续和相关理论。','Explore the chart, prerequisites and related theories.'],
    annals:['按所引文献的年份找理论。年份不能判定谁最早提出它。','Find theories by the year of a cited work. This date does not establish priority.'],
    stacks:['查文献、读 Lean 证明、做数值实验，或寻找待证明的命题。','Find sources, read Lean proofs, try numerical examples or look for open work.'],
    desk:['点手稿看足迹、羽毛笔写批注、蜡封提纠错。桌下可编排私人航线。','Use the manuscript for history, the quill for notes and the seal for corrections. Plan a route below the desk.'],
    recent:['查看最近读过的手稿。','Reopen a recently read folio.'],
    errata:['核对当前条目，准备给编者的纠错建议。','Review this entry and prepare a correction for the editors.'],
    cover:['翻开卷首语，读卢克莱修的《物性论》。','Open the bookplate to read Lucretius on the nature of things.'],
    compass:['找一颗未读的星、查看收藏，或在两条理论间寻找最短路径。','Find an unread star, revisit favorites or trace a shortest path between theories.'],
    mode:['切换星图的显示方式，按前置关系、文献年代或证明状态看星。','Explore the same stars by prerequisites, publication year or proof status.'],
    orbit:['围绕这条理论查看相关条目，或深入已有的 Lean 引用。','Explore related entries and available Lean references around this theory.'],
    selected:['回到星盘，继续阅读这条理论。','Return to the chart and read this entry.'],
    guide:['查看图标、画中物件和工具名称的解释。','Look up icons, objects in the paintings and tool names.'],
    year:['把预览的理论带到其他空间。若已选中，点上方编号返回手稿。','Select this entry across spaces. Use the ID above to return to its folio.']
  };
  const groups=[
    ['sky','cosmos tours plates art roam ripple relations gemini gravitas'],
    ['annals','almanac sands scholars clocks'],
    ['stacks','papers shelves formula interior foundations anatomia variants lab hypotheses limitsLab symbols frontier gaps'],
    ['desk','letters notes routes music']
  ];
  const controls=[
    ['弦月 · 观象台','Crescent · Observatory','hall'],
    ['罗盘','Compass','compass'],
    ['Ⅱ / ▷','Ⅱ / ▷','rotation'],['✧ / ↩','✧ / ↩','quiet'],['黑胶唱片','Record','music'],
    ['行星系','Planetary system','orbit']
  ];
  const sheet=document.createElement('dialog'),tip=document.createElement('div');
  const routeId='SS-01',routeKey='atlas-first-reading-seen';
  let api,tr,tools,rooms,target,timer,hideTimer,routeActive=false;

  function routeCard(step,title,copy,finish,returnFocus){
    const card=document.createElement('aside');
    card.className='atlas-route';
    card.dataset.step=step;
    card.setAttribute('aria-labelledby','atlas-route-'+step);
    card.innerHTML=`<h3 id="atlas-route-${step}" tabindex="-1">${title}</h3><p>${copy}</p>
      <div class="route-actions"><button type="button" class="atlas-action" data-route-end>${finish}</button></div>`;
    card.querySelector('[data-route-end]').onclick=()=>{
      routeActive=false;
      document.querySelectorAll('.atlas-route').forEach(note=>note.remove());
      returnFocus()?.focus({preventScroll:true});
    };
    return card;
  }
  function chartRoute(){
    if(!routeActive)return;
    const star=api.byId.get(routeId);
    const card=routeCard('chart',tr('第一次读星','A first reading'),
      tr('按理论名或编号搜索星图。先读 SS-01 的布拉格衍射条件。',
        'Search by theory name or ID. Try SS-01, the Bragg diffraction entry.'),
      tr('跳过引导','Skip guide'),()=>document.querySelector('.masthead .atlas-help'));
    card.id='atlas-first-route';
    const next=document.createElement('button');
    next.type='button';next.className='atlas-action';next.dataset.routeOpen='';
    next.textContent=tr('打开 SS-01','Open SS-01');
    next.onclick=()=>{
      api.select(star);
      document.getElementById('atlas-route-folio')?.focus();
    };
    card.querySelector('.route-actions').prepend(next);
    const previous=document.getElementById(card.id);
    if(previous)previous.replaceWith(card);
    else document.querySelector('.controls').after(card);
    return card;
  }
  function startRoute(){
    if(!api.byId.has(routeId))return;
    routeActive=true;
    try{localStorage.setItem(routeKey,'1');}catch{}
    return chartRoute();
  }
  function introduce(){
    const query=new URLSearchParams(location.search);
    if(query.has('star')||query.has('space'))return;
    try{if(localStorage.getItem(routeKey))return;}catch{}
    startRoute();
  }
  function folioRoute(nav,star){
    if(!routeActive||star.id!==routeId)return;
    nav.before(routeCard('folio',tr('SS-01 手稿','The SS-01 folio'),
      tr('手稿收录理论的适用设定、形式化状态和来源。打开「公式与 Lean」，查看衍射公式怎样写成 Lean 声明。',
        'The folio records the setting, formalization status and sources. Open Formula &amp; Lean to see how the diffraction formula is written in Lean.'),
      tr('跳过引导','Skip guide'),()=>nav.querySelector('[data-tool=formula]')));
  }
  function formulaRoute(article,star){
    if(!routeActive||star.id!==routeId)return;
    article.prepend(routeCard('formula',tr('从公式到声明','From formula to declaration'),
      tr('选择公式或按键中的 λ，查看 Lean 声明里的对应文字。关闭此窗口可回到手稿。',
        'Choose λ in the formula or on its button to highlight the matching Lean text. Close this window to return to the folio.'),
      tr('结束引导','Finish guide'),()=>article.querySelector('.rs-keys button')||
        article.closest('dialog').querySelector('[data-close]')));
  }
  function explain(key){
    const row=tools[key];
    return row?tr(row[2],row[3]):tr(...hints[key]);
  }
  function tag(el,key){
    if(!el||(!tools[key]&&!hints[key]))return;
    el.dataset.gloss=key;
    el.setAttribute('aria-description',explain(key));
  }
  function describe(root){
    for(const b of root.querySelectorAll('[data-tool],[data-stacks-tool],[data-annals],.hall-nav [data-room],[data-cover],[data-hall],.hall-star,.annals-source button,[data-planets]')){
      const d=b.dataset;
      tag(b,d.tool||d.stacksTool||d.annals||d.room||(b.matches('[data-cover]')?'cover':b.matches('[data-hall]')?'hall':b.matches('.hall-star')?'selected':b.matches('[data-planets]')?'orbit':'year'));
    }
  }
  function button(){
    const b=document.createElement('button');
    b.type='button';b.className='atlas-help';b.textContent='?';
    b.setAttribute('aria-label',tr('使用说明','Visitor guide'));b.setAttribute('aria-haspopup','dialog');
    tag(b,'guide');b.onclick=()=>show();
    return b;
  }
  function show(){
    hide();
    const headings={clocks:['项目历史 · 双重纪年与星图版次','Project history · Two chronologies and Editions'],
      sands:['按年播放 · 时间的尘埃','Play by year · Sands of time']};
    const pair=(name,text)=>`<dt>${name}</dt><dd>${text}</dd>`;
    const current=document.querySelector('#instrument-desk[open]')?.dataset.room;
    if(sheet.open)return;
    sheet.innerHTML=`<header><h2 id="guide-heading">${tr('使用说明','Visitor guide')}</h2><button data-close autofocus aria-label="${tr('关闭','Close')}">×</button></header>
      <p>${tr('在星图上搜索编号或理论名。点星读条件、文献和证明。点弦月后，搜索框改为查找工具。','Search the chart for a theory or ID. Select a star to read its assumptions, citations and proofs. Inside the crescent, search for tools instead.')}</p>
      <button type="button" class="atlas-action" data-replay>${tr('开始 SS-01 引导','Start the SS-01 guide')}</button>
      <details ${!current||current==='hall'?'open':''}><summary>${tr('星盘上的符号','Chart controls')}</summary><dl>${controls.map(([zh,en,k])=>pair(tr(zh,en),explain(k))).join('')}</dl></details>
      ${groups.map(([id,keys],i)=>`<details ${id===current?'open':''}><summary>${tr(rooms[i][1],rooms[i][2])}</summary><p>${explain(id)}</p><dl>${keys.split(' ').map(k=>pair(tr(...(headings[k]||tools[k])),explain(k))).join('')}</dl></details>`).join('')}`;
    sheet.querySelector('[data-close]').onclick=()=>sheet.close();
    sheet.querySelector('[data-replay]').onclick=()=>{
      sheet.close();
      Instruments.leave();
      atlasBook.close();
      document.getElementById('home').click();
      startRoute()?.querySelector('h3').focus({preventScroll:true});
    };
    sheet.showModal();sheet.scrollTop=0;
  }
  function hide(){
    clearTimeout(timer);clearTimeout(hideTimer);target=null;tip.remove();
  }
  function reveal(el){
    if(!el.isConnected||!el.getClientRects().length||el!==target)return;
    const key=el.dataset.gloss;
    const name=el.getAttribute('aria-label')||tools[key]&&tr(...tools[key].slice(0,2))||'';
    tip.textContent=(name?name+'　':'')+el.getAttribute('aria-description');
    (el.closest('dialog')||document.body).append(tip);
    const r=el.getBoundingClientRect(),w=tip.offsetWidth,h=tip.offsetHeight;
    tip.style.left=Math.max(8,Math.min(innerWidth-w-8,r.left+(r.width-w)/2))+'px';
    tip.style.top=Math.max(6,r.top>h+12?r.top-h-6:Math.min(innerHeight-h-6,r.bottom+6))+'px';
  }
  function begin(e){
    if(e.pointerType==='touch')return;
    const el=e.target.closest('[data-gloss]');
    if(el===target&&el){clearTimeout(hideTimer);return;}
    if(!el||e.type==='focusin'&&!el.matches(':focus-visible'))return;
    hide();target=el;
    // These controls already expose their current action as an accessible name.
    if(el.hasAttribute('aria-label'))el.removeAttribute('title');
    timer=setTimeout(()=>reveal(el),e.type==='focusin'?100:380);
  }
  function init(context,catalog,spaces){
    api=context;tr=api.tr;tools=catalog;rooms=spaces;
    hints.rotation=['暂停或继续星盘自转。漫游时控制漫游进度。','Pause or resume rotation, or pause a guided drift.'];
    hints.quiet=['收起导航静观星空，点回转箭头恢复。','Hide the controls. Use the return arrow to bring them back.'];
    sheet.id='atlas-guide';sheet.className='atlas-instrument';sheet.setAttribute('aria-labelledby','guide-heading');document.body.append(sheet);
    tip.id='atlas-gloss';tip.setAttribute('aria-hidden','true');
    document.addEventListener('pointerover',begin);
    document.addEventListener('focusin',begin);
    document.addEventListener('pointerout',e=>{
      if(target?.contains(e.target)&&!target.contains(e.relatedTarget))hideTimer=setTimeout(hide,140);
    });
    tip.onpointerenter=()=>clearTimeout(hideTimer);
    tip.onpointerleave=hide;
    document.addEventListener('focusout',e=>{if(target===e.target)hide();});
    for(const name of ['pointerdown','scroll','close'])document.addEventListener(name,hide,true);
    addEventListener('resize',hide);
    document.addEventListener('keydown',e=>{
      if(e.key==='Escape'&&tip.isConnected){e.preventDefault();e.stopPropagation();hide();}
      else if(e.key==='?'&&!e.ctrlKey&&!e.altKey&&!e.metaKey&&!e.target.closest('input,textarea,select,[contenteditable],dialog:not(#instrument-desk,.codex)')&&!document.querySelector('dialog[open]:not(#instrument-desk,.codex)')){
        e.preventDefault();show();
      }
    },true);
  }
  function refresh(){
    hide();
    for(const [sel,key] of [['.masthead img','hall'],['#instruments','hall'],['#modePick','mode'],['.voyage-entry','compass'],['#drift','rotation'],['#veil','quiet'],['#nocturne','music'],['.orbis-small','art']])tag(document.querySelector(sel),key);
    const head=document.querySelector('.masthead h1');
    head.querySelector('.atlas-help')?.remove();head.append(button());
    chartRoute();
  }
  return {init,refresh,tag,describe,button,introduce,folioRoute,formulaRoute};
})();
