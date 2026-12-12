// Each pin is one entry. Only the horizontal coordinate encodes a date.
window.AnnalsScene = (() => {
  const tools = [
    ['almanac','星河年鉴 · 理论谱系','Almanac · Theory families'],
    ['scholars','群贤星座','Scholars'],
    ['clocks','项目历史','Project history']
  ];

  function render(root,{api,star,open,select,tr}) {
    const groups=new Map();
    for(const t of api.stars){
      const year=t.referenceYear || null;
      if(!groups.has(year))groups.set(year,[]);
      groups.get(year).push(t);
    }
    const years=[...groups.keys()].filter(Boolean).sort((a,b)=>a-b);
    const first=years[0],last=years.at(-1);
    if(groups.has(null))years.push(null);
    const undated=tr('未纪年','Undated');
    let focus=star || groups.get(first || null)[0];
    const scene=document.createElement('section');
    scene.className='annals-scene';
    scene.innerHTML=`
      <div class="annals-key">
        <span>${tr('每颗星代表一条理论，横坐标为所引文献的最早出版年。此年份不能判定首创时间。',
          'Each star marks one theory by its earliest cited publication. Dates do not establish priority.')}</span>
        <button type="button" class="annals-pause">${tr('Ⅱ 暂停流光','Ⅱ Pause flow')}</button>
      </div>
      <svg class="annals-water" aria-hidden="true"></svg>
      <div class="annals-picker">
        <button type="button" aria-label="${tr('上一个年份','Previous year')}">←</button>
        <select aria-label="${tr('文献年份','Publication year')}"></select>
        <button type="button" aria-label="${tr('下一个年份','Next year')}">→</button>
        <select aria-label="${tr('此年条目','Entries for this year')}"></select>
      </div>
      <div class="annals-playback">
        <button type="button" data-annals="sands">${tr('▷ 按年播放','▷ Play by year')}</button>
        <small>${tr('上图按年份跨度排列，播放时每个有文献的年份等长。','The chart uses elapsed years. Playback gives each cited year equal time.')}</small>
      </div>
      <div class="annals-source" aria-live="polite" aria-atomic="true">
        <button type="button"></button>
        <p></p>
      </div>
      <div class="annals-tools">${tools.map(([key,zh,en])=>
        `<button type="button" data-annals="${key}">${tr(zh,en)} ↗</button>`).join('')}</div>`;
    root.append(scene);
    const river=scene.querySelector('svg');
    const [yearMenu,entryMenu]=scene.querySelectorAll('select');
    const pause=scene.querySelector('.annals-pause'),title=scene.querySelector('.annals-source button');
    const [back,next]=scene.querySelectorAll('.annals-picker button');
    const citation=scene.querySelector('p');
    years.forEach(y=>yearMenu.add(new Option(y || undated)));
    pause.onclick=()=>{
      const paused=scene.classList.toggle('annals-paused');
      pause.textContent=paused?tr('▷ 继续流光','▷ Resume flow'):tr('Ⅱ 暂停流光','Ⅱ Pause flow');
    };
    for(const btn of scene.querySelectorAll('[data-annals]')){
      btn.onclick=()=>open(btn.dataset.annals,focus);
    }
    title.onclick=()=>select(focus);
    const chooseYear=i=>show(groups.get(years[i])[0]);
    back.onclick=()=>chooseYear(yearMenu.selectedIndex-1);
    next.onclick=()=>chooseYear(yearMenu.selectedIndex+1);
    yearMenu.onchange=()=>chooseYear(yearMenu.selectedIndex);
    entryMenu.onchange=()=>show(api.byId.get(entryMenu.value));

    const pins=new Map();
    function show(t){
      focus=t;
      const year=t.referenceYear || null;
      const index=years.indexOf(year);
      yearMenu.selectedIndex=index;
      back.disabled=index===0;
      next.disabled=index===years.length-1;
      const entries=groups.get(year);
      entryMenu.replaceChildren(...entries.map((s,i)=>new Option(`${i+1}/${entries.length} · ${s.id} · ${s.name}`,s.id)));
      entryMenu.value=t.id;
      title.textContent=t.name+'  ↗';
      title.setAttribute('aria-label',tr('选中理论 ','Select theory ')+t.id+' · '+t.name);
      citation.textContent=t.ref || tr('暂无可核对的文献记录。','No citation is recorded.');
      mark();
    }

    function mark(){
      const marker=river.querySelector('.annals-mark');
      if(!marker)return;
      const pin=pins.get(focus);
      if(!pin){marker.replaceChildren();return;}
      const {x,y}=pin;
      const label=Math.max(46,Math.min(river.clientWidth-46,x));
      marker.innerHTML=`<path d="M${label} 53 L${x} ${y-19} M${x} ${y+19} V254" stroke-dasharray="2 4"/>
        <text x="${label}" y="30">${focus.referenceYear}</text>
        <text x="${label}" y="47">${Atlas.escape(focus.id)}</text>
        <g transform="translate(${x} ${y})">
          <circle r="18" stroke-dasharray="1 3"/><circle r="13"/>
          <path fill="#ffe9af" d="M0-19L3-3 14 0 3 3 0 19-3 3-14 0-3-3Z"/>
        </g>`;
    }

    function draw(){
      const width=river.clientWidth;
      if(!width || !first)return;
      const span=width-60;
      const rank=y=>(y-first)/(last-first || 1);
      const position=u=>30+span*u;
      const mid=u=>150+34*Math.sin(7.8*u-1)+13*Math.sin(13*u+.5);
      river.setAttribute('viewBox',`0 0 ${width} 282`);
      let lines='';
      for(let lane=-16;lane<=16;lane++){
        const points=[];
        for(let step=-15;step<=95;step++){
          const u=step/80;
          const y=mid(u)+lane*(2.5+1.25*Math.sin(13*u+.08*lane))+7*Math.cos(17*u+lane*.32);
          points.push(position(u).toFixed(1)+' '+y.toFixed(1));
        }
        const d='M'+points.join('L');
        lines+=`<path d="${d}" stroke="${lane%5?'#ada8f2':'#f7cb92'}"/>`;
        if(lane%7===0)lines+=`<path class="annals-ray" d="${d}" style="animation-delay:${lane*.7}s"/>`;
      }
      let axis=`<path d="M30 254H${width-30}"/>`,dots='';
      for(let year=first;year<=last;year++){
        const x=position(rank(year));
        const edge=year===first || year===last;
        if(edge || !(year%5))axis+=`<path d="M${x} 254v-${edge||year%50===0?10:4}"/>`;
        if(edge || (!(year%(width>650?50:100)) && x>82 && x<width-82))
          axis+=`<text x="${x}" y="275">${year}</text>`;
        const entries=groups.get(year);
        if(!entries)continue;
        const u=rank(year);
        entries.forEach((t,i)=>{
          const y=mid(u)+((i+.5)/entries.length-.5)*82+6*Math.sin(year*2.7);
          pins.set(t,{x,y});
          dots+=`<circle cx="${x}" cy="${y}" r="${width<600?1.35:2}"><title>${year} · ${t.id} · ${Atlas.escape(t.name)}</title></circle>`;
        });
      }
      river.innerHTML=`<g class="annals-currents">${lines}</g><g class="annals-axis">${axis}</g>
        <g fill="#ffdda5">${dots}</g><g class="annals-mark"></g>`;
      mark();
    }
    // The two native menus offer the same selection at every screen size.
    river.onclick=e=>{
      const box=river.getBoundingClientRect();
      let best=Infinity,hit;
      for(const [t,pin] of pins){
        const distance=Math.hypot(pin.x-(e.clientX-box.left),pin.y-(e.clientY-box.top));
        if(distance<best){best=distance;hit=t;}
      }
      if(hit)show(hit);
    };
    if(!first)river.hidden=true;
    draw();
    show(focus);
    const observer=new ResizeObserver(draw);
    observer.observe(river);
    return ()=>observer.disconnect();
  }
  return {render};
})();
