// Only explicit catalogue edges determine the layout. Lean is an independent overlay.
(() => {
  const relations=['depends','generalizes','approximates','equivalent'];
  const layouts=new WeakMap();
  function network(sky){
    if(layouts.has(sky))return layouts.get(sky);
    const stars=sky.theories.map(t=>({...t}));
    const dirs=sky.directions.map(d=>({...d,stars:stars.filter(s=>s.dir===d.n)}));
    const byId=new Map(stars.map(s=>[s.id,s]));
    const random=AtlasLayout.rng(7);
    const dust=Array.from({length:1900},()=>({x:random()*4000-2000,y:random()*4000-2000,s:.5+random(),a:.1+random()*.35}));
    const edges=[],parents=new Map(),linked=new Set();
    for(const star of stars){
      for(const p of star.propositions||[])if(!p.retired)parents.set(p.id,star);
      for(const kind of relations)for(const target of star[kind]||[]){
        const other=byId.get(target);
        if(!other||other===star)continue;
        edges.push({a:star,b:other,kind});
        linked.add(star);linked.add(other);
      }
    }
    const groups=KG.clusterLayout(stars,edges);
    const result={stars,dirs,byId,dust,groups,edges,parents,isolates:stars.length-linked.size};
    layouts.set(sky,result);
    return result;
  }
  function projection(byId,proof){
    const {roots}=KG.indexRoots(byId,proof);
    const pairs=new Map();
    for(const a of roots.values()){
      if(!a.parent)continue;
      for(const ref of a.deps){
        const b=roots.get(ref);
        if(!b?.parent||a.parent===b.parent)continue;
        const key=a.parent+'>'+b.parent;
        pairs.set(key,{a:byId.get(a.parent),b:byId.get(b.parent),kind:'calls'});
      }
    }
    return [...pairs.values()];
  }
  KG.network=network;
  KG.projection=projection;
  KG.overview=function({sky,tr,inks,visit,anchor,universeLinks}){
    const $=s=>document.querySelector(s), esc=Atlas.escape;
    const canvas=$('#network'), ctx=canvas.getContext('2d'), tip=$('#hover');
    const {stars,dirs,byId,dust,groups,edges,parents,isolates}=network(sky);
    const controller=new AbortController(), {signal}=controller;
    const listen=(type,fn)=>canvas.addEventListener(type,fn,{signal,passive:false});
    const sprite=StarGlyphs.glyphCanvas(0,36);
    const reach=Math.max(Atlas.plateRadius,...stars.map(s=>Math.hypot(s.x,s.y)+60));
    let w,h,base,x=0,y=0,z=1,selected,subject='',hover,proofEdges,frame,flight;
    const name=d=>tr(d.zh,d.en);
    const info=$('#info'),list=$('#neighbours');
    $('#serial').textContent='ATLAS  ·  '+tr('全图','Overview');
    $('h1').textContent=tr('知识图谱','Knowledge graph');
    canvas.setAttribute('aria-label',tr('知识图谱。方向键移动，加减键缩放。也可搜索编号或按方向浏览。','Knowledge graph. Pan with arrow keys, zoom with + or −, or use search and the direction index.'));
    info.innerHTML=`<p>${tr(`${stars.length} 个理论 · ${edges.length} 条目录关系`,`${stars.length} theories · ${edges.length} catalogue links`)}</p>
      <p>${tr(`按目录关系聚成 ${groups.length} 个星团。外围 ${isolates} 颗暗星尚无目录连线。`,`${groups.length} clusters from catalogue links. The outer halo holds ${isolates} theories without links.`)}</p>
      <label><input type="checkbox" checked id="catalogue">${tr('科学关系','Catalogue relations')}</label>
      <label><input type="checkbox" id="references">${tr('跨理论 Lean 引用','Cross-theory Lean references')}</label>
      <div id="coverage"></div><div id="chosen" aria-live="polite"></div>`;
    const catalogue=$('#catalogue'),references=$('#references');
    const keys=()=>$('#legend').innerHTML=(catalogue.checked?relations:[]).concat(references.checked&&proofEdges?['calls']:[]).map(k=>{
      const [ink,dash,zh,en]=inks[k];
      return `<span><svg width="27" height="10"><path stroke="${ink}" stroke-width="2" stroke-dasharray="${dash}" d="M0 5H27"/></svg>${tr(zh,en)}</span>`;
    }).join('');
    catalogue.onchange=()=>{keys();schedule();};
    references.onchange=async()=>{
      const status=$('#coverage');
      if(references.checked&&!proofEdges){
        status.textContent=tr('正在读取 Lean 快照…','Reading Lean snapshot…');
        try{
          const proof=await SpatialProof.load();
          if(signal.aborted)return;
          proofEdges=projection(byId,proof);
        }catch(error){
          if(signal.aborted)return;
          references.checked=false;status.textContent=error.message;return;
        }
      }
      status.textContent=references.checked?tr(`${proofEdges.length} 个有向理论对。只计归属唯一的编号声明间的直接引用。`,`${proofEdges.length} ordered theory pairs from direct numbered references with unique parents.`):'';
      keys();schedule();
    };
    function describe(){
      universeLinks(subject);
      const box=$('#chosen');
      const url=new URL(location.href);
      if(subject)url.searchParams.set('star',subject);else url.searchParams.delete('star');
      url.searchParams.set('view','global');
      history.replaceState(history.state,'',url);
      $('#home').href='index.html?lang='+tr('zh','en')+(subject?'&star='+encodeURIComponent(subject):'');
      if(!selected){
        box.textContent=tr('滚轮或双指缩放，拖动平移。点亮一颗星，再点一次进入局部关系。','Zoom with wheel or pinch. Drag to pan. Select a star, then select it again to open its neighbourhood.');
        return;
      }
      box.innerHTML=`<p>${esc(subject)} · ${esc(selected.name)}</p><button class="local">${tr('进入局部关系','Open neighbourhood')} ↗</button>`;
      box.querySelector('button').onclick=()=>visit(subject,'science');
    }
    let filter;
    function directory(byField=false){
      list.innerHTML=`<h2>${byField?tr('按方向探索','Explore by direction'):tr('按星团探索','Explore clusters')}</h2>
        <button>${byField?tr('改按星团查找','Browse clusters'):tr('改按学科方向查找','Browse directions')} ⇄</button>`;
      list.querySelector('button').onclick=()=>directory(!byField);
      if(!byField){
        const hint=document.createElement('p');
        hint.textContent=tr('以团内连接最多的理论作路标。星位表示编目联系，不代表科学等价。','Labels identify the most connected member. Proximity reflects catalogue links, not equivalence.');
        list.append(hint);
      }
      for(const d of byField?dirs:groups){
        const title=byField?name(d):d.hub.name, code=byField?String(d.n).padStart(2,'0'):d.hub.id;
        const b=document.createElement('button');
        b.className='directions';
        b.innerHTML=`<span><b>${esc(code)}</b>　${esc(title)}</span><small>${d.stars.length}</small>`;
        b.onclick=()=>{
          selected=null;subject='';describe();
          filter=new Set(d.stars);
          if(byField)fly(0,0,1);
          else fly(d.cx,d.cy,Math.min(15,1160/d.rc));
          list.innerHTML=`<button>← ${tr('返回索引','Back to index')}</button><h2>${esc(title)}</h2>`;
          list.firstChild.onclick=()=>{filter=null;directory(byField);fly(0,0,1);};
          for(const s of d.stars){
            const row=document.createElement('button');
            row.textContent=s.id+' · '+s.name;
            row.onclick=()=>locate(s.id);
            list.append(row);
          }
          top();
        };
        list.append(b);
      }
    }
    function top(){
      $('aside').scrollTop=0;
      if(matchMedia('(max-width:1000px)').matches)window.scrollTo(0,0);
    }
    function schedule(){
      if(!frame)frame=requestAnimationFrame(paint);
    }
    function resize(){
      w=canvas.clientWidth;h=canvas.clientHeight;
      const dpr=Math.min(devicePixelRatio,2);
      canvas.width=w*dpr;canvas.height=h*dpr;ctx.setTransform(dpr,0,0,dpr,0,0);
      base=Math.min(w,h)*.465/reach;
      schedule();
    }
    const X=s=>w/2+(s.x-x)*base*z, Y=s=>h/2+(s.y-y)*base*z;
    const landmarks=groups.filter(g=>g.stars.length>=5);
    function paint(now){
      frame=0;
      if(flight){
        const t=Math.min(1,(now-flight.start)/600), f=t*t*(3-2*t);
        x=flight.x+(flight.tx-flight.x)*f;y=flight.y+(flight.ty-flight.y)*f;
        z=flight.z+(flight.tz-flight.z)*f;
        if(t<1)schedule();else flight=null;
      }
      const bound=reach*Math.min(1,(z-1)/2);
      x=Math.max(-bound,Math.min(bound,x));
      y=Math.max(-bound,Math.min(bound,y));
      ctx.clearRect(0,0,w,h);
      ctx.fillStyle='#d1dff7';
      for(const d of dust){ctx.globalAlpha=d.a;ctx.fillRect(X(d),Y(d),d.s,d.s);}
      ctx.globalAlpha=.42;ctx.strokeStyle='#d1af71';ctx.lineWidth=.8;
      for(const r of [1,1.017]){
        ctx.setLineDash(r===1?[]:[1,4]);ctx.beginPath();ctx.arc(X({x:0}),Y({y:0}),reach*base*z*r,0,Math.PI*2);ctx.stroke();
      }
      const focal=hover||selected,near=new Set();
      // Faint pools of light follow the measured extent of each community.
      for(const g of landmarks){
        const u=X(g.hub),v=Y(g.hub),r=g.rc*base*z*1.2;
        if(u+r<0||u-r>w||v+r<0||v-r>h)continue;
        const halo=ctx.createRadialGradient(u,v,0,u,v,r);
        halo.addColorStop(0,'#7baee3');halo.addColorStop(1,'#7baee300');
        ctx.globalAlpha=filter?.has(g.hub) ? .18 : .095/Math.sqrt(z);
        ctx.fillStyle=halo;ctx.fillRect(u-r,v-r,2*r,2*r);
      }
      const draw=({a,b,kind})=>{
        const lit=focal===a||focal===b;
        if(lit){near.add(a);near.add(b);}
        const ax=X(a),ay=Y(a),bx=X(b),by=Y(b);
        if(Math.max(ax,bx)<0||Math.min(ax,bx)>w||Math.max(ay,by)<0||Math.min(ay,by)>h)return;
        const [ink,dash]=inks[kind];
        ctx.strokeStyle=ink;
        ctx.globalAlpha=lit ? 1 : focal || (filter&&(!filter.has(a)||!filter.has(b))) ? .09 : kind==='calls' ? .85 : .41;
        ctx.lineWidth=lit?1.8:kind==='calls'?1.35:.85;
        ctx.setLineDash(dash?dash.split(' ').map(Number):[]);
        ctx.beginPath();ctx.moveTo(ax,ay);ctx.lineTo(bx,by);ctx.stroke();
        const length=Math.hypot(bx-ax,by-ay);
        if(kind!=='equivalent'&&(lit||z>4)&&length>26){
          ctx.save();ctx.setLineDash([]);ctx.translate(bx,by);ctx.rotate(Math.atan2(by-ay,bx-ax));
          ctx.beginPath();ctx.moveTo(-15,-3);ctx.lineTo(-9,0);ctx.lineTo(-15,3);ctx.stroke();ctx.restore();
        }
      };
      if(catalogue.checked)edges.forEach(draw);
      if(references.checked)proofEdges?.forEach(draw);
      ctx.setLineDash([]);
      const size=Math.min(38,12*Math.sqrt(z));
      for(const s of stars){
        const u=X(s),v=Y(s);
        if(u<-30||u>w+30||v<-30||v>h+30)continue;
        const dim=focal?(!near.has(s)&&s!==focal):filter&&!filter.has(s);
        ctx.globalAlpha=dim ? .22 : s.degree||z>3||s===focal||near.has(s) ? 1 : .53;
        const diameter=size*(s.degree?Math.min(1.6,.83+Math.sqrt(s.degree)*.17):.7);
        ctx.drawImage(sprite,u-diameter/2,v-diameter/2,diameter,diameter);
      }
      ctx.globalAlpha=1;
      const occupied=[];
      function label(text,u,v,color,font){
        ctx.font=font;
        const r=ctx.measureText(text).width/2+5;
        if(u-r<0||u+r>w||v<10||v>h-8||occupied.some(b=>Math.abs(b.u-u)<b.r+r&&Math.abs(b.v-v)<18))return;
        occupied.push({u,v,r});
        ctx.textAlign='center';ctx.lineWidth=4;ctx.strokeStyle='#071423';ctx.strokeText(text,u,v);
        ctx.fillStyle=color;ctx.fillText(text,u,v);
      }
      if(focal){
        StarGlyphs.drawSelectedStar(ctx,focal.id,X(focal),Y(focal));
        occupied.push({u:X(focal),v:Y(focal)+29,r:34});
      }
      ctx.textBaseline='middle';
      if(z>3.5||filter)for(const s of stars)if(s!==focal&&(!filter||filter.has(s))&&X(s)>0&&X(s)<w&&Y(s)>0&&Y(s)<h)
        label(s.id,X(s),Y(s)+17,'#e2eaf6','12px Georgia');
      if(z<5&&!filter)for(const d of landmarks){
        if(z<1.5&&occupied.length>=(w<600?5:11))break;
        if(z<1.5&&occupied.some(b=>Math.hypot(b.u-(w/2+(d.cx-x)*base*z),b.v-(h/2+(d.cy-y-d.rc)*base*z-6))<Math.min(w,h)*.19))continue;
        label(d.hub.id,w/2+(d.cx-x)*base*z,h/2+(d.cy-y-d.rc)*base*z-6,'#f2d499','14px Georgia, Songti SC, serif');
      }
    }
    function fly(tx,ty,tz){
      hover=null;tip.hidden=true;
      if(matchMedia('(prefers-reduced-motion: reduce)').matches){x=tx;y=ty;z=tz;flight=null;}
      else flight={x,y,z,tx,ty,tz,start:performance.now()};
      schedule();
    }
    function locate(id){
      const star=byId.get(id)||parents.get(id);
      if(!star)return;
      if(selected===star&&subject===id){visit(id,'science');return;}
      filter=null;selected=star;subject=id;describe();top();fly(star.x,star.y,Math.max(7,z));
    }
    function fit(){filter=null;selected=null;subject='';describe();directory();fly(0,0,1);}
    function zoom(factor,u=w/2,v=h/2){
      flight=null;tip.hidden=true;hover=null;
      const next=Math.min(32,Math.max(1,z*factor));
      x+=(u-w/2)*(1/z-1/next)/base;y+=(v-h/2)*(1/z-1/next)/base;z=next;
      if(z===1)x=y=0;
      schedule();
    }
    function nearest(u,v){
      let best,dist=17;
      for(const s of stars){
        const gap=Math.hypot(X(s)-u,Y(s)-v);
        if(gap<dist){dist=gap;best=s;}
      }
      return best;
    }
    const down=new Map();
    let moved=false;
    listen('wheel',e=>{e.preventDefault();zoom(Math.exp(-e.deltaY*.0018),e.offsetX,e.offsetY);});
    listen('pointerdown',e=>{
      if(e.button!==0)return;
      canvas.setPointerCapture(e.pointerId);
      down.set(e.pointerId,[e.offsetX,e.offsetY]);moved=down.size>1;flight=null;
    });
    listen('pointermove',e=>{
      const u=e.offsetX,v=e.offsetY,last=down.get(e.pointerId);
      if(!last){
        hover=nearest(u,v);tip.hidden=!hover;
        if(hover)tip.textContent=hover.id+' · '+hover.name;
        canvas.style.cursor=hover?'pointer':'grab';schedule();return;
      }
      if(!moved&&Math.hypot(u-last[0],v-last[1])<4)return;
      moved=true;hover=null;tip.hidden=true;
      const other=[...down].find(([key])=>key!==e.pointerId)?.[1];
      if(other){
        const distance=Math.hypot(last[0]-other[0],last[1]-other[1]);
        if(distance)zoom(Math.hypot(u-other[0],v-other[1])/distance,...other);
      }else{x-=(u-last[0])/(base*z);y-=(v-last[1])/(base*z);}
      down.set(e.pointerId,[u,v]);schedule();
    });
    listen('pointerup',e=>{
      if(!down.delete(e.pointerId)||moved)return;
      const s=nearest(e.offsetX,e.offsetY);
      if(s)locate(s===selected?subject:s.id);
    });
    listen('lostpointercapture',e=>down.delete(e.pointerId));
    listen('pointerleave',()=>{hover=null;tip.hidden=true;schedule();});
    listen('keydown',e=>{
      if(e.key==='Enter'&&subject)visit(subject,'science');
      else if(['+','=','-'].includes(e.key))zoom(e.key==='-' ? .75 : 1.4);
      else if(e.key==='Home')fit();
      else if(e.key.startsWith('Arrow')){
        flight=null;
        x+=({ArrowLeft:-1,ArrowRight:1}[e.key]||0)*80/(base*z);
        y+=({ArrowUp:-1,ArrowDown:1}[e.key]||0)*80/(base*z);schedule();
      }else return;
      e.preventDefault();
    });
    const observer=new ResizeObserver(resize);
    observer.observe(canvas);
    keys();directory();resize();top();
    selected=byId.get(anchor)||parents.get(anchor);
    subject=selected?anchor:'';
    describe();
    const saved=history.state;
    if(saved&&Number.isFinite(saved.z)){
      ({x,y,z}=saved);
      catalogue.checked=saved.catalogue;
      references.checked=saved.references;
      if(references.checked)references.onchange();
      keys();
    }
    const camera=()=>({x,y,z,catalogue:catalogue.checked,references:references.checked});
    return {locate,fit,zoom,camera,subject:()=>subject,destroy(){
      controller.abort();observer.disconnect();cancelAnimationFrame(frame);tip.hidden=true;
    }};
  };
})();
