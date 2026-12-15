const GalleryWalk = (() => {
  function open(current,options) {
    const {data,lang,select}=options, tr=(a,b)=>lang==='zh'?a:b;
    const stars=data.theories, books=current?[current,...stars.filter(t=>t.dir===current.dir && t!==current),...stars.filter(t=>t.dir!==current.dir)]:stars;
    const dialog=document.createElement('dialog');
    dialog.className='gw';dialog.setAttribute('aria-label',tr('漫步观象台','Walk through the observatory'));
    dialog.innerHTML=`<canvas tabindex="0" aria-label="${tr('拖动转身，WASD 行走','Drag to turn, WASD to walk')}"></canvas>
      <div class="gw-top"><button data-room="library">${tr('藏书阁','Library')}</button><button data-room="observatory">${tr('观象台','Observatory')}</button><button data-room="desk">${tr('书房','Study')}</button>
      <button data-index>${tr('阅览目录','Index')}</button><button data-close aria-label="${tr('返回星空','Return to sky')}">×</button></div>
      <div class="gw-bottom"><output></output><div><button data-move="q">↶</button><button data-move="a">←</button><button data-move="w">↑</button><button data-move="s">↓</button><button data-move="d">→</button><button data-move="e">↷</button></div></div>`;
    const canvas=dialog.querySelector('canvas'), gl=canvas.getContext('webgl',{antialias:true});
    if(!gl)return SpatialRooms.open(current,options);
    document.body.append(dialog); dialog.showModal();canvas.focus();
    let x=0,z=1,yaw=0,drag,animation;
    const output=dialog.querySelector('output');
    const hint=tr('拖动环顾 · WASD 行走 · 点书脊取书，点铭牌阅读','Drag to turn · WASD to walk · Pick a spine or a plaque');
    output.textContent=hint;
    const gallery=Gallery.create(gl,books,lang,draw);
    const focal=()=>Math.min(1.55,canvas.width/canvas.height*1.22);
    function draw(){
      const bay=Gallery.names[Math.round(x/6)+1];
      for(const b of dialog.querySelectorAll("[data-room]")) b.setAttribute("aria-current",String(b.dataset.room===bay));
      const w=canvas.width,h=canvas.height,f=focal(),c=Math.cos(yaw),s=Math.sin(yaw);
      gl.viewport(0,0,w,h);gl.enable(gl.DEPTH_TEST);gl.clearColor(.04,.03,.06,1);
      gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
      gallery.draw([f*h/w,0,0,0,0,f,0,0,0,0,-1.004,-1,0,0,-.1,0],
        [c,0,-s,0,0,1,0,0,s,0,c,0,0,0,0,1],[x,0,z]);
    }
    function resize(){
      const scale=Math.min(2,devicePixelRatio);
      canvas.width=Math.round(canvas.clientWidth*scale);canvas.height=Math.round(canvas.clientHeight*scale);draw();
    }
    function move(key) {
      cancelAnimationFrame(animation);
      const ahead=key==='w'?.35:key==='s'?-.35:0, right=key==='d'?.35:key==='a'?-.35:0;
      yaw+=key==='q'?-.25:key==='e'?.25:0;
      const nx=x+Math.sin(yaw)*ahead+Math.cos(yaw)*right;
      const nz=z-Math.cos(yaw)*ahead+Math.sin(yaw)*right;
      if(Math.abs(Math.abs(nx)-3)<.46 && Math.abs(nz)>.98)return;
      if(Math.abs(nx)<.95 && nz<-.97 || nx>4.3 && nx<7.7 && nz<-.38)return;
      x=Math.min(8.6,Math.max(-8.6,nx));z=Math.min(2.6,Math.max(-1.85,nz));draw();
    }
    function go(index){
      cancelAnimationFrame(animation);output.textContent=hint;
      const start=performance.now(),from=x,depth=z,angle=yaw%(2*Math.PI);
      const duration=matchMedia('(prefers-reduced-motion: reduce)').matches?0:850;
      function step(now){
        const t=duration?Math.min(1,(now-start)/duration):1;
        const k=t*t*(3-2*t);
        x=from+((index-1)*6-from)*k;
        z=depth*(1-Math.min(1,t*4))+.85*Math.max(0,t*4-3);
        yaw=(angle>Math.PI?angle-2*Math.PI:angle< -Math.PI?angle+2*Math.PI:angle)*(1-k);
        draw();if(t<1)animation=requestAnimationFrame(step);
      }
      step(start);canvas.focus();
    }
    function read(room,theory=current) {
      SpatialRooms.open(theory,{...options,room,select:id=>{dialog.close();select(id);}});
    }
    function aim(e){
      const rect=canvas.getBoundingClientRect(),k=2/(rect.height*focal());
      const a=(e.clientX-rect.left-rect.width/2)*k,b=(rect.top+rect.height/2-e.clientY)*k;
      const c=Math.cos(yaw),s=Math.sin(yaw);
      return gallery.hit([x,0,z],[a*c+s,b,a*s-c])?.item.action;
    }
    canvas.onpointerdown=e=>{cancelAnimationFrame(animation);canvas.setPointerCapture(e.pointerId);drag={x:e.clientX,y:e.clientY,yaw};};
    canvas.onpointermove=e=>{
      if(drag){yaw=drag.yaw-(e.clientX-drag.x)*.006;draw();return;}
      const a=aim(e),t=a?.book && stars.find(t=>t.id===a.book);
      canvas.style.cursor=a?'pointer':'grab';
      output.textContent=t?t.id+' · '+spatialTitle(t,lang):hint;
    };
    canvas.onpointercancel=()=>{drag=null;};
    canvas.onpointerup=e=>{
      const click=drag && Math.hypot(e.clientX-drag.x,e.clientY-drag.y)<7;drag=null;
      if(!click)return;
      const action=aim(e);
      if(action?.bay!=null)go(action.bay);
      else if(action?.step)gallery.pageShelf(action.step);
      else if(action?.book)read('library',stars.find(t=>t.id===action.book));
      else if(action==='sky')dialog.close();
      else if(action==='almanac'){dialog.close();options.time.open();}
      else if(action)read(action);
    };
    dialog.onclick=e=>{
      const b=e.target.closest('button');if(!b)return;
      if(b.dataset.room)go(Gallery.names.indexOf(b.dataset.room));
      if(b.dataset.move)move(b.dataset.move);
      if(b.hasAttribute('data-index'))read('observatory');
      if(b.hasAttribute('data-close'))dialog.close();
    };
    dialog.onkeydown=e=>{
      const key=({ArrowUp:'w',ArrowDown:'s',ArrowLeft:'q',ArrowRight:'e'})[e.key]||e.key.toLowerCase();
      if(/^[wasdqe]$/.test(key)){e.preventDefault();move(key);}
    };
    addEventListener('resize',resize); resize();
    dialog.onclose=()=>{cancelAnimationFrame(animation);removeEventListener('resize',resize);gallery.dispose();gl.getExtension('WEBGL_lose_context')?.loseContext();dialog.remove();};
  }
  return {open};
})();
