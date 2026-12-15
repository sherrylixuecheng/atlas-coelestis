window.ProofSpace = (() => {
  const esc=Atlas.escape;
  // Use the same route and tie-breaking as the 2D atlas. Preserve each original arrow.
  const graph=Atlas.graph;
  function route(network,from,to) {
    const ids=network.shortest(from,to);
    if(!ids)return null;
    return ids.slice(1).map((id,i)=>{
      const prev=ids[i];
      const {edge}=network.neighbours.get(prev).find(link=>link.id===id);
      return {...edge,forward:edge.from===prev};
    });
  }
  let dialog,opts,theories,network,from,to,prop,proof,stack,loading,run=0,yaw=0,pitch=.25,zoom=1,mode='route',page=0;
  const tr=Atlas.translator(()=>typeof opts.lang==='function'?opts.lang():opts.lang);
  const current=()=>theories.find(t=>t.id===from);
  const props=()=> (current()?.propositions || []).filter(p=>!p.retired && p.lean);
  const valid=()=>SpatialProof.valid(proof,current(),prop);
  function projection(nodes,links) {
    const points=nodes.map((id,i)=>{
      const a=i*2.399963, radius=.35+.52*Math.sqrt((i+1)/nodes.length), z=Math.sin(i*1.7)*.55;
      const x=i?Math.cos(a)*radius:0, y=i?Math.sin(a)*radius:0;
      const rx=x*Math.cos(yaw)+z*Math.sin(yaw), rz=-x*Math.sin(yaw)+z*Math.cos(yaw);
      const ry=y*Math.cos(pitch)-rz*Math.sin(pitch), depth=y*Math.sin(pitch)+rz*Math.cos(pitch);
      const scale=zoom*1.6/(2.2-depth*.45);
      return {id,x:50+rx*scale*45,y:50+ry*scale*42,depth};
    });
    const pos=new Map(points.map(p=>[p.id,p]));
    const lines=links.map(e=>{const a=pos.get(e.from),b=pos.get(e.to);return a&&b?'<line x1="'+a.x+'" y1="'+a.y+'" x2="'+b.x+'" y2="'+b.y+'"/>':'';}).join('');
    return '<svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">'+lines+'</svg>'+points.map(p=>'<button class="ps-node '+(mode==='proof'?'ps-lean':'')+'" style="left:'+p.x+'%;top:'+p.y+'%;z-index:'+Math.round(10+p.depth*5)+'" data-node="'+esc(p.id)+'" title="'+esc(p.id)+'"><i></i><span>'+esc(mode==='proof'?p.id.split('.').at(-1):p.id)+'</span></button>').join('');
  }
  function draw() {
    const path=route(network,from,to), routeNodes=path ? [from,...path.map(e=>e.forward?e.to:e.from)] : [from,to];
    const allNearby=network.neighbours.get(from).map(link=>link.edge), nearby=allNearby.slice(page*18,(page+1)*18);
    const visualEdges=path?.length?path:nearby, visualNodes=[...new Set([...routeNodes,...visualEdges.flatMap(e=>[e.from,e.to])])];
    const ok=valid(); if(ok && (!stack.length || stack[0]!==prop.lean))stack=[prop.lean];
    const node=ok && proof.nodes[stack.at(-1)], refs=node?(node.deps || []).filter(id=>proof.nodes[id]):[];
    const proofNodes=node?[stack.at(-1),...refs.slice(page*35,(page+1)*35)]:[];
    const proofEdges=proofNodes.slice(1).map(id=>({from:proofNodes[0],to:id}));
    const total=mode==='proof'?refs.length:(path?.length?0:allNearby.length), size=mode==='proof'?35:18;
    const paging=total ? '<div class="ps-paging">'+tr('显示','Showing')+' '+(page*size+1)+'–'+Math.min((page+1)*size,total)+' / '+total+' <button data-page="-1" '+(page===0?'disabled':'')+'>←</button> <button data-page="1" '+((page+1)*size>=total?'disabled':'')+'>→</button></div>' : '';
    const options=theories.map(t=>'<option value="'+esc(t.id)+'">'+esc(t.id)+' · '+esc(t.name)+'</option>').join('');
    const pathText=path===null?'<li>'+tr('目录关系中没有可达路径。','No route through the recorded catalogue relations.')+'</li>':path.length?path.map(e=>'<li><button data-visit="'+esc(e.forward?e.from:e.to)+'">'+esc(e.forward?e.from:e.to)+'</button> <strong>'+esc(e.type)+'</strong> '+(e.forward?'→':'←')+' <button data-visit="'+esc(e.forward?e.to:e.from)+'">'+esc(e.forward?e.to:e.from)+'</button> <small>('+esc(e.from)+' → '+esc(e.to)+')</small></li>').join(''):'<li>'+esc(from)+' · '+tr('起点与终点相同','Source and target are the same')+'</li>';
    const proofBody=loading?tr('正在载入证明引用…','Loading proof references…'):proof===false?'<button data-retry>'+tr('载入失败，重试','Load failed; retry')+'</button>':!ok?tr('此命题暂无精确匹配的证明引用快照。','No exactly matching proof-reference snapshot for this proposition.'):'<code>'+esc(stack.at(-1))+'</code> <small>'+esc(node.kind || '')+(node.truncated?' · '+tr('引用有省略','references truncated'):'')+'</small>'+(stack.length>1?'<button data-back>← '+tr('返回上层','Back')+'</button>':'')+'<div class="ps-refs">'+(refs.length?refs.map((id,i)=>'<button data-ref="'+i+'">'+esc(id)+'</button>').join(''):tr('没有导出的直接引用。','No exported direct references.'))+'</div>';
    dialog.innerHTML='<header class="ps-header"><div><small>ATLAS COELESTIS · PROOF SPACE</small><h2 id="ps-title">'+tr('证明空间与理论路径','Proof space & theory paths')+'</h2></div><button data-close aria-label="'+tr('关闭','Close')+'">×</button></header><div class="ps-layout"><section><div class="ps-controls"><label>'+tr('起点','Source')+' <select data-from>'+options+'</select></label><label>'+tr('终点','Target')+' <select data-to>'+options+'</select></label><button data-mode="route" aria-pressed="'+(mode==='route')+'">'+tr('理论路径','Theory route')+'</button><button data-mode="proof" aria-pressed="'+(mode==='proof')+'">'+tr('证明引用','Proof references')+'</button></div><div class="ps-viewport" aria-label="'+tr('可旋转的透视网络','Rotatable perspective network')+'">'+projection(mode==='proof'?proofNodes:visualNodes,mode==='proof'?proofEdges:visualEdges)+'</div>'+paging+'<div class="ps-controls"><button data-turn="-1" aria-label="'+tr('左转','Rotate left')+'">↶</button><button data-turn="1" aria-label="'+tr('右转','Rotate right')+'">↷</button><button data-tilt="-1" aria-label="'+tr('向上旋转','Tilt up')+'">↑</button><button data-tilt="1" aria-label="'+tr('向下旋转','Tilt down')+'">↓</button><button data-zoom="-1" aria-label="'+tr('缩小','Zoom out')+'">−</button><button data-zoom="1" aria-label="'+tr('放大','Zoom in')+'">+</button><span>'+tr('拖动旋转 · 滚轮缩放 · 位置仅为布局','Drag to rotate · scroll to zoom · positions are illustrative')+'</span></div></section><section class="ps-reading"><h3>'+tr('目录关系最短路径','Shortest catalogue route')+'</h3><p>'+tr('可双向行走；箭头和括号始终显示目录记录的方向。','Routes may be traversed either way; arrows and parentheses retain the recorded direction.')+'</p><ol>'+pathText+'</ol><button data-visit="'+esc(from)+'">'+tr('返回起点星体','Return to source star')+' ↗</button><hr><h3>'+tr('编译证明引用','Compiled proof references')+'</h3><p>'+tr('证明项中的直接引用，与目录关系分开；不推断命题依赖。','Direct references in compiled proof terms are separate from catalogue relations; no proposition dependency is inferred.')+'</p><label>'+tr('命题','Proposition')+' <select data-prop '+(props().length?'':'disabled')+'>'+props().map(p=>'<option value="'+esc(p.id)+'">'+esc(p.id)+' · '+esc(p.name)+'</option>').join('')+'</select></label><div class="ps-proof" aria-live="polite">'+proofBody+'</div></section></div>';
    dialog.querySelector('[data-from]').value=from;dialog.querySelector('[data-to]').value=to;
    if(prop)dialog.querySelector('[data-prop]').value=prop.id;
    dialog.onchange=e=>{page=0;if(e.target.matches('[data-from]')){from=e.target.value;prop=props()[0];stack=[];}else if(e.target.matches('[data-to]'))to=e.target.value;else if(e.target.matches('[data-prop]')){prop=props().find(p=>p.id===e.target.value);stack=[];}draw();};
    dialog.onclick=e=>{const b=e.target.closest('button');if(!b)return;
      if(b.hasAttribute('data-close')){run++;dialog.close();}
      else if(b.dataset.visit){dialog.close();run++;opts.select?.(b.dataset.visit);}
      else if(b.dataset.mode){mode=b.dataset.mode;page=0;draw();}
      else if(b.dataset.page){page+=Number(b.dataset.page);draw();}
      else if(b.dataset.node){if(mode==='proof' && refs.includes(b.dataset.node)){stack.push(b.dataset.node);page=0;}else if(mode==='route'){to=b.dataset.node;page=0;}draw();}
      else if(b.dataset.ref!==undefined){stack.push(refs[Number(b.dataset.ref)]);page=0;draw();}
      else if(b.hasAttribute('data-back')){stack.pop();page=0;draw();}
      else if(b.hasAttribute('data-retry'))load();
      else if(b.dataset.turn){yaw+=Number(b.dataset.turn)*.3;draw();}
      else if(b.dataset.tilt){pitch=Math.max(-1.3,Math.min(1.3,pitch+Number(b.dataset.tilt)*.2));draw();}
      else if(b.dataset.zoom){zoom=Math.max(.5,Math.min(1.8,zoom+Number(b.dataset.zoom)*.15));draw();}
    };
    const sidebar=dialog.querySelector('.ps-reading');
    if(mode==='proof' && sidebar?.querySelector) sidebar.scrollTop=sidebar.querySelector('hr').offsetTop;
    const viewport=dialog.querySelector('.ps-viewport');let drag;
    viewport.onpointerdown=e=>{if(e.target.closest('button'))return;drag={x:e.clientX,y:e.clientY};viewport.setPointerCapture?.(e.pointerId);};
    viewport.onpointermove=e=>{if(!drag)return;yaw+=(e.clientX-drag.x)*.01;pitch=Math.max(-1.3,Math.min(1.3,pitch+(e.clientY-drag.y)*.01));drag={x:e.clientX,y:e.clientY};viewport.innerHTML=projection(mode==='proof'?proofNodes:visualNodes,mode==='proof'?proofEdges:visualEdges);};
    viewport.onpointerup=viewport.onpointercancel=()=>{drag=null;};
    viewport.onwheel=e=>{e.preventDefault();zoom=Math.max(.5,Math.min(1.8,zoom+(e.deltaY<0?.1:-.1)));viewport.innerHTML=projection(mode==='proof'?proofNodes:visualNodes,mode==='proof'?proofEdges:visualEdges);};
  }
  async function load(){const token=++run;loading=true;draw();let result;try{result=await SpatialProof.load(opts.scene);}catch{result=false;}if(token!==run)return;proof=result;loading=false;if(dialog.open)draw();}
  function open(theory,options={}) {opts=options;theories=Array.isArray(opts.data)?opts.data:opts.data?.theories || [];if(!theories.some(t=>t.id===theory.id))theories=[theory,...theories];network=options.graph || graph(theories);from=to=theory.id;prop=props().find(p=>p.id===opts.propositionId)||props()[0];proof=null;stack=[];mode='route',page=0;yaw=0;pitch=.25;zoom=1;if(!dialog){dialog=document.createElement('dialog');dialog.className='proof-space';dialog.setAttribute('aria-labelledby','ps-title');document.body.append(dialog);}draw();if(!dialog.open)dialog.showModal();load();}
  return {open,graph,route};
})();
