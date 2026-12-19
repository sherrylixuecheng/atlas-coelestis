// A snapshot of the chart in layout units. No viewport, input device or DOM.
const AtlasSpatial = (() => {
  // Deterministic visual grouping by direction number; this is layout only, not science.
  function depthOf(direction) {
    const band = Math.max(0, Math.min(4, Math.floor(((direction || 1) - 1) / 11)));
    return (band - 2) * 150;
  }

  // Metres in a right-handed, eye-centred frame, looking along -Z.
  // Equal-area directions on the celestial sphere, then a volume around each.
  function surround(nodes) {
    const golden = Math.PI * (3 - Math.sqrt(5));
    const directions = [...new Set(nodes.map(n => n.dir))].sort((a,b) => a-b);
    const rays = [];
    let seed = 1;
    function random() {
      seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
      return seed / 4294967296;
    }
    for (const node of nodes) {
      seed = 2166136261;
      for (const c of node.id) seed = Math.imul(seed ^ c.charCodeAt(0), 16777619);
      const i = directions.indexOf(node.dir), lon = (i - Math.floor(directions.length/2)) * golden;
      const h = 1 - (2*i+1)/directions.length, r = Math.sqrt(1-h*h);
      const sin = Math.sin(lon), cos = Math.cos(lon);
      const distance = 2.6 + 9.4 * random() ** 1.5;
      let ray;
      for (let attempt=0; attempt<32; attempt++) {
        const a = random()*Math.PI*2, spread = (.29 + attempt*.006)*Math.sqrt(random());
        const u = spread*Math.cos(a), v = spread*Math.sin(a);
        const norm = Math.hypot(1,u,v);
        ray = [((r-h*v)*sin+u*cos)/norm, (h+r*v)/norm, (-(r-h*v)*cos+u*sin)/norm];
        // Keep projected targets apart even when the stars have different radii.
        if (!rays.some(b => ray[0]*b[0]+ray[1]*b[1]+ray[2]*b[2] > .99875)) break;
      }
      rays.push(ray);
      [node.x,node.y,node.z] = ray.map(value => value*distance);
    }
    return stardust();
  }

  // Faint distant dust is never indexed, connected or pickable.
  function stardust() {
    let seed=1609;
    const random=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/4294967296);
    return Array.from({length:5200}, (_,i) => {
      const t = random()*Math.PI*2;
      const y = i%2 ? random()*2-1 : .48*Math.sin(t+.15)+(random()+random()-1)*.29;
      const r = Math.sqrt(1-y*y), d = 17+random()*23;
      return {x:d*r*Math.sin(t),y:d*y,z:-d*r*Math.cos(t),light:random()**3};
    });
  }

  function create({stars, graph, select, focus, open, immersive = false, universe = false}) {
    const nodes = stars.map(({id,x,y,z,dir,status,mag}) => ({id,x,y,z:z ?? depthOf(dir),dir,status,mag}));
    const edges = [], seen = new Set();
    for (const star of stars) {
      // Atlas.graph stores each relation at both ends. Keep its catalogue direction.
      for (const {edge} of graph.neighbours.get(star.id)) {
        const {from,to,type} = edge;
        if (from !== star.id) continue;
        const key = JSON.stringify([from,to,type]);
        if (seen.has(key)) continue;
        seen.add(key);
        edges.push({from,to,type});
      }
    }

    const index = new Map();
    function add(key, record) {
      if (typeof key === 'string' && key) index.set(key,index.has(key) ? null : record);
    }
    for (const star of stars) {
      add(star.id,{theoryId:star.id,propositionId:null,lean:null});
      for (const prop of star.propositions || []) {
        if (prop.retired) continue;
        const record = {theoryId:star.id,propositionId:prop.id,lean:prop.lean ?? null};
        add(prop.id,record);
        // Preserve Unicode and root declarations. Source names identify files or modules.
        add(prop.lean,record);
      }
    }
    function resolve(key) {
      const record = index.get(key);
      return record ? {...record} : null;
    }
    const callbacks = new Map(Object.entries({select,focus,open}));
    function dispatch(action,key) {
      const callback = callbacks.get(action), record = resolve(key);
      if (!record || typeof callback !== 'function') return false;
      callback(record);
      return true;
    }
    if (universe) {
      const clusters=KG.universeLayout(nodes,edges);
      return {nodes,edges,resolve,dispatch,clusters,dust:stardust()};
    }
    return {nodes,edges,resolve,dispatch,dust:immersive ? surround(nodes) : []};
  }
  return {create,depthOf};
})();
