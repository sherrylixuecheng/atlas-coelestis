// Two levels of the same simple graph. Labels and field assignments exert no force.
(() => {
  const KG=globalThis.KG ||= {};
  function communities(stars,edges){
    const ordered=stars.slice().sort((a,b)=>a.id<b.id?-1:a.id>b.id?1:0);
    const groups=ordered.map((s,i)=>({i,stars:[s],links:new Map(),degree:0}));
    const index=new Map(ordered.map((s,i)=>[s,groups[i]]));
    let m=0;
    for(const {a,b} of edges){
      const u=index.get(a),v=index.get(b);
      if(u===v||u.links.has(v))continue;
      u.links.set(v,1);v.links.set(u,1);m++;
    }
    for(const g of groups)g.degree=g.stars[0].degree=g.links.size;
    // Greedy modularity. The gain multiplied by 2m² is integral.
    const active=new Set(groups.filter(g=>g.degree));
    while(active.size){
      let a,b,best=0;
      for(const u of active)for(const [v,n] of u.links){
        if(u.i>=v.i)continue;
        const gain=2*m*n-u.degree*v.degree;
        if(gain>best||(gain===best&&best>0&&u===a&&v.i<b.i)){
          best=gain;a=u;b=v;
        }
      }
      if(!best)break;
      a.stars.push(...b.stars);a.degree+=b.degree;
      active.delete(b);a.links.delete(b);
      for(const [v,n] of b.links){
        v.links.delete(b);
        if(v===a)continue;
        const count=(a.links.get(v)||0)+n;
        v.links.set(a,count);a.links.set(v,count);
      }
    }
    return {groups:[...active],loose:ordered.filter(s=>!s.degree)};
  }

  // Solve first for cluster centres, then for stars within each cluster.
  // Edges pull their endpoints together. A final collision pass keeps stars selectable.
  function settle(nodes,links,gap,steps,volume=false,shell=false){
    const spiral=Math.PI*(3-Math.sqrt(5));
    nodes.forEach((n,i)=>{
      const r=gap*Math.sqrt(i);
      n.x=r*Math.cos(spiral*i);n.y=r*Math.sin(spiral*i);
      if(volume){
        const h=1-2*(i+.5)/nodes.length,lat=Math.sqrt(1-h*h);
        const distance=shell?n.distance:gap*Math.cbrt(i);
        n.x=distance*lat*Math.sin(spiral*i);
        n.y=distance*h;
        n.z=-distance*lat*Math.cos(spiral*i);
      }
    });
    for(let k=0;k<steps;k++){
      const cold=k>=steps-16;
      for(const n of nodes){
        const gravity=cold||shell?0:-.022;
        n.dx=n.x*gravity;n.dy=n.y*gravity;
        if(volume)n.dz=n.z*gravity;
      }
      if(!cold)for(const {a,b,weight} of links){
        const dx=b.x-a.x,dy=b.y-a.y,dz=volume?b.z-a.z:0,d=Math.sqrt(dx*dx+dy*dy+dz*dz)||1;
        const f=.09*weight*Math.max(0,1-(a.r+b.r+gap*.25)/d);
        a.dx+=dx*f;a.dy+=dy*f;b.dx-=dx*f;b.dy-=dy*f;
        if(volume){a.dz+=dz*f;b.dz-=dz*f;}
      }
      for(let i=0;i<nodes.length;i++)for(let j=0;j<i;j++){
        const a=nodes[i],b=nodes[j],dx=a.x-b.x,dy=a.y-b.y,dz=volume?a.z-b.z:0;
        const d2=dx*dx+dy*dy+dz*dz||.01,min=a.r+b.r;
        const f=d2<min*min ? .46*(min/Math.sqrt(d2)-1) : cold?0:.06*gap*gap/d2;
        a.dx+=dx*f;a.dy+=dy*f;b.dx-=dx*f;b.dy-=dy*f;
        if(volume){a.dz+=dz*f;b.dz-=dz*f;}
      }
      for(const n of nodes){
        const speed=Math.sqrt(n.dx*n.dx+n.dy*n.dy+(volume?n.dz*n.dz:0))||1;
        const step=Math.min(1,gap*(.035+.7*(1-k/steps))/speed);
        n.x+=n.dx*step;n.y+=n.dy*step;
        if(volume)n.z+=n.dz*step;
        if(shell){
          // Keep the observer outside all communities, even at a high-degree hub.
          const scale=n.distance/(Math.hypot(n.x,n.y,n.z)||1);
          n.x*=scale;n.y*=scale;n.z*=scale;
        }
      }
    }
  }

  function hierarchy(stars,edges){
    edges=edges.slice().sort((u,v)=>u.a.id<v.a.id?-1:u.a.id>v.a.id?1:u.b.id<v.b.id?-1:u.b.id>v.b.id?1:0);
    const {groups,loose}=communities(stars,edges);
    const bridges=[],owner=new Map();
    for(const g of groups){
      g.stars.sort((a,b)=>b.degree-a.degree);
      g.hub=g.stars[0];g.internal=[];g.border=[];
      for(const s of g.stars){owner.set(s,g);s.r=12+Math.min(8,Math.sqrt(s.degree)*2)+AtlasLayout.hash(s.id)%6;}
      for(const [b,count] of g.links)if(g.i<b.i)bridges.push({a:g,b,weight:Math.sqrt(count)});
    }
    const seen=new Set();
    for(const {a,b} of edges){
      const key=a.id<b.id?a.id+'>'+b.id:b.id+'>'+a.id;
      if(seen.has(key))continue;
      seen.add(key);
      const u=owner.get(a),v=owner.get(b);
      if(u===v)u.internal.push({a,b,weight:1});
      else{u.border.push([a,v]);v.border.push([b,u]);}
    }
    groups.sort((a,b)=>b.stars.length-a.stars.length);
    return {groups,bridges,loose};
  }

  KG.clusterLayout=function(stars,edges){
    const {groups,bridges,loose}=hierarchy(stars,edges);
    for(const g of groups){
      settle(g.stars,g.internal,38,125);
      g.r=Math.max(...g.stars.map(s=>Math.hypot(s.x,s.y)))+36;
    }
    settle(groups,bridges,150,280);
    // Rotate each cluster to face the communities its boundary nodes connect to.
    for(const g of groups){
      let dot=0,cross=0;
      for(const [s,v] of g.border){
        const dx=v.x-g.x,dy=v.y-g.y;
        dot+=s.x*dx+s.y*dy;cross+=s.x*dy-s.y*dx;
      }
      const angle=Math.atan2(cross,dot),c=Math.cos(angle),t=Math.sin(angle);
      for(const s of g.stars){
        const {x,y}=s;
        s.x=g.x+x*c-y*t;s.y=g.y+x*t+y*c;
      }
    }
    const radius=Math.max(1,...groups.map(g=>Math.hypot(g.x,g.y)+g.r));
    const scale=Atlas.plateRadius*.83/radius;
    for(const g of groups){
      g.cx=g.x*scale;g.cy=g.y*scale;g.rc=g.r*scale;
      for(const s of g.stars){s.x*=scale;s.y*=scale;}
    }
    // Isolates have no inferred membership. Space them on the outskirts without a regular lattice.
    const random=AtlasLayout.rng(1949);
    loose.forEach((s,i)=>{
      let best=-1;
      for(let trial=0;trial<25;trial++){
        const angle=random()*Math.PI*2,r=Atlas.plateRadius*(.855+.122*random());
        const x=Math.cos(angle)*r,y=Math.sin(angle)*r;
        let nearest=Infinity;
        for(let j=0;j<i;j++)nearest=Math.min(nearest,(loose[j].x-x)**2+(loose[j].y-y)**2);
        if(nearest>best){best=nearest;s.x=x;s.y=y;}
        if(nearest>46*46)break;
      }
    });
    return groups;
  };

  // Force-directed centres around the eye, and a three-dimensional spring
  // system inside each cluster. The catalogue graph is unchanged by placement.
  KG.universeLayout=function(nodes,edges){
    const byId=new Map(nodes.map(n=>[n.id,n]));
    const pairs=edges.map(e=>({a:byId.get(e.from),b:byId.get(e.to)}));
    const {groups,bridges,loose}=hierarchy(nodes,pairs);
    for(const g of groups){
      settle(g.stars,g.internal,38,125,true);
      g.distance=6.3+AtlasLayout.hash(g.hub.id)%260/100;
      g.r=.72+.42*Math.cbrt(g.stars.length);
    }
    settle(groups,bridges,3.6,280,true,true);

    // Reduce conflicts for head/controller aiming without flattening the volume.
    const rays=[];
    function place(s,x,y,z){
      const distance=Math.min(12,Math.max(2.6,Math.hypot(x,y,z)));
      const random=AtlasLayout.rng(AtlasLayout.hash(s.id));
      let best=-1,ray;
      for(let i=0;i<24;i++){
        const jitter=i*.005*distance;
        const a=x+(random()-.5)*jitter,b=y+(random()-.5)*jitter,c=z+(random()-.5)*jitter;
        const length=Math.hypot(a,b,c)||1;
        const u=a/length,v=b/length,w=c/length;
        let gap=2;
        for(const r of rays)gap=Math.min(gap,1-u*r[0]-v*r[1]-w*r[2]);
        if(gap>best){best=gap;ray=[u,v,w];}
        if(best>.00072)break;
      }
      rays.push(ray);
      [s.x,s.y,s.z]=ray.map(k=>k*distance);
      delete s.dx;delete s.dy;delete s.dz;delete s.r;
    }
    for(const g of groups){
      const span=Math.max(1,...g.stars.map(s=>Math.hypot(s.x,s.y,s.z)));
      const scale=(g.r-.14)/span;
      for(const s of g.stars){
        s.cluster=g.hub.id;
        place(s,g.x+s.x*scale,g.y+s.y*scale,g.z+s.z*scale);
      }
    }
    loose.forEach((s,i)=>{
      const h=1-2*(i+.5)/loose.length,phi=i*Math.PI*(3-Math.sqrt(5));
      const d=10.8+(AtlasLayout.hash(s.id)%120)/100,r=d*Math.sqrt(1-h*h);
      s.cluster=null;
      place(s,r*Math.sin(phi),d*h,r*Math.cos(phi));
    });
    // Aim the opening view at the largest community. A rigid rotation preserves
    // all distances, including the controller clearances established above.
    if(groups.length){
      const front=groups[0];
      const yaw=Math.atan2(front.x,-front.z);
      const pitch=Math.atan2(front.y,Math.hypot(front.x,front.z));
      const cy=Math.cos(yaw),sy=Math.sin(yaw),cp=Math.cos(pitch),sp=Math.sin(pitch);
      for(const point of [...nodes,...groups]){
        const {x,y,z}=point;
        const depth=z*cy-x*sy;
        point.x=x*cy+z*sy;
        point.y=y*cp+depth*sp;
        point.z=depth*cp-y*sp;
      }
    }
    return groups.map(g=>({id:g.hub.id,ids:g.stars.map(s=>s.id),x:g.x,y:g.y,z:g.z}));
  };
})();
