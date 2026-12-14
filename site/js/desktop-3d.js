// Low-fidelity, dependency-free 3D view over an AtlasSpatial snapshot.
const AtlasDesktop3D = (() => {
  const TAU = Math.PI * 2;
  const {drawGlyph, glowFill, drawOpticalRays, drawSelectedStar} = StarGlyphs;

  // The eye is inside the field. Cull behind the eye before perspective division.
  function lens(camera, width, height) {
    const cy = Math.cos(camera.yaw), sy = Math.sin(camera.yaw);
    const cp = Math.cos(camera.pitch), sp = Math.sin(camera.pitch);
    const focal = Math.min(width*.91, height*.78);
    return (node, margin=24) => {
      const dx = node.x-camera.x, dy = node.y-camera.y, dz = node.z-camera.z;
      const right = dx*cy+dz*sy, forward = dx*sy-dz*cy;
      const depth = forward*cp+dy*sp;
      if (depth < .15) return null;
      const x = width/2+right*focal/depth, y = height/2-(dy*cp-forward*sp)*focal/depth;
      if (x < -margin || x > width+margin || y < -margin || y > height+margin) return null;
      return {x,y,depth,distance:Math.hypot(dx,dy,dz)};
    };
  }

  function project(node, camera, width, height) {
    return lens(camera,width,height)(node);
  }
  function hitTest(points, x, y, radius = 12) {
    let best = null, bestDistance = radius * radius;
    for (const point of points) {
      const dx = point.screen.x - x, dy = point.screen.y - y, d = dx * dx + dy * dy;
      if (d <= bestDistance) { best = point.node; bestDistance = d; }
    }
    return best;
  }

  function mount(canvas, scene, {onSelect} = {}) {
    const ctx = canvas.getContext('2d');
    if (!ctx) throw new Error('A 2D canvas context is required.');
    const initial = {yaw:0, pitch:0, x:0, y:0, z:0};
    const camera = {...initial};
    let width = 0, height = 0, drag = null, moved = false, destroyed = false;
    let points = [], focusedId = null;
    const allowLean = !globalThis.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
    let lean = 0, desiredLean = 0, animation;
    function easeLean() {
      lean += (desiredLean-lean)*.13;
      if (Math.abs(desiredLean-lean)<.001) lean = desiredLean;
      render();
      animation = lean===desiredLean ? null : requestAnimationFrame(easeLean);
    }
    function setLean(value) {
      desiredLean = value;
      if (allowLean && animation == null && desiredLean !== lean) animation = requestAnimationFrame(easeLean);
    }
    function leave() { setLean(0); }
    // Feather the atlas artwork once. Place the wisps beyond the farthest
    // catalogue star, so turning and translation affect the background too.
    let veil;
    if (scene.dust?.length) {
      const image = new Image();
      image.onload = () => {
        if (destroyed) return;
        veil = document.createElement('canvas');
        veil.width = veil.height = 768;
        const g = veil.getContext('2d');
        g.drawImage(image,0,0,768,768);
        g.globalCompositeOperation = 'destination-in';
        const mask = g.createRadialGradient(384,384,106,384,384,382);
        mask.addColorStop(0,'white'); mask.addColorStop(1,'transparent');
        g.fillStyle = mask;
        g.fillRect(0,0,768,768);
        render();
      };
      image.src = 'assets/nebula.webp';
    }
    function drawVeils(view) {
      if (!veil) return;
      const size = Math.min(width*.91,height*.78);
      ctx.save();
      ctx.globalCompositeOperation = 'screen';
      for (let i=0; i<12; i++) {
        const angle = TAU*i/12-.38, y = .48*Math.sin(angle+.15);
        const r = Math.sqrt(1-y*y);
        const p = view({x:64*r*Math.sin(angle),y:64*y,z:-64*r*Math.cos(angle)},size);
        if (!p) continue;
        const radius = Math.min(1.7,48/p.depth)*size;
        ctx.save();
        ctx.translate(p.x,p.y);
        ctx.rotate(i*2.4);
        ctx.globalAlpha = .42*Math.min(1,p.depth/28);
        ctx.drawImage(veil,-radius,-radius,radius*2,radius*2);
        ctx.restore();
      }
      ctx.restore();
    }

    function resize() {
      const rect = canvas.getBoundingClientRect();
      const ratio = Math.min(globalThis.devicePixelRatio || 1, 2);
      width = Math.max(1, rect.width); height = Math.max(1, rect.height);
      canvas.width = Math.round(width * ratio); canvas.height = Math.round(height * ratio);
      ctx.setTransform(ratio, 0, 0, ratio, 0, 0);
      render();
    }

    function render() {
      if (destroyed || !width || !height) return;
      ctx.clearRect(0, 0, width, height);
      const view = lens({...camera, x:camera.x+lean*Math.cos(camera.yaw),
        z:camera.z+lean*Math.sin(camera.yaw)},width,height);
      drawVeils(view);
      ctx.fillStyle = '#dbe6ff';
      for (const dust of scene.dust || []) {
        const p = view(dust);
        if (!p) continue;
        const size = .6 + dust.light;
        ctx.globalAlpha = .14 + dust.light*.58;
        ctx.fillRect(p.x,p.y,size,size);
      }
      const projected = new Map();
      points = [];
      for (const node of scene.nodes) {
        const screen = view(node);
        if (!screen) continue;
        projected.set(node.id,screen);
        points.push({node,screen});
      }
      for (const edge of scene.edges) {
        const a = projected.get(edge.from), b = projected.get(edge.to);
        if (!a || !b) continue;
        const lit = edge.from === focusedId || edge.to === focusedId;
        ctx.lineWidth = lit ? 1.3 : .8;
        ctx.strokeStyle = lit ? '#ffdfa7' : edge.type === 'depends' ? '#b5dcff' : '#ffd48a';
        ctx.globalAlpha = lit ? .94 : focusedId ? .08 : .28 / (1 + Math.hypot(a.x-b.x,a.y-b.y)/320);
        ctx.beginPath(); ctx.moveTo(a.x,a.y); ctx.lineTo(b.x,b.y); ctx.stroke();
      }
      points.sort((a,b) => b.screen.distance-a.screen.distance);
      for (const {node,screen} of points) {
        const {x,y,distance} = screen;
        const selected = node.id === focusedId;
        const scale = Math.min(2.2, .35 + 6/distance) * (selected ? 1.23 : 1);
        if (selected) {
          const halo = 28*scale;
          ctx.globalAlpha = 1;
          ctx.fillStyle = glowFill(ctx,x,y,halo,"#f6c68073");
          ctx.fillRect(x-halo,y-halo,halo*2,halo*2);
          drawOpticalRays(ctx,x,y,halo*1.25,scale*1.65,"#ffecc7d6");
        }
        drawGlyph(ctx,x,y,node.mag ?? Atlas.statuses[node.status]?.[2] ?? 3,scale,
          selected ? 1 : Math.min(1,.42+3.5/distance));
      }
      ctx.globalAlpha = 1;
      if (projected.has(focusedId)) {
        const {x,y} = projected.get(focusedId);
        drawSelectedStar(ctx,focusedId,x,y);
      }
    }

    function move(forward, right=0) {
      const sy=Math.sin(camera.yaw), cy=Math.cos(camera.yaw);
      const horizontal=forward*Math.cos(camera.pitch);
      camera.x+=horizontal*sy+right*cy;
      camera.y+=forward*Math.sin(camera.pitch);
      camera.z+=right*sy-horizontal*cy;
      // Stay within the explorable volume; Home always returns to the centre.
      const divisor=Math.max(1, Math.hypot(camera.x,camera.y,camera.z)/9);
      camera.x/=divisor; camera.y/=divisor; camera.z/=divisor;
      render();
    }

    function reset() {
      Object.assign(camera, initial);
      lean = desiredLean = 0;
      render();
    }

    function position(event) {
      const rect = canvas.getBoundingClientRect();
      return {x: event.clientX - rect.left, y: event.clientY - rect.top};
    }
    function pointerDown(event) {
      if (event.button !== undefined && event.button !== 0) return;
      drag = {id: event.pointerId, x: event.clientX, y: event.clientY}; moved = false;
      canvas.setPointerCapture?.(event.pointerId);
    }
    function pointerMove(event) {
      if (!drag && event.pointerType === 'mouse') {
        setLean((position(event).x/width-.5)*.32);
        return;
      }
      if (!drag || drag.id !== event.pointerId) return;
      const dx = event.clientX - drag.x, dy = event.clientY - drag.y;
      if (Math.abs(dx) + Math.abs(dy) > 2) moved = true;
      camera.yaw -= dx * .006;
      camera.pitch = Math.max(-Math.PI/2, Math.min(Math.PI/2, camera.pitch + dy * .006));
      drag.x = event.clientX; drag.y = event.clientY;
      render();
    }
    function pointerUp(event) {
      if (!drag || drag.id !== event.pointerId) return;
      if (event.type !== "pointercancel" && !moved && typeof onSelect === 'function') {
        const p = position(event), node = hitTest(points, p.x, p.y);
        if (node) { focusedId = node.id; render(); onSelect({...node, theoryId: node.id}); }
      }
      drag = null;
    }
    function wheel(event) {
      event.preventDefault();
      move(Math.max(-.65,Math.min(.65,-event.deltaY*.004)));
    }
    function keyDown(event) {
      const step = event.shiftKey ? .22 : .1;
      const key = event.key.toLowerCase();
      if (key === 'home') { event.preventDefault(); reset(); return; }
      if (['w','a','s','d'].includes(key)) {
        event.preventDefault();
        move(key==='w' ? .25 : key==='s' ? -.25 : 0, key==='d' ? .25 : key==='a' ? -.25 : 0);
        return;
      }
      if (event.key === 'ArrowLeft') camera.yaw -= step;
      else if (event.key === 'ArrowRight') camera.yaw += step;
      else if (event.key === 'ArrowUp') camera.pitch = Math.min(Math.PI/2, camera.pitch + step);
      else if (event.key === 'ArrowDown') camera.pitch = Math.max(-Math.PI/2, camera.pitch - step);
      else if (event.key === 'Enter' || event.key === ' ') {
        const node = points.find(item => item.node.id === focusedId)?.node || hitTest(points,width/2,height/2,Infinity);
        if (node && typeof onSelect === 'function') { focusedId = node.id; render(); onSelect({...node, theoryId: node.id}); }
        event.preventDefault(); return;
      } else return;
      event.preventDefault(); render();
    }
    canvas.addEventListener('pointerleave', leave);
    canvas.addEventListener('pointerdown', pointerDown);
    canvas.addEventListener('pointermove', pointerMove);
    canvas.addEventListener('pointerup', pointerUp);
    canvas.addEventListener('pointercancel', pointerUp);
    canvas.addEventListener('wheel', wheel, {passive: false});
    canvas.addEventListener('keydown', keyDown);
    const observer = typeof ResizeObserver === 'function' ? new ResizeObserver(resize) : null;
    observer?.observe(canvas);
    resize();
    return {render, camera, move, reset, clear() { focusedId = null; render(); }, destroy() {
      if (destroyed) return;
      destroyed = true; observer?.disconnect();
      if (animation != null) cancelAnimationFrame(animation);
      canvas.removeEventListener('pointerleave', leave);
      canvas.removeEventListener('pointerdown', pointerDown);
      canvas.removeEventListener('pointermove', pointerMove);
      canvas.removeEventListener('pointerup', pointerUp);
      canvas.removeEventListener('pointercancel', pointerUp);
      canvas.removeEventListener('wheel', wheel);
      canvas.removeEventListener('keydown', keyDown);
    }};
  }

  return {mount, project, hitTest};
})();
