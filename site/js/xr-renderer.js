// Minimal WebGL renderer for the isolated WebXR preview. No scientific distance is implied.
const AtlasXRRenderer = (() => {
  // A modest angular window prevents the controller from snapping across blank
  // sky. The world-space cap limits how far a distant star can attract the ray.
  const PICK_SLOPE = Math.tan(1.25 * Math.PI / 180);
  const PICK_RADIUS = 0.16;

  const vertexSource = `
    attribute vec3 aPosition;
    attribute vec4 aColor;
    attribute float aSize;
    uniform mat4 uProjection;
    uniform mat4 uView;
    uniform float uSizeMultiplier;
    uniform float uPhase;
    uniform mediump float uCatalogue;
    varying vec4 vColor;
    void main() {
      vec4 viewPosition = uView * vec4(aPosition, 1.0);
      gl_Position = uProjection * viewPosition;
      float distanceToEye = max(0.1, length(viewPosition.xyz));
      gl_PointSize = uCatalogue > 0.5
        ? 34.0 * clamp(0.35 + 6.0 / distanceToEye, 0.9, 2.2) * uSizeMultiplier * (1.0 + aColor.g * 0.28)
        : clamp(aSize * uSizeMultiplier / distanceToEye, 2.0, 36.0);
      vColor = aColor;
      if (uCatalogue > 0.5 && uPhase > 0.0)
        vColor.a *= 0.94 + 0.06 * sin(uPhase + dot(aPosition,vec3(2.1,3.4,5.6)));
    }
  `;
  const fragmentSource = `
    precision mediump float;
    uniform float uRoundPoint;
    uniform float uRing;
    uniform mediump float uCatalogue;
    uniform sampler2D uStars;
    varying vec4 vColor;
    void main() {
      if (uRoundPoint < 0.5) { gl_FragColor = vColor; return; }
      float radius = distance(gl_PointCoord, vec2(0.5));
      if (radius > 0.5) discard;
      if (uRing > 0.5) {
        float inner = 1.0 - smoothstep(0.008,0.025,abs(radius-0.28));
        float outer = 1.0 - smoothstep(0.008,0.025,abs(radius-0.45));
        float alpha = max(inner,outer*0.55);
        if (alpha < 0.02) discard;
        gl_FragColor = vec4(0.89,0.78,0.55,alpha);
      } else if (uCatalogue > 0.5) {
        vec2 uv = vec2(vColor.r + gl_PointCoord.x * 0.25, gl_PointCoord.y);
        vec4 glyph = texture2D(uStars, uv);
        if (glyph.a < 0.01) discard;
        gl_FragColor = vec4(mix(glyph.rgb,vec3(1.0,0.86,0.57),vColor.g*0.22),glyph.a*vColor.a);
      } else {
        float core = 1.0 - smoothstep(0.04, 0.31, radius);
        gl_FragColor = vec4(mix(vColor.rgb, vec3(1.0, 0.98, 0.91), core * 0.65),
                            vColor.a * (1.0 - smoothstep(0.21, 0.5, radius)));
      }
    }
  `;
  const cardVertexSource = `
    attribute vec3 aPosition;
    attribute vec2 aUv;
    uniform mat4 uProjection;
    uniform mat4 uView;
    varying vec2 vUv;
    void main() {
      gl_Position = uProjection * uView * vec4(aPosition, 1.0);
      vUv = aUv;
    }
  `;
  const cardFragmentSource = `
    precision mediump float;
    uniform sampler2D uTexture;
    varying vec2 vUv;
    void main() { gl_FragColor = texture2D(uTexture, vUv); }
  `;
  const CARD_WIDTH = 1.08, CARD_HEIGHT = 0.68;

  function compile(gl, type, source) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
      const message = gl.getShaderInfoLog(shader) || 'Unknown WebGL shader error';
      gl.deleteShader(shader);
      throw new Error(message);
    }
    return shader;
  }

  function makeProgram(gl) {
    const vertex = compile(gl, gl.VERTEX_SHADER, vertexSource);
    const fragment = compile(gl, gl.FRAGMENT_SHADER, fragmentSource);
    const program = gl.createProgram();
    gl.attachShader(program, vertex);
    gl.attachShader(program, fragment);
    gl.linkProgram(program);
    gl.deleteShader(vertex);
    gl.deleteShader(fragment);
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
      const message = gl.getProgramInfoLog(program) || 'Could not link the WebGL program';
      gl.deleteProgram(program);
      throw new Error(message);
    }
    return {
      program,
      position: gl.getAttribLocation(program, 'aPosition'),
      color: gl.getAttribLocation(program, 'aColor'),
      size: gl.getAttribLocation(program, 'aSize'),
      projection: gl.getUniformLocation(program, 'uProjection'),
      view: gl.getUniformLocation(program, 'uView'),
      roundPoint: gl.getUniformLocation(program, 'uRoundPoint'),
      ring: gl.getUniformLocation(program, 'uRing'),
      catalogue: gl.getUniformLocation(program, 'uCatalogue'),
      stars: gl.getUniformLocation(program, 'uStars'),
      phase: gl.getUniformLocation(program, 'uPhase'),
      sizeMultiplier: gl.getUniformLocation(program, 'uSizeMultiplier')
    };
  }

  function makeCardProgram(gl) {
    const vertex = compile(gl, gl.VERTEX_SHADER, cardVertexSource);
    const fragment = compile(gl, gl.FRAGMENT_SHADER, cardFragmentSource);
    const program = gl.createProgram();
    gl.attachShader(program, vertex);
    gl.attachShader(program, fragment);
    gl.linkProgram(program);
    gl.deleteShader(vertex);
    gl.deleteShader(fragment);
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
      const message = gl.getProgramInfoLog(program) || 'Could not link the WebGL card program';
      gl.deleteProgram(program);
      throw new Error(message);
    }
    return {
      program,
      position: gl.getAttribLocation(program, 'aPosition'),
      uv: gl.getAttribLocation(program, 'aUv'),
      projection: gl.getUniformLocation(program, 'uProjection'),
      view: gl.getUniformLocation(program, 'uView'),
      texture: gl.getUniformLocation(program, 'uTexture')
    };
  }

  function packVertex(target, point, color, size) {
    target.push(point[0], point[1], point[2], ...color, size);
  }

  function dot(a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
  function add(a, b, scale = 1) { return [a[0] + b[0] * scale, a[1] + b[1] * scale, a[2] + b[2] * scale]; }
  function normalize(v) {
    const length = Math.hypot(v[0], v[1], v[2]) || 1;
    return [v[0] / length, v[1] / length, v[2] / length];
  }
  function basis(target) {
    const forward = normalize(target);
    const right = Math.hypot(forward[0],forward[2]) < .0001 ? [1,0,0] : normalize([-forward[2],0,forward[0]]);
    const up = [-right[2]*forward[1],right[2]*forward[0]-right[0]*forward[2],right[0]*forward[1]];
    return [forward, right, up];
  }

  function wrapText(context, value, maxWidth, maxLines) {
    const text = String(value ?? '').trim();
    if (!text) return [];
    const tokens = /[\u3400-\u9fff]/.test(text) ? Array.from(text) : text.split(/\s+/);
    const lines = [];
    let line = '', truncated = false;
    for (const token of tokens) {
      const next = line ? `${line}${/[\u3400-\u9fff]/.test(text) ? '' : ' '}${token}` : token;
      if (line && context.measureText(next).width > maxWidth) {
        lines.push(line);
        if (lines.length === maxLines) { truncated = true; break; }
        line = token;
      } else line = next;
    }
    if (line && lines.length < maxLines) lines.push(line);
    if (truncated && lines.length) {
      let last = lines[lines.length - 1];
      while (last && context.measureText(`${last}…`).width > maxWidth) last = last.slice(0, -1);
      lines[lines.length - 1] = `${last}…`;
    }
    return lines;
  }

  function drawCard(canvas, context, card) {
    const width = canvas.width, height = canvas.height, margin = 28;
    context.clearRect(0, 0, width, height);
    context.fillStyle = '#091a2e';
    context.fillRect(0, 0, width, height);
    context.strokeStyle = '#c9ae78'; context.lineWidth = 2;
    context.strokeRect(1, 1, width - 2, height - 2);
    context.strokeStyle = '#6c6048'; context.lineWidth = 1;
    context.strokeRect(7, 7, width - 14, height - 14);
    context.fillStyle = '#99815b';
    context.fillRect(margin, 48, width - 2 * margin, 1);
    context.fillStyle = '#e2c28b';
    context.font = 'italic 17px Georgia, serif';
    context.textAlign = 'right';
    context.fillText('Atlas Coelestis', width - margin, 36);
    context.fillStyle = '#c9ae78'; context.font = '18px Georgia, serif';
    context.textAlign = 'left'; context.textBaseline = 'alphabetic';
    context.fillText(card.id, margin, 36, width - margin * 2);
    context.fillStyle = '#eee4d1'; context.font = '28px Georgia, "Songti SC", serif';
    const titleLines = wrapText(context, card.title || card.id, width - margin * 2, 2);
    titleLines.forEach((line, index) => context.fillText(line, margin, 82 + index * 34, width - margin * 2));
    const statusY = titleLines.length > 1 ? 158 : 128;
    context.fillStyle = '#a4dfff'; context.font = '17px Georgia, "Songti SC", serif';
    context.fillText(card.status || '', margin, statusY, width - margin * 2);
    context.fillStyle = '#c4cbd5'; context.font = '16px Georgia, "Songti SC", serif';
    wrapText(context, card.summary || '', width - margin * 2, 2)
      .forEach((line, index) => context.fillText(line, margin, statusY + 29 + index * 22, width - margin * 2));
    context.textAlign = 'center';
    context.fillStyle = '#f0d8a8';
    context.strokeStyle = '#99815b';
    (card.actions || []).forEach(({label},i,actions) => {
      const w = (width - 2*margin)/actions.length;
      context.strokeRect(margin+i*w+1,234,w-2,40);
      context.fillText(label,margin+(i+.5)*w,260,w-12);
    });
    context.fillStyle = 'rgba(201, 174, 120, .16)';
    context.fillRect(margin, height - 54, width - margin * 2, 34);
    context.strokeStyle = '#c9ae78'; context.lineWidth = 1;
    context.strokeRect(margin, height - 54, width - margin * 2, 34);
    context.fillStyle = '#f0d8a8'; context.font = '16px Georgia, "Songti SC", serif';
    context.textAlign = 'center';
    context.fillText(card.readLabel || 'Read in the 2D atlas ↗', width / 2, height - 31, width - margin * 2 - 12);
  }

  function mount(canvas, scene, {onSelect, onRead, onBrowse, galleryOptions} = {}) {
    const gl = canvas.getContext('webgl', {alpha: false, antialias: true, xrCompatible: true});
    if (!gl) throw new Error('WebGL is unavailable in this browser.');
    if (typeof gl.makeXRCompatible !== 'function') throw new Error('This WebGL context cannot be used with WebXR.');

    const shader = makeProgram(gl);
    // Bake the same four Canvas glyphs once, outside the per-eye render loop.
    const glyphs = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D,glyphs);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,StarGlyphs.textureSheet());
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);
    gl.generateMipmap(gl.TEXTURE_2D);
    const nodeById = new Map(scene.nodes.map(node => [node.id, node]));
    const nodeIndexById = new Map(scene.nodes.map((node, index) => [node.id, index]));
    const worldById = new Map();
    const hubs = new Set(scene.clusters?.map(cluster => cluster.id));
    const universeColors = {
      depends:[.64,.87,1,.27], generalizes:[.93,.73,.47,.25],
      approximates:[.91,.66,.58,.25], equivalent:[.8,.72,.94,.25]
    };
    const points = [];
    for (const node of scene.nodes) {
      const world = [node.x,node.y,node.z];
      worldById.set(node.id, world);
      const mag = node.mag ?? Atlas.magnitude(node);
      // Catalogue points carry the left texture coordinate in the colour slot.
      packVertex(points,world,[mag/4,hubs.has(node.id) ? 1 : 0,0,1],1);
    }
    for (const d of scene.dust || []) {
      packVertex(points,[d.x,d.y,d.z],[.74,.82,1,.18+d.light*.48],(1+d.light*2)*Math.hypot(d.x,d.y,d.z));
    }
    const lines = [];
    for (const edge of scene.edges) {
      const from = worldById.get(edge.from), to = worldById.get(edge.to);
      if (!from || !to) continue;
      const cluster = nodeById.get(edge.from).cluster;
      if (cluster && cluster === nodeById.get(edge.to).cluster) {
        const color = universeColors[edge.type] || universeColors.depends;
        packVertex(lines,from,color,1);
        packVertex(lines,to,color,1);
        continue;
      }
      const color = edge.type === 'depends' ? [0.64, 0.87, 1, 0.14] : [0.88, 0.76, 0.54, 0.12];
      // Long chords across the sphere would slice through the observer.
      // Follow the shorter arc, interpolating radius between the actual stars.
      const a = normalize(from), b = normalize(to);
      const angle = Math.acos(Math.max(-1,Math.min(1,dot(a,b))));
      const steps = Math.ceil(angle/.22) || 1;
      const tangent = normalize(add(b,a,-dot(a,b)));
      let last = from;
      for (let i=1; i<=steps; i++) {
        const t = i/steps, r = (1-t)*Math.hypot(...from)+t*Math.hypot(...to);
        const next = i===steps ? to : a.map((v,j)=>r*(v*Math.cos(angle*t)+tangent[j]*Math.sin(angle*t)));
        packVertex(lines,last,color,1);
        packVertex(lines,next,color,1);
        last = next;
      }
    }

    function buffer(data) {
      const value = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, value);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(data), gl.STATIC_DRAW);
      return value;
    }
    const pointBuffer = buffer(points);
    const lineBuffer = buffer(lines);
    const floatsPerVertex = 8;
    const stride = floatsPerVertex * Float32Array.BYTES_PER_ELEMENT;
    let gallery, bay = 1;
    const offset = () => [(bay-1)*6,0,.85];
    let active = null, referenceSpace = null, layer = null, selectedId = null;
    let hoverBySource = new WeakMap();
    const rings = new Set();
    let pointerVertices = [], pointerData = new Float32Array(0);
    let destroyed = false;

    gl.enable(gl.BLEND);
    gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
    gl.enable(gl.DEPTH_TEST);
    if (gl.SCISSOR_TEST !== undefined) gl.enable(gl.SCISSOR_TEST);
    gl.clearColor(0.015, 0.04, 0.075, 1);

    function bindGeometry(value, roundPoints) {
      gl.bindBuffer(gl.ARRAY_BUFFER, value);
      gl.enableVertexAttribArray(shader.position);
      gl.vertexAttribPointer(shader.position, 3, gl.FLOAT, false, stride, 0);
      gl.enableVertexAttribArray(shader.color);
      gl.vertexAttribPointer(shader.color, 4, gl.FLOAT, false, stride, 3 * Float32Array.BYTES_PER_ELEMENT);
      gl.enableVertexAttribArray(shader.size);
      gl.vertexAttribPointer(shader.size, 1, gl.FLOAT, false, stride, 7 * Float32Array.BYTES_PER_ELEMENT);
      gl.uniform1f(shader.roundPoint, roundPoints ? 1 : 0);
      gl.uniform1f(shader.catalogue,0);
      gl.uniform1f(shader.ring, 0);
      gl.uniform1f(shader.sizeMultiplier, 1);
    }

    const still = globalThis.matchMedia?.('(prefers-reduced-motion: reduce)');
    function renderFrame(record, _time, frame) {
      if (active !== record || !referenceSpace || !layer) return;
      record.frame = record.session.requestAnimationFrame(record.render);
      let pose = frame.getViewerPose(referenceSpace);
      // local-floor starts at the floor. Capture seated eye height once so
      // both the renderer and input rays use one stable, eye-relative space.
      if (record.floor && pose) {
        const height=pose.transform?.position?.y;
        if (!Number.isFinite(height)) return;
        referenceSpace=referenceSpace.getOffsetReferenceSpace(new XRRigidTransform({y:height}));
        record.floor=false;
        pose=frame.getViewerPose(referenceSpace);
      }
      if (!pose) return;
      // Input event frames expose controller poses, but only animation frames expose the viewer pose.
      const matrix = onBrowse && pose.transform?.matrix;
      if (matrix) record.look = [-matrix[8],-matrix[9],-matrix[10]];
      const count = updatePointers(frame);
      gl.bindFramebuffer(gl.FRAMEBUFFER, layer.framebuffer);
      gl.useProgram(shader.program);
      gl.uniform1f(shader.phase, still?.matches ? 0 : (_time || 0)*.0012);
      for (const view of pose.views) {
        const viewport = layer.getViewport(view);
        gl.viewport(viewport.x, viewport.y, viewport.width, viewport.height);
        gl.scissor?.(viewport.x, viewport.y, viewport.width, viewport.height);
        gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
        gl.uniformMatrix4fv(shader.projection, false, view.projectionMatrix);
        gl.uniformMatrix4fv(shader.view, false, view.transform.inverse.matrix);
        if (gallery) {
          gallery.draw(view.projectionMatrix,view.transform.inverse.matrix,offset());
          gl.useProgram(shader.program);
        }
        if (!gallery && lines.length) {
          // Keep translucent catalogue edges from writing depth over star centers.
          gl.depthMask(false);
          bindGeometry(lineBuffer, false);
          gl.drawArrays(gl.LINES, 0, lines.length / floatsPerVertex);
          gl.depthMask(true);
        }
        if (!gallery && points.length) {
          bindGeometry(pointBuffer, true);
          const n = scene.nodes.length;
          if (scene.dust?.length) gl.drawArrays(gl.POINTS,n,scene.dust.length);
          gl.bindTexture(gl.TEXTURE_2D,glyphs);
          gl.uniform1i(shader.stars,0);
          gl.uniform1f(shader.catalogue,1);
          // A translucent outer halo must not mask a neighbouring core or its ring.
          gl.depthMask(false);
          gl.drawArrays(gl.POINTS,0,n);
          if (selectedId) rings.add(selectedId);
          for (const ringId of rings) {
            const selectedIndex = nodeIndexById.get(ringId);
            if (selectedIndex === undefined) continue;
            gl.uniform1f(shader.ring, 1);
            gl.uniform1f(shader.sizeMultiplier, ringId === selectedId ? 1.05 : .8);
            gl.drawArrays(gl.POINTS, selectedIndex, 1);
            gl.uniform1f(shader.ring, 0);
            gl.uniform1f(shader.sizeMultiplier, 1);
          }
          gl.depthMask(true);
        }
        if (cardId) {
          if(gallery)gl.disable(gl.DEPTH_TEST);
          paintPanel(view);
          if(gallery)gl.enable(gl.DEPTH_TEST);
        }
        if (count) {
          gl.disable(gl.DEPTH_TEST);
          bindGeometry(pointer,false);
          gl.drawArrays(gl.LINES,0,count);
          gl.uniform1f(shader.roundPoint,1);
          for (let i=1;i<count;i+=2) gl.drawArrays(gl.POINTS,i,1);
          gl.enable(gl.DEPTH_TEST);
        }
      }
    }

    // The same rectangle drives the texture coordinates and controller hit test.
    const quad = gl.createBuffer();
    let forward, right, up;
    const cardDepth = 1.8, top = -.08;
    function positionCard(target) {
      [forward,right,up] = basis(target);
      const data = [];
      for (const v of [0,1]) for (const u of [0,1]) {
        const center = forward.map(x=>x*cardDepth);
        data.push(...add(add(center,right,(u-.5)*CARD_WIDTH),up,top-v*CARD_HEIGHT),u,v);
      }
      gl.bindBuffer(gl.ARRAY_BUFFER,quad);
      gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(data),gl.STATIC_DRAW);
    }
    const pointer = gl.createBuffer();
    let panel, texture, sheet, cardId, primaryAction, actions = [];

    function setCard(card,anchorId,direction) {
      if (destroyed) return;
      actions = card?.actions || [];
      cardId = card?.id;
      primaryAction = card?.primaryAction;
      if (cardId && !direction) selectedId = cardId;
      if (!cardId) return;
      positionCard(direction || (gallery ? [0,.21,-1] : worldById.get(anchorId || cardId)) || [0,0,-1]);
      if (!sheet) {
        sheet = document.createElement('canvas');
        sheet.width = 540;
        sheet.height = 340;
        panel = makeCardProgram(gl);
        texture = gl.createTexture();
        gl.bindTexture(gl.TEXTURE_2D, texture);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      }
      drawCard(sheet, sheet.getContext('2d'), card);
      gl.bindTexture(gl.TEXTURE_2D, texture);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, sheet);
    }

    function paintPanel(view) {
      gl.useProgram(panel.program);
      gl.uniformMatrix4fv(panel.projection, false, view.projectionMatrix);
      gl.uniformMatrix4fv(panel.view, false, view.transform.inverse.matrix);
      gl.bindBuffer(gl.ARRAY_BUFFER, quad);
      gl.enableVertexAttribArray(panel.position);
      gl.vertexAttribPointer(panel.position, 3, gl.FLOAT, false, 20, 0);
      gl.enableVertexAttribArray(panel.uv);
      gl.vertexAttribPointer(panel.uv, 2, gl.FLOAT, false, 20, 12);
      gl.bindTexture(gl.TEXTURE_2D, texture);
      gl.uniform1i(panel.texture, 0);
      gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
      gl.useProgram(shader.program);
    }

    function aim(frame, source) {
      if (!source?.targetRaySpace || !referenceSpace) return;
      const m = frame.getPose(source.targetRaySpace, referenceSpace)?.transform.matrix;
      if (!m) return;
      const origin = [m[12],m[13],m[14]], dir = normalize([-m[8],-m[9],-m[10]]);
      if (cardId && dot(dir,forward) > 0 && dot(origin,forward) < cardDepth) {
        const end = add(origin,dir,(cardDepth-dot(origin,forward))/dot(dir,forward));
        const x = (.5+dot(end,right)/CARD_WIDTH)*sheet.width;
        const y = (top-dot(end,up))/CARD_HEIGHT*sheet.height;
        if (x >= 0 && x <= sheet.width && y >= 0 && y <= sheet.height) {
          if (actions.length && y >= 234 && y <= 274 && x >= 28 && x < sheet.width-28) {
            const i = Math.floor((x-28)*actions.length/(sheet.width-56));
            return {origin,end,action:'turn',run:actions[i].run};
          }
          const read = x >= 28 && x <= sheet.width-28 && y >= sheet.height-54 && y <= sheet.height-20;
          return {origin,end,action:read ? 'read' : 'close'};
        }
      }
      if (gallery) {
        const result=gallery.hit(add(origin,offset(),1),dir);
        const end=add(origin,dir,result?.distance || 4);
        const action=result?.item.action;
        if (!action)return {origin,end};
        return {origin,end,action:'turn',run:()=>{
          setCard(null);
          if(action.bay!=null)bay=action.bay;
          else if(action.step)gallery.pageShelf(action.step);
          else if(action==='sky'){gallery.dispose();gallery=null;}
          else if(action==='observatory')bay=1;
          else galleryOptions.open(action.book,action.book ? null : action);
        }};
      }
      let hit, best = Infinity, reach = 4, previousError = Infinity, previousReach = 4;
      const previous = hoverBySource.get(source);
      for (const [id, center] of worldById) {
        const dx = center[0]-origin[0], dy = center[1]-origin[1], dz = center[2]-origin[2];
        const along = dx*dir[0]+dy*dir[1]+dz*dir[2];
        if (along <= 0) continue;
        const distance2 = Math.max(0, dx*dx+dy*dy+dz*dz-along*along);
        if (distance2 > PICK_RADIUS ** 2) continue;
        const error = distance2 / (along * along);
        if (error > PICK_SLOPE ** 2) continue;
        if (id === previous) {
          previousError = error; previousReach = along;
        }
        if (error < best) {
          best = error;
          reach = along;
          hit = nodeById.get(id);
        }
      }
      // Retain the prior hover when a tiny hand jitter produces an almost tied ray hit.
      if (previousError < Infinity && previousError <= best * 1.25) {
        hit = nodeById.get(previous); reach = previousReach;
      }
      return {origin,end:add(origin,dir,reach),hit};
    }

    function browse() {
      if (referenceSpace && !active?.floor) onBrowse(active.look);
    }

    function raySelect(event) {
      if (active?.floor) return;
      const target = aim(event.frame,event.inputSource);
      if (target?.action === 'turn') return target.run(active.look);
      if (target?.action === 'read') return primaryAction ? primaryAction(active.look) : onRead?.(cardId);
      if (target?.action === 'close') return setCard(null);
      if (target?.hit) {
        selectedId = target.hit.id;
        onSelect?.(target.hit);
      }
    }

    function updatePointers(frame) {
      const vertices = pointerVertices;
      vertices.length = 0;
      rings.clear();
      for (const source of active.session.inputSources || []) {
        const target = aim(frame,source);
        if (target?.hit) {
          hoverBySource.set(source, target.hit.id);
          rings.add(target.hit.id);
        } else hoverBySource.delete(source);
        if (!target) continue;
        const tint = target.hit || target.action === 'read' || target.action === 'turn' ? [1,.82,.46,1] : [.72,.88,1,.8];
        packVertex(vertices,target.origin,tint,1);
        packVertex(vertices,target.end,tint,32);
      }
      if (vertices.length) {
        if (pointerData.length < vertices.length) pointerData = new Float32Array(vertices.length);
        pointerData.set(vertices);
        gl.bindBuffer(gl.ARRAY_BUFFER,pointer);
        gl.bufferData(gl.ARRAY_BUFFER,pointerData,gl.DYNAMIC_DRAW);
      }
      return vertices.length / floatsPerVertex;
    }

    function onSessionEnd(record) {
      if (!record || active !== record) return;
      gallery?.dispose();gallery=null;
      active = null;
      const {session, endListener, frame} = record;
      if (frame !== null) session.cancelAnimationFrame?.(frame);
      session.removeEventListener?.('select', raySelect);
      if (onBrowse) session.removeEventListener?.('squeeze', browse);
      session.removeEventListener?.('end', endListener);
      referenceSpace = null;
      layer = null;
    }

    // Rotate the sky around the seated origin at session entry or on an explicit jump.
    function alignStar(id, direction = [0,0,-1]) {
      const node = nodeById.get(id);
      const [fromFront,fromRight,fromUp] = basis(node ? [node.x,node.y,node.z] : [0,0,-1]);
      const [toFront,toRight,toUp] = basis(direction);
      function rotate(values) {
        const rotated = new Float32Array(values);
        for (let i=0; i<values.length; i+=floatsPerVertex) {
          const v = values.slice(i,i+3);
          const x = dot(v,fromRight), y = dot(v,fromUp), z = dot(v,fromFront);
          for (let j=0; j<3; j++) rotated[i+j] = x*toRight[j] + y*toUp[j] + z*toFront[j];
        }
        return rotated;
      }
      const rotatedPoints = rotate(points);
      for (const [values,buf] of [[rotatedPoints,pointBuffer],[rotate(lines),lineBuffer]]) {
        gl.bindBuffer(gl.ARRAY_BUFFER,buf);
        gl.bufferData(gl.ARRAY_BUFFER,values,gl.STATIC_DRAW);
      }
      for (const [key,i] of nodeIndexById) worldById.set(key,rotatedPoints.slice(i*floatsPerVertex,i*floatsPerVertex+3));
      hoverBySource = new WeakMap();
    }

    function focusStar(id, direction) {
      if (!active || !nodeById.has(id)) return;
      gallery?.dispose();
      gallery = null;
      setCard(null);
      alignStar(id, direction);
      selectedId = id;
    }

    async function attachSession(session, initialId, inside) {
      if (destroyed) throw new Error('The WebXR renderer has been destroyed.');
      if (!session || typeof session.requestAnimationFrame !== 'function') throw new TypeError('A valid XRSession is required.');
      onSessionEnd(active);
      setCard(null);
      selectedId = null;
      alignStar(initialId);
      bay=1;
      const record = {session, frame: null, endListener: null, look:[0,0,-1]};
      record.endListener = () => onSessionEnd(record);
      record.render = renderFrame.bind(null, record);
      active = record;
      session.addEventListener?.('end', record.endListener, {once: true});
      try {
        await gl.makeXRCompatible();
        if (active !== record) return;
        const Layer = globalThis.XRWebGLLayer;
        if (typeof Layer !== 'function') throw new Error('XRWebGLLayer is unavailable in this browser.');
        layer = new Layer(session, gl);
        session.updateRenderState({baseLayer: layer});
        // The chart is centered on the seated viewer, so use an eye-relative origin first.
        let acquiredSpace;
        try { acquiredSpace = await session.requestReferenceSpace('local'); }
        catch {
          acquiredSpace = await session.requestReferenceSpace('local-floor');
          record.floor=true;
        }
        if (active !== record) return;
        referenceSpace = acquiredSpace;
        if(inside && galleryOptions) gallery=Gallery.create(gl,galleryOptions.books,galleryOptions.lang);
        session.addEventListener?.('select', raySelect);
        if (onBrowse) session.addEventListener?.('squeeze', browse);
        record.frame = session.requestAnimationFrame(record.render);
      } catch (error) {
        onSessionEnd(record);
        throw error;
      }
    }

    function destroy() {
      if (destroyed) return;
      destroyed = true;
      onSessionEnd(active);
      gl.deleteBuffer(quad);
      gl.deleteBuffer(pointer);
      gl.deleteTexture(glyphs);
      if (texture) gl.deleteTexture(texture);
      if (panel) gl.deleteProgram(panel.program);
      gl.deleteBuffer(pointBuffer);
      gl.deleteBuffer(lineBuffer);
      gl.deleteProgram(shader.program);
    }

    return {attachSession, setCard, focusStar, destroy};
  }

  return {mount};
})();
