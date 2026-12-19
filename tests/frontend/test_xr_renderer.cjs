// WebXR renderer tests run without a headset using small WebGL/XR doubles.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const calls = {draws: [], uniforms: [], depthMask: [], deletedBuffers: 0, deletedPrograms: 0};
let nextId = 1;
const gl = {
  ARRAY_BUFFER: 1, STATIC_DRAW: 2, FLOAT: 3, VERTEX_SHADER: 4, FRAGMENT_SHADER: 5,
  COMPILE_STATUS: 6, LINK_STATUS: 7, BLEND: 8, SRC_ALPHA: 9, ONE_MINUS_SRC_ALPHA: 10,
  DEPTH_TEST: 11, COLOR_BUFFER_BIT: 1, DEPTH_BUFFER_BIT: 2, FRAMEBUFFER: 12,
  LINES: 13, POINTS: 14, SCISSOR_TEST: 15,
  makeXRCompatible: async () => {},
  createTexture: () => ({}), bindTexture() {}, texImage2D() {}, texParameteri() {},
  generateMipmap() {}, uniform1i() {}, deleteTexture() {calls.textureDeleted = true;},
  createShader: () => ({id: nextId++}), shaderSource() {}, compileShader() {}, getShaderParameter: () => true,
  getShaderInfoLog: () => '', deleteShader() {}, createProgram: () => ({id: nextId++}), attachShader() {},
  linkProgram() {}, getProgramParameter: () => true, getProgramInfoLog: () => '', deleteProgram() { calls.deletedPrograms++; },
  getAttribLocation: (_program, name) => ({aPosition: 0, aColor: 1, aSize: 2}[name]),
  getUniformLocation: (_program, name) => name,
  createBuffer: () => ({id: nextId++}), bindBuffer() {}, bufferData() {}, deleteBuffer() { calls.deletedBuffers++; },
  enable() {}, blendFunc() {}, clearColor() {}, depthMask(value) { calls.depthMask.push(value); }, enableVertexAttribArray() {}, vertexAttribPointer() {},
  uniform1f(name, value) { calls.uniforms.push([name, value]); }, scissor() {},
  bindFramebuffer() {}, useProgram() {}, viewport() {}, clear() {}, uniformMatrix4fv() {},
  drawArrays(mode, _first, count) { calls.draws.push([mode, count]); }
};

class FakeLayer {
  constructor(session, context) { this.session = session; this.context = context; this.framebuffer = {}; }
  getViewport() { return {x: 0, y: 0, width: 800, height: 600}; }
}

class FakeSession {
  constructor({localUnavailable = false} = {}) {
    this.listeners = new Map(); this.frames = new Map(); this.renderState = null;
    this.nextFrame = 1; this.canceled = []; this.spaces = []; this.localUnavailable = localUnavailable;
  }
  addEventListener(type, callback) { this.listeners.set(type, callback); }
  removeEventListener(type, callback) { if (this.listeners.get(type) === callback) this.listeners.delete(type); }
  updateRenderState(state) { this.renderState = state; }
  async requestReferenceSpace(type) {
    this.spaces.push(type);
    this.onReferenceRequested?.();
    if (this.referencePromise) return this.referencePromise;
    if (type === 'local' && this.localUnavailable) throw Error('unsupported');
    return {type,getOffsetReferenceSpace:transform=>{this.offset=transform.position;return {type:'seated'};}};
  }
  requestAnimationFrame(callback) { const id = this.nextFrame++; this.frames.set(id, callback); return id; }
  cancelAnimationFrame(id) { this.canceled.push(id); this.frames.delete(id); }
  fire(type, event) { this.listeners.get(type)?.(event); }
  end() { this.fire('end', {type: 'end'}); }
}

const context = vm.createContext({XRRigidTransform:class {constructor(position){this.position=position;}},StarGlyphs:{textureSheet:()=>({width:512,height:128})},XRWebGLLayer: FakeLayer, Float32Array, Map, Error, TypeError, Infinity, Math});
vm.runInContext(fs.readFileSync(path.resolve(__dirname, '../../site/js/xr-renderer.js'), 'utf8'), context);
const api = vm.runInContext('AtlasXRRenderer', context);

(async () => {
  assert.throws(() => api.mount({getContext: () => null}, {nodes: [], edges: []}), /WebGL is unavailable/);
  assert.throws(() => api.mount({getContext: () => ({})}, {nodes: [], edges: []}), /cannot be used with WebXR/);

  const canvas = {getContext: (_name, options) => {
    assert.equal(options.xrCompatible, true);
    return gl;
  }};
  const selected = [];
  const scene = {
    nodes: [
      {id: 'QM-02', x: 0, y: 0, z: -4, status: 'proved', mag: 0},
      {id: 'QM-03', x: .15, y: 0, z: -4, status: 'imported', mag: 1}
    ],
    edges: [{from: 'QM-02', to: 'QM-03', type: 'depends'}]
  };
  const renderer = api.mount(canvas, scene, {onSelect: node => selected.push(node.id)});
  const session = new FakeSession({localUnavailable: true});
  await renderer.attachSession(session);
  assert.equal(session.renderState.baseLayer instanceof FakeLayer, true);
  assert.deepEqual(session.spaces, ['local', 'local-floor']);
  assert.equal(session.listeners.has('select'), true);
  assert.equal(session.frames.size, 1);

  const frameId = [...session.frames.keys()][0];
  const render = session.frames.get(frameId);
  session.frames.delete(frameId);
  const spaces=[];
  render(0, {getViewerPose: space => {spaces.push(space.type);return {transform:{position:{y:1.26}},views: [{
    projectionMatrix: new Float32Array(16),
    transform: {inverse: {matrix: new Float32Array(16)}}
  }]};}});
  assert.deepEqual(spaces,['local-floor','seated']);
  assert.equal(session.offset.y,1.26,'the measured sitting height shifts both eyes and rays');
  assert.ok(calls.draws.some(([mode]) => mode === gl.POINTS));
  assert.ok(calls.uniforms.some(([name,value]) => name === 'uCatalogue' && value === 1));
  assert.ok(calls.draws.some(([mode]) => mode === gl.LINES));
  assert.deepEqual(calls.depthMask.slice(0, 2), [false, true], 'translucent edges do not occlude star fragments');

  const transform = new Float32Array(16);
  transform[0] = transform[5] = transform[10] = transform[15] = 1;
  session.fire('select', {
    inputSource: {targetRaySpace: {}},
    frame: {getPose: (_,space) => {assert.equal(space.type,"seated");return {transform: {matrix: transform}};}}
  });
  assert.deepEqual(selected, ['QM-02']);
  const nextFrameId = [...session.frames.keys()][0];
  const nextFrame = session.frames.get(nextFrameId);
  session.frames.delete(nextFrameId);
  nextFrame(1, {getViewerPose: () => ({views: [{
    projectionMatrix: new Float32Array(16),
    transform: {inverse: {matrix: new Float32Array(16)}}
  }]})});
  assert.ok(calls.uniforms.some(([name, value]) => name === 'uRing' && value === 1), 'selected star gets an in-headset focus ring');

  // Both controllers approach the midpoint from opposite sides. Tiny motion
  // should retain each target, but aiming exactly at its neighbour must switch.
  const hands = [{targetRaySpace:{}}, {targetRaySpace:{}}];
  session.inputSources = hands;
  const positions = [0, .15];
  const aiming = {
    getViewerPose: () => ({views: []}),
    getPose: space => {
      const matrix = transform.slice();
      matrix[12] = positions[hands.findIndex(hand => hand.targetRaySpace === space)];
      return {transform:{matrix}};
    }
  };
  const tick = () => {
    const [id, cb] = session.frames.entries().next().value;
    session.frames.delete(id);
    cb(2, aiming);
  };
  tick();
  positions.splice(0, 2, .076, .074);
  tick();
  for (const inputSource of hands) session.fire('select', {frame:aiming,inputSource});
  assert.deepEqual(selected.slice(-2), ['QM-02','QM-03']);
  positions[0] = .15;
  session.fire('select', {frame:aiming,inputSource:hands[0]});
  assert.equal(selected.at(-1), 'QM-03');

  const beforeMiss = selected.length;
  positions[0] = -.12; // 12 cm at 4 m is outside the angular window.
  session.fire('select', {frame:aiming,inputSource:hands[0]});
  assert.equal(selected.length, beforeMiss, 'an off-axis ray must not snap to a nearby star');

  const labels = [], reads = [];
  context.document = {createElement: () => ({getContext: () => ({
    clearRect() {}, fillRect() {}, strokeRect() {}, measureText: t => ({width:t.length*10}),
    fillText: text => labels.push(text)
  })})};
  Object.assign(gl, {TRIANGLE_STRIP: 16, createTexture: () => ({}), bindTexture() {},
    texParameteri() {}, texImage2D() {}, uniform1i() {}, disable() {},
    deleteTexture() { calls.textureDeleted = true; }});
  session.end();
  assert.equal(session.listeners.has('select'), false);
  assert.equal(session.listeners.has('end'), false);
  renderer.destroy();
  assert.equal(calls.deletedBuffers, 4);
  assert.equal(calls.deletedPrograms, 1);

  const display = api.mount(canvas, {...scene, nodes: [...scene.nodes,
    {id:'rear', x:0, y:0, z:5, status:'proved', mag:0}]}, {
    onSelect: node => display.setCard({id:node.id,title:'科学',readLabel:'阅读'}),
    onRead: id => reads.push(id)
  });
  const headset = new FakeSession();
  await display.attachSession(headset);
  const source = {targetRaySpace:{}};
  headset.inputSources = [source];
  const eye = {projectionMatrix:transform,transform:{inverse:{matrix:transform}}};
  const frame = {getPose: () => ({transform:{matrix:transform}}),getViewerPose: () => ({views:[eye,eye]})};
  const trigger = () => headset.fire('select',{frame,inputSource:source});
  transform[12] = .15;
  trigger();
  assert.ok(labels.includes('QM-03'), 'closest star wins even with overlapping pick radii');
  transform[13] = -.69;
  const before = calls.draws.length;
  headset.frames.values().next().value(2,frame);
  const draws = calls.draws.slice(before);
  assert.equal(draws.filter(([mode]) => mode === gl.TRIANGLE_STRIP).length,2);
  assert.equal(draws.filter(([mode,n]) => mode === gl.LINES && n === 2).length,4);
  trigger();
  assert.deepEqual(reads,['QM-03']);
  transform[13] = -.3;
  trigger();
  assert.deepEqual(reads,['QM-03']);
  // A star directly behind the initial viewpoint opens a readable panel there.
  transform[10] = transform[0] = -1;
  transform[12] = transform[13] = 0;
  trigger();
  assert.ok(labels.includes('rear'));
  transform[13] = -.69;
  trigger();
  assert.deepEqual(reads,['QM-03','rear']);
  display.destroy();
  assert.ok(calls.textureDeleted);
  assert.equal(headset.listeners.size,0);

  const destroyed = api.mount(canvas, {nodes: [], edges: []});
  destroyed.destroy();
  await assert.rejects(destroyed.attachSession(new FakeSession()), /destroyed/);

  const interruptedRenderer = api.mount(canvas, {nodes: [], edges: []});
  const interruptedSession = new FakeSession();
  const attaching = interruptedRenderer.attachSession(interruptedSession);
  interruptedSession.end();
  await attaching;
  assert.equal(interruptedSession.frames.size, 0, 'session ending during WebGL preparation does not start a render loop');
  assert.equal(interruptedSession.listeners.has('end'), false);
  interruptedRenderer.destroy();

  const raceRenderer = api.mount(canvas, {nodes: [], edges: []});
  const oldSession = new FakeSession();
  let rejectOldSpace;
  let notifyReferenceRequest;
  const oldReferenceRequested = new Promise(resolve => { notifyReferenceRequest = resolve; });
  oldSession.onReferenceRequested = notifyReferenceRequest;
  oldSession.referencePromise = new Promise((_resolve, reject) => { rejectOldSpace = reject; });
  const oldAttach = raceRenderer.attachSession(oldSession);
  await oldReferenceRequested;
  const newSession = new FakeSession();
  await raceRenderer.attachSession(newSession);
  rejectOldSpace(Error('late old reference-space failure'));
  await assert.rejects(oldAttach, /late old reference-space failure/);
  assert.equal(newSession.listeners.has('select'), true, 'late old attach rejection leaves the new session active');
  assert.equal(newSession.frames.size, 1);
  // Resolve an older reference space after a replacement has started rendering.
  const delayed = new FakeSession();
  let resolveOldSpace;
  const started = new Promise(resolve => { delayed.onReferenceRequested = resolve; });
  delayed.referencePromise = new Promise(resolve => { resolveOldSpace = resolve; });
  const delayedAttach = raceRenderer.attachSession(delayed);
  await started;
  const replacement = new FakeSession();
  await raceRenderer.attachSession(replacement);
  resolveOldSpace({type: 'stale'});
  await delayedAttach;
  const [id, cb] = replacement.frames.entries().next().value;
  replacement.frames.delete(id);
  cb(0, {getViewerPose(space) { assert.equal(space.type, 'local'); return null; }});
  assert.equal(replacement.frames.size, 1);
  raceRenderer.destroy();
  assert.equal(replacement.frames.size, 0);
  assert.equal(replacement.listeners.size, 0);
  assert.equal(newSession.listeners.size, 0);

  const hub = {id:'hub',x:5,y:0,z:0,cluster:'hub',mag:0};
  const clusterScene = {...scene, nodes:[...scene.nodes,hub], clusters:[{id:hub.id,ids:[hub.id]}]};
  const picked = [], browsed = [];
  const clusterRenderer = api.mount(canvas, clusterScene, {
    onSelect: node => picked.push(node.id),
    onBrowse: look => {
      browsed.push(Array.from(look));
      clusterRenderer.setCard({
        id:hub.id,title:'Cluster',readLabel:'Jump to hub',
        primaryAction:direction => clusterRenderer.focusStar(hub.id, direction)
      },null,look);
    }
  });
  const clusterSession = new FakeSession();
  await clusterRenderer.attachSession(clusterSession);
  const headMatrix = new Float32Array(16);
  headMatrix[8] = 1; // Headset is facing -X.
  const controllerMatrix = headMatrix.slice();
  const clusterFrame = {
    getViewerPose: () => { throw Error('viewer pose is unavailable on WebXR input event frames'); },
    getPose: () => ({transform:{matrix:controllerMatrix}})
  };
  clusterSession.frames.values().next().value(0,{
    getViewerPose: () => ({transform:{matrix:headMatrix},views:[]})
  });
  const clusterEvent = {frame:clusterFrame,inputSource:source};
  clusterSession.fire('select',clusterEvent);
  assert.deepEqual(picked,[],'the hub begins outside this sightline');
  clusterSession.fire('squeeze',clusterEvent);
  assert.deepEqual(browsed.map(v => v.map(x => x || 0)),[[-1,0,0]]);
  assert.ok(labels.includes('Jump to hub'));
  controllerMatrix[13] = -.69;
  clusterSession.fire('select',clusterEvent);
  controllerMatrix[13] = 0;
  clusterSession.fire('select',clusterEvent);
  assert.deepEqual(picked,['hub'],'explicit jump brings the hub into the current headset sightline');
  clusterRenderer.destroy();
  assert.equal(clusterSession.listeners.has('squeeze'),false);
  console.log('WebXR renderer checks passed');
})().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
