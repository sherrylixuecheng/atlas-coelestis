const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const context = vm.createContext({
  document:{documentElement:{}}, getComputedStyle:()=>({getPropertyValue:()=> '#eee4d1'})
});
vm.runInContext(fs.readFileSync(path.resolve(__dirname, "../../site/js/atlas.js"), "utf8"), context);
vm.runInContext(fs.readFileSync(path.resolve(__dirname, '../../site/js/star-glyphs.js'), 'utf8'), context);
vm.runInContext(fs.readFileSync(path.resolve(__dirname, '../../site/js/desktop-3d.js'), 'utf8'), context);
const api = vm.runInContext('AtlasDesktop3D', context);
const camera = {yaw: 0, pitch: 0, x:0,y:0,z:0};
const center = api.project({x: 0, y: 0, z: -4}, camera, 800, 600);
assert.equal(center.x, 400);
assert.equal(center.y, 300);
assert.ok(api.project({x: 10, y: 0, z: 0}, {...camera, yaw: Math.PI / 2}, 800, 600).depth !== 0);

const selected = {id: 'T-1'};
assert.equal(api.hitTest([{node: selected, screen: {x: 10, y: 10}}], 11, 10), selected);
assert.equal(api.hitTest([{node: selected, screen: {x: 10, y: 10}}], 30, 30), null);

const listeners = new Map();
const arcs = [];
const labels = [];
const strokes = [];
let curves = 0;
const ctx = {save(){}, restore(){}, translate(){}, rotate(){}, quadraticCurveTo(){curves++;},
  fillText(label){labels.push(label);}, strokeText(){}, setTransform() {}, clearRect() {}, beginPath() {}, moveTo() {}, lineTo() {},
  stroke(){strokes.push({ink:this.strokeStyle, alpha:this.globalAlpha});}, fillRect() {},
  createRadialGradient() { return {addColorStop() {}}; },
  arc(x, y, radius) { arcs.push([x, y, radius]); }, fill() {}};
const canvas = {
  width: 0, height: 0, getContext: () => ctx,
  getBoundingClientRect: () => ({width: 400, height: 300, left: 0, top: 0}),
  addEventListener: (name, fn) => listeners.set(name, fn),
  removeEventListener: name => listeners.delete(name)
};
const hits = [];
const renderer = api.mount(canvas, {nodes: [{id: 'T-1', x: 0, y: 0, z: -4, dir: 1, status: 'proved'}], edges: []},
  {onSelect: node => hits.push(node.id)});
assert.equal(curves,8,'the four tapered optical rays use paired curves');
const [starX, starY] = arcs.at(-1);
listeners.get('pointerdown')({button: 0, pointerId: 1, clientX: starX, clientY: starY});
listeners.get('pointerup')({pointerId: 1, clientX: starX, clientY: starY});
assert.deepEqual(hits, ['T-1']);
assert.deepEqual(arcs.at(-1).slice(0, 3), [starX, starY, 16], 'selection ring follows the picked star');
let prevented = false;
listeners.get('keydown')({key: 'ArrowRight', preventDefault() { prevented = true; }});
assert.equal(prevented, true);
listeners.get('keydown')({key: 'Enter', preventDefault() {}});
assert.deepEqual(hits, ['T-1', 'T-1']);
assert.equal(api.project({x:0,y:0,z:4},camera,800,600),null);
assert.equal(api.project({x:0,y:0,z:4},{...camera,yaw:Math.PI},800,600).depth,4);
const shift = z => Math.abs(api.project({x:0,y:0,z},{...camera,x:.2},800,600).x-400);
assert.ok(shift(-3) > 2*shift(-8), 'nearby objects show stronger parallax');
listeners.get('wheel')({deltaY: -100, preventDefault() {}});
assert.ok(renderer.camera.z < 0);
renderer.reset();
assert.equal(renderer.camera.z,0);
assert.equal(renderer.focus('missing'), false);
assert.equal(renderer.focus('T-1'), true);
assert.deepEqual(hits, ['T-1', 'T-1', 'T-1'], 'programmatic focus selects the theory');
renderer.setMotion(false);
renderer.destroy();
assert.equal(listeners.size, 0);
console.log('desktop 3D renderer checks passed');

// Editorial bodies are positioned in world space and retain their source identity.
context.OrbitData = {companions: {'T-1.1': [[1, 'example']], 'T-1.2': [[2, 'other'] ]}};
const planets = [], selections = [];
let timelineDraws = 0, show = true;
const timeline = {visible: node => show || node.id !== 'T-1', draw() { timelineDraws++; }};
const view = api.mount(canvas, {nodes: [{id:'T-1', x:0, y:0, z:-4, status:'proved'}], edges:[]}, {
  theories:[{id:'T-1', propositions:[{id:'T-1.1'}, {id:'T-1.2'}, {id:'T-1.3', retired:true}]}],
  onSelect: node => selections.push(node), onPlanet: (...args) => planets.push(args), timeline
});
view.setMotion(false);
view.focus('T-1','T-1.2');
assert.equal(selections.at(-1).propositionId, 'T-1.2');
const planetArc = arcs.filter(a => a[2] === 4).at(-1);
listeners.get('pointerdown')({button:0, pointerId:2, clientX:planetArc[0], clientY:planetArc[1]});
listeners.get('pointerup')({pointerId:2, clientX:planetArc[0], clientY:planetArc[1]});
assert.deepEqual(planets[0], ['T-1','T-1.2',0]);
let nextFrame;
context.requestAnimationFrame = callback => { nextFrame = callback; return 1; };
context.cancelAnimationFrame = () => {};
view.setMotion(true);
nextFrame(1000);
const movingStart = arcs.filter(a => a[2] === 4).at(-1);
nextFrame(3000);
const movingEnd = arcs.filter(a => a[2] === 4).at(-1);
assert.notDeepEqual(movingStart.slice(0,2), movingEnd.slice(0,2), 'planet moves when motion is enabled');
context.cancelAnimationFrame=()=>{nextFrame=null;};
view.setPaused(true);
assert.equal(nextFrame,null);
const framesBefore=timelineDraws;
view.render(); assert.equal(timelineDraws,framesBefore);
view.setPaused(false);
assert.equal(typeof nextFrame,'function');
assert.ok(timelineDraws>framesBefore);
view.setMotion(false);
show = false; view.render();
listeners.get('pointerdown')({button:0, pointerId:3, clientX:planetArc[0], clientY:planetArc[1]});
listeners.get('pointerup')({pointerId:3, clientX:planetArc[0], clientY:planetArc[1]});
assert.equal(planets.length, 1, 'hidden theories cannot be clicked through their planets');
assert.ok(timelineDraws > 0);
view.destroy();

// A catalogue specialization returns to its own theory, never an editorial card.
const family=api.mount(canvas,{nodes:[{id:'A',x:0,y:0,z:-4,status:'proved'},{id:'B',x:2,y:0,z:-4,status:'proved'}],edges:[]},{
  theories:[{id:'A',generalizes:['B']},{id:'B'}],onSelect:n=>hits.push(n.id)
});
family.setMotion(false);arcs.length=0;family.focus('A');
const [px,py]=arcs.find(a=>a[2]===7);
for(const type of ['pointerdown','pointerup'])listeners.get(type)({button:0,pointerId:4,clientX:px,clientY:py});
assert.equal(hits.at(-1),'B');
family.destroy();

// Cluster labels and bridge emphasis share the actual scene's membership.
const universe = api.mount(canvas, {
  nodes:[
    {id:'A',x:0,y:0,z:-5,status:'proved',cluster:'A'},
    {id:'B',x:-.25,y:0,z:-5,status:'proved',cluster:'A'},
    {id:'C',x:.25,y:0,z:-5,status:'proved',cluster:'C'}
  ],
  edges:[{from:'A',to:'B',type:'depends'},{from:'A',to:'C',type:'depends'}]
}, {
  labels:[{id:'A',ids:['A','B'],x:0,y:0,z:-5,text:'A · 2'}],
  onSelect: node => selections.push(node)
});
universe.setMotion(false);
assert.ok(labels.includes('A · 2'));
const [internal, bridge] = strokes.filter(entry => entry.ink === '#b5dcff').slice(-2);
assert.ok(internal.alpha > bridge.alpha, 'unselected bridges are quieter than internal relations');
universe.focus('A');
assert.equal(selections.at(-1).cluster, 'A');
assert.equal(strokes.filter(entry => entry.ink === '#ffdfa7').at(-1).alpha, .94,
  'selected theory highlights bridges along with internal relations');
universe.destroy();
