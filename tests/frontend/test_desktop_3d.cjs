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
let curves = 0;
const ctx = {save(){}, restore(){}, translate(){}, rotate(){}, quadraticCurveTo(){curves++;},
  fillText(){}, strokeText(){}, setTransform() {}, clearRect() {}, beginPath() {}, moveTo() {}, lineTo() {}, stroke() {}, fillRect() {},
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
renderer.destroy();
assert.equal(listeners.size, 0);
console.log('desktop 3D renderer checks passed');
