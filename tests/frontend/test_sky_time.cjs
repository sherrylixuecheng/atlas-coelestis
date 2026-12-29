// Run with node tests/frontend/test_sky_time.cjs
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const path = require('node:path');
class Element {
  constructor() { this.events = {}; this.attrs = {}; this.children = {}; this.checked = false; }
  setAttribute(k,v) { this.attrs[k] = v; }
  addEventListener(k,fn) { this.events[k] = fn; }
  append(item) { this.child = item; }
  querySelector(s) { return this.children[s] ||= new Element(); }
  focus() { this.focused = true; }
  fire(k) { this.events[k]({target:this}); }
}
const body = new Element(), host = new Element();
let tick, cleared = 0, renders = 0;
const context = vm.createContext({window:{},document:{body,createElement:()=>new Element()},
  setInterval:fn=>(tick=fn,1),clearInterval:()=>{tick=null;}});
vm.runInContext(fs.readFileSync(path.join(__dirname,'../../site/js/atlas.js'),'utf8'),context);
vm.runInContext(fs.readFileSync(path.join(__dirname,'../../site/js/sky-time.js'),'utf8'),context);
const nodes = [{id:'a'},{id:'b'},{id:'c'}];
let selection='a';
const motion={matches:false,addEventListener(k,fn){this.change=fn;}};
context.window.matchMedia=()=>motion;
const api = context.window.SkyTime.mount({data:{theories:[{id:'a',referenceYear:1900},{id:'b',referenceYear:1902},{id:'c',year:1899}]},scene:{nodes},lang:'en',host,render:()=>renders++,selected:()=>selection,clear:()=>{selection=null; cleared++;}});
const panel = body.child, range = panel.querySelector('[data-range]'), play = panel.querySelector('[data-play]'), undated = panel.querySelector('[data-undated]');
assert.match(panel.innerHTML,/earliest cited publication year/);
assert.equal(api.visible(nodes[2]),true);
api.open();
assert.equal(api.visible(nodes[0]),true);
assert.equal(api.visible(nodes[1]),false);
assert.equal(api.visible(nodes[2]),false,'draft year is not used');
undated.checked = true; undated.fire('change');
assert.equal(api.visible(nodes[2]),true);
play.fire('click'); tick();
assert.equal(api.visible(nodes[1]),false);
tick(); assert.equal(api.visible(nodes[1]),true); assert.equal(tick,null);
assert.equal(cleared,0,'visible selections survive playback');
selection='b';
range.value='1900'; range.fire('input'); assert.equal(api.visible(nodes[1]),false);
assert.equal(cleared,1,'only the selection excluded by the filter is cleared');
play.fire('click'); api.pause(); assert.equal(tick,null);
play.fire('click'); motion.matches=true; motion.change();
assert.equal(tick,null); assert.equal(play.disabled,true);
play.fire('click'); assert.equal(tick,null);
api.close(); assert.ok(nodes.every(api.visible));
assert.equal(panel.hidden,true); assert.ok(cleared && renders);
console.log('sky time tests passed');
