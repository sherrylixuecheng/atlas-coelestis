// Run with node tests/frontend/test_spatial_rooms.cjs
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const path = require('node:path');
const root = path.resolve(__dirname, '../..');
const storage = new Map();
let dialog;
class Dialog {
  constructor() { this.events = {}; this.open = false; this.saved = {}; }
  setAttribute(name, value) { this[name] = value; }
  addEventListener(name, fn) { this.events[name] = fn; }
  showModal() { this.open = true; }
  close() { this.open = false; this.events.close(); }
  remove() { this.removed = true; }
  contains() { return true; }
  querySelector() { return this.saved; }
  fire(type, target) { this.events[type]({target}); }
}
const context = vm.createContext({window:{}, document:{createElement(){ return dialog = new Dialog(); },body:{append(){}}},
  navigator:{locks:{request:(_k,_o,fn)=>Promise.resolve().then(fn)}}, localStorage:{getItem:k=>storage.get(k) ?? null,setItem:(k,v)=>storage.set(k,v)},
  spatialTitle:t=>t.name});
vm.runInContext(fs.readFileSync(path.join(root,'site/js/atlas.js'),'utf8'),context);
vm.runInContext(fs.readFileSync(path.join(root,'site/js/atomic-storage.js'),'utf8'),context);
vm.runInContext(fs.readFileSync(path.join(root,'site/js/spatial-rooms.js'),'utf8'),context);
(async()=>{
const api = context.window.SpatialRooms;
const data = {directions:[{n:1,en:'Physics',zh:'物理'}],theories:[
  {id:'T-1',name:'First <star>',dir:1,referenceYear:1909,propositions:[{id:'T-1.1',lean:'Example.actual'}],sources:[{text:'theorem actual : True := by trivial'}]},
  {id:'T-2',name:'Undated',dir:1,year:1950,propositions:[]}
]};
assert.equal(api.decade(data.theories[0]),1900);
assert.equal(api.decade(data.theories[1]),null,'unchecked year is not a reference year');
assert.equal(api.shelfEntries(data.theories,1).length,2);
let selected;
api.open(null,{data,lang:'en',select:id=>selected=id});
assert.match(dialog.innerHTML,/The Observatory/);
const button = attrs => ({dataset:attrs,closest(){return this},hasAttribute(k){return k==='data-close' && !!attrs.close}});
dialog.fire('click',button({room:'almanac'}));
assert.match(dialog.innerHTML,/1900–1909/);
assert.match(dialog.innerHTML,/neither a date of discovery nor admission/);
assert.doesNotMatch(dialog.innerHTML,/1950–1959/);
dialog.fire('click',button({read:'T-1'}));
assert.match(dialog.innerHTML,/Example.actual/);
assert.match(dialog.innerHTML,/theorem actual : True/);
assert.match(dialog.innerHTML,/First &lt;star&gt;/);
dialog.fire('click',button({room:'desk'}));
dialog.fire('input',{matches:s=>s==='[data-note]',value:'My observation'});
await new Promise(resolve=>setImmediate(resolve));
assert.equal(api.readNote('T-1'),'My observation');
dialog.fire('click',button({room:'observatory'}));
dialog.fire('click',button({room:'desk'}));
assert.match(dialog.innerHTML,/My observation/);
dialog.fire('click',button({star:'T-1'}));
assert.equal(selected,'T-1');
assert.ok(dialog.removed);
context.window.ReadingNotesBridge={annotation:id=>id==='T-2'?'<b>annotation</b>':''};
api.open(data.theories[1],{data,lang:'zh',select(){}});
dialog.fire('click',button({room:'desk'}));
assert.doesNotMatch(dialog.innerHTML,/My observation/,'notes are isolated by theory');
assert.match(dialog.innerHTML,/&lt;b&gt;annotation&lt;\/b&gt;/);
context.localStorage.setItem=()=>{throw Error('quota');};
context.confirm=()=>false;
dialog.fire('input',{matches:s=>s==='[data-note]',value:'unsaved <draft>'});
await new Promise(resolve=>setImmediate(resolve));
dialog.fire('click',button({room:'library'}));
dialog.fire('click',button({room:'desk'}));
assert.match(dialog.innerHTML,/unsaved &lt;draft&gt;/);
assert.match(dialog.innerHTML,/尚未保存/);
dialog.fire('click',button({close:true}));
assert.ok(dialog.open,'the user can keep a draft open after a failed write');
// Two dialogs read the same legacy note before either saves.
context.localStorage.setItem=(k,v)=>storage.set(k,v);
storage.set('atlas.spatial-room.note.T-1','old note');
storage.delete('atlas-atomic-v2:atlas.spatial-room.note.T-1');
api.open(data.theories[0],{data,lang:'en',room:'desk'}); const first=dialog;
api.open(data.theories[0],{data,lang:'en',room:'desk'}); const second=dialog;
first.fire('input',{matches:s=>s==='[data-note]',value:'first tab'});
second.fire('input',{matches:s=>s==='[data-note]',value:'second tab'});
await new Promise(resolve=>setImmediate(resolve));
assert.equal(api.readNote('T-1'),'first tab');
second.fire('click',button({room:'library'})); second.fire('click',button({room:'desk'}));
assert.match(second.innerHTML,/second tab/); assert.match(second.innerHTML,/Unsaved/);
assert.equal(storage.get('atlas.spatial-room.note.T-1'),'old note');
console.log('spatial rooms tests passed');
})().catch(error=>{console.error(error);process.exitCode=1;});
