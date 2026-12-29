const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
const path=require('node:path');
const dialog={open:false,html:'',setAttribute(){},showModal(){this.open=true;},close(){this.open=false;},
  set innerHTML(s){this.html=s;},get innerHTML(){return this.html;},
  querySelector(s){return s==='select'?this.select={}:null;}};
const context=vm.createContext({window:{},document:{createElement:()=>dialog,body:{append(){}}},console,concordance:{}});
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/atlas.js'),'utf8'),context);
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/spatial-proof.js'),'utf8'),context);
context.SpatialProof=context.window.SpatialProof;
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/orbit-data.js'),'utf8'),context);
context.OrbitData=context.window.OrbitData;
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/stellar-orbits.js'),'utf8'),context);
const a={id:'T-1',name:'Theory',setting:'finite',propositions:[
  {id:'T-1.1',name:'First',lean:'A.first',depends:['T-2.1']},
  {id:'T-1.2',name:'Second',lean:'A.second'}]};
const b={id:'T-2',propositions:[{id:'T-2.1',name:'Prior',lean:'B.prior',url:'https://example.org/p#L1'}]};
const snapshot={roots:{'T-1':['A.first']},propositionRoots:{'T-1.1':'A.first'},nodes:{'A.first':{kind:'theorem',deps:['B.ref']},'B.ref':{kind:'theorem',deps:[]}}};
let navigation;
const tick=()=>new Promise(resolve=>setImmediate(resolve));
function click(attrs){dialog.onclick({target:{closest:()=>({dataset:attrs,hasAttribute:k=>Object.hasOwn(attrs,k.replace(/^data-/,''))})}});}
(async()=>{
 context.OrbitData.titles['T-1.1']='第一条命题';
 context.window.StellarOrbits.open(a,{data:{theories:[a,b]},lang:'en',scene:async()=>snapshot,select:id=>navigation=id});
 assert.match(dialog.html,/T-1\.2 · Second/,'all propositions selectable');
 await tick();
 assert.match(dialog.html,/B\.ref/,'compiled direct references shown');
 assert.match(dialog.html,/Prerequisite/);
 click({ref:'0'}); assert.match(dialog.html,/B\.ref<\/code>/,'reference drill-down');
 click({back:''}); assert.match(dialog.html,/A\.first<\/code>/);
 click({item:'0'}); assert.match(dialog.html,/Prerequisite source/);
 click({navigate:'T-2',proposition:'T-2.1'}); assert.equal(navigation,'T-2.1');assert.equal(dialog.open,false);
 context.window.StellarOrbits.open(a,{data:{theories:[a,b]},lang:'zh',scene:async()=>snapshot});
 assert.match(dialog.html,/T-1\.1 · 第一条命题<\/option>/);
 assert.match(dialog.html,/T-1\.2 · Second<\/option>/,'untranslated titles retain the catalogue name');
 await tick();dialog.select.onchange({target:{value:'T-1.2'}});
 assert.match(dialog.html,/暂无匹配的证明引用快照/);assert.match(dialog.html,/未记录此命题/);
 const c={id:'AN-02',name:'Solubility',propositions:[{id:'AN-02.1',name:'One'}, {id:'AN-02.2',name:'Two',depends:['T-2.1']}]};
 context.window.StellarOrbits.open(c,{data:{theories:[c,b]},lang:'en',scene:async()=>false,propositionId:'AN-02.2',companionIndex:1});
 assert.match(dialog.html,/AN-02\.2 · Two<\/option>/);
 assert.match(dialog.html,/residual fraction is below one/, 'requested case is selected after prerequisites');
 assert.match(dialog.html,/data-item="2" aria-pressed="true"/);
 console.log('stellar orbit checks passed');
})().catch(e=>{console.error(e);process.exitCode=1;});
