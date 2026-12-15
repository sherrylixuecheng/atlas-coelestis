const assert=require('node:assert/strict');
const fs=require('node:fs'),vm=require('node:vm'),path=require('node:path');
const elements={};
const dialog={open:false,html:'',setAttribute(){},showModal(){this.open=true;},close(){this.open=false;},
 set innerHTML(s){this.html=s;},get innerHTML(){return this.html;},
 querySelector(s){return elements[s] ||= {};}};
const context=vm.createContext({window:{},document:{createElement:()=>dialog,body:{append(){}}},console});
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/atlas.js'),'utf8'),context);
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/spatial-proof.js'),'utf8'),context);
context.SpatialProof=context.window.SpatialProof;
vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/proof-space.js'),'utf8'),context);
const api=context.window.ProofSpace;
const a={id:'A',name:'Alpha',depends:['B'],propositions:[{id:'A.1',name:'Claim',lean:'A.claim'},{id:'A.2',name:'Other',lean:'A.other'}]};
const b={id:'B',name:'Beta',generalizes:['C']},c={id:'C',name:'Gamma'},d={id:'D',name:'Alone'};
const edges=api.graph([a,b,c,d]);
assert.equal(api.route(edges,'A','C').length,2);
assert.equal(api.route(edges,'C','A')[0].forward,false);
assert.equal(api.route(edges,'A','D'),null);
let selected;
const snap={roots:{A:['A.claim']},propositionRoots:{'A.1':'A.claim','A.2':'wrong'},nodes:{'A.claim':{kind:'theorem',deps:['B.ref']},'B.ref':{kind:'lemma',deps:[]}}};
const tick=()=>new Promise(r=>setImmediate(r));
const click=dataset=>dialog.onclick({target:{closest:()=>({dataset,hasAttribute:k=>Object.hasOwn(dataset,k.slice(5))})}});
const change=(selector,value)=>dialog.onchange({target:{value,matches:s=>s===selector}});
(async()=>{
 api.open(a,{data:{theories:[a,b,c,d]},lang:'en',scene:async()=>snap,select:id=>selected=id,propositionId:'A.1'});
 await tick();assert.match(dialog.html,/B.ref/);
 change('[data-to]','C');assert.match(dialog.html,/depends/);assert.match(dialog.html,/generalizes/);
 click({mode:'proof'});click({ref:'0'});assert.match(dialog.html,/<code>B.ref<\/code>/);
 click({back:''});change('[data-prop]','A.2');assert.match(dialog.html,/No exactly matching/);
 change('[data-to]','D');assert.match(dialog.html,/No route/);
 const many=Array.from({length:40},(_,i)=>'R.'+i); snap.nodes['A.claim'].deps=many; for(const id of many)snap.nodes[id]={deps:[]};
 change('[data-prop]','A.1');click({mode:'proof'});assert.match(dialog.html,/Showing 1–35 \/ 40/);click({page:'1'});assert.match(dialog.html,/Showing 36–40 \/ 40/);assert.match(dialog.html,/data-node="R.39"/);
 click({visit:'A'});assert.equal(selected,'A');assert.equal(dialog.open,false);
 console.log('proof space checks passed');
})().catch(e=>{console.error(e);process.exitCode=1});
