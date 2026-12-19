// The overview must contain the full catalogue, without decorative links or inferred calls.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const context=vm.createContext({});
context.window=context;
for(const file of ['atlas','layout','kg-dual','kg-layout','kg-global']){
  vm.runInContext(fs.readFileSync(path.join(__dirname,'../site/js',file+'.js'),'utf8'),context);
}
const {network,projection}=context.KG;
const sky={directions:[{n:1,fields:['Physics']}],theories:['A','B','C','D'].map(id=>({
  id,dir:1,propositions:[{id:id+'.1',lean:id}],depends:id==='A'?['B']:[]
}))};
sky.theories[1].propositions.push({id:'B.2',lean:'shared'});
sky.theories[2].propositions.push({id:'C.2',lean:'shared'});
const data=network(sky);
assert.equal(data.stars.length,4);
assert.equal(data.edges.length,1);
assert.equal(data.isolates,2);
assert.equal(data.parents.get('C.2').id,'C');
assert.equal(data.edges[0].a.id,'A');
assert.equal(data.edges[0].b.id,'B');
assert.equal(sky.theories[0].x,undefined);
const proof={propositionRoots:{},nodes:{}};
for(const t of sky.theories)for(const p of t.propositions){
  proof.propositionRoots[p.id]=p.lean;
  proof.nodes[p.lean]={deps:[]};
}
proof.nodes.A.deps=['A','B','B','shared','D','unmapped'];
proof.nodes.D.truncated=true;
assert.equal(projection(data.byId,proof).map(e=>e.a.id+'>'+e.b.id).join(','),'A>B');
// Two cliques joined by one bridge should stay distinct even when all labels are identical.
const ids=['A','B','C','D','E','F','G'];
const fixture={directions:sky.directions,theories:ids.map((id,i)=>({
  id,dir:1,depends:[['B','C'],['C'],['D'],['E','F'],['F'],[],[]][i]
}))};
const first=network(fixture);
const second=network({...fixture,theories:[...fixture.theories].reverse()});
assert.equal(first.groups.length,2);
assert.equal(first.isolates,1);
for(const s of first.stars){
  const other=second.byId.get(s.id);
  assert.ok(Number.isFinite(s.x)&&Number.isFinite(s.y));
  assert.equal(s.x,other.x);
  assert.equal(s.y,other.y);
}
const dist=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
assert.ok(dist(first.byId.get('A'),first.byId.get('B'))<dist(first.byId.get('A'),first.byId.get('F')));
assert.equal(network({...fixture,theories:[{id:'X',dir:1,depends:[]}]}).groups.length,0);
console.log('Global graph checks passed');
