const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const context = {};
vm.runInNewContext(fs.readFileSync(__dirname + '/../../site/js/atlas.js', 'utf8'), context);
vm.runInNewContext(fs.readFileSync(__dirname + '/../../site/js/provenance.js', 'utf8'), context);
const en = (_, english) => english, zh = chinese => chinese;
const theory = {status:'proved', contribution:'derived', by:'GPT-6.2 Sol medium'};
const source = {url:'https://example.org', name:'PhotoLean:PhotoLean.Forster.Criterion', state:'external'};
assert.match(context.originLabel(theory, {}, en), /Proved by GPT-6.2 Sol medium/);
assert.equal(context.originLabel(theory, source, en), 'Imported from PhotoLean');
assert.equal(context.originLabel(theory, {...source, fixed_by:'Claude Opus 5.5 medium'}, en),
  'Imported from PhotoLean and fixed by Claude Opus 5.5 medium');
assert.match(context.originLabel(theory, {...source, fixed_by:'unknown'}, zh), /修正者待核/);
assert.match(context.originLabel(theory, {...source, state:'unchanged'}, zh), /原样收录/);

const atlas = vm.runInNewContext('Atlas',context);
const extended = {status:'imported-improved',coverage:'partial',propositions:[{id:'P.1'}]};
assert.equal(atlas.statusLabel(extended.status,zh),'✦ 引入并拓展');
assert.equal(atlas.hasProof(extended),true);
assert.equal(atlas.covered(extended),false);
assert.equal(atlas.magnitude(extended),2);
assert.equal(atlas.covered({...extended,coverage:'full'}),true);
assert.equal(atlas.magnitude({...extended,coverage:'full'}),1);
assert.equal(atlas.covered('imported'),true);
assert.equal(context.originLabel(extended,source,en),'Imported from PhotoLean');

for (const key of ['proof-written','proved-partial','port-pending']) {
  assert.equal(atlas.covered(key),false);
  assert.equal(atlas.magnitude({status:key}),2);
  assert.notEqual(atlas.statusLabel(key,zh),key);
  assert.notEqual(atlas.statusLabel(key,en),key);
}
assert.match(context.originLabel({status:'port-pending'},source,zh),/移植.*待核验/);
assert.equal(atlas.hasProof({status:'port-pending',sources:[source]}),false);
assert.match(context.originLabel({status:'proof-written'}, {}, en),/verification pending/);
assert.equal(atlas.hasProof({status:'proof-written',sources:[{text:'draft'}]}),false);
assert.match(context.originLabel({status:'imported-partial'}, {draft:true}, zh),/待核验/);

const verified={...theory,sandbox:{bundle:'a'.repeat(64),toolchain:'lean4:v4.37.0-rc2',
  checkedAt:'2026-12-18T12:00:00Z',declarations:['Test.a','Test.b']}};
for(const tr of [en,zh]){
  const evidence=context.proofEvidence(verified,{},tr);
  assert.match(evidence,/Linux Sandbox Verified/);
  assert.match(evidence,/Test.b/);
  assert.match(evidence,/Pending|待审核/);
  assert.doesNotMatch(evidence,/GPT/);
  assert.equal(context.proofEvidence(verified,source,tr),'');
  assert.equal(context.proofEvidence(verified,{draft:true},tr),'');
  assert.doesNotMatch(context.proofEvidence({...theory,reviewed:'Reviewer'}, {},tr),/Linux Sandbox Verified/);
}

// Use the same browser decompressor against a real generated source archive.
(async () => {
  const sky = require('../../site/sky.json');
  const source = sky.theories.find(t=>t.id==='QM-02').sources.find(s=>s.sha256);
  assert.ok(source && !source.text);
  let requests=0;
  Object.assign(context, {Response, Blob, TextDecoder, DecompressionStream, fetch:async path=>{
    assert.equal(path,'sources.gz');
    if (++requests===1) return new Response('',{status:503});
    return new Response(fs.readFileSync(__dirname+'/../../site/sources.gz'));
  }});
  assert.equal(await context.leanSourceText({text:'legacy'},en),'legacy');
  assert.equal(requests,0);
  await assert.rejects(context.leanSourceText(source,en), /HTTP 503/);
  const [first,second]=await Promise.all([context.leanSourceText(source,en),context.leanSourceText(source,en)]);
  assert.equal(first,second);
  assert.equal(first,fs.readFileSync(__dirname+'/../../'+source.name,'utf8'));
  await assert.rejects(context.leanSourceText({sha256:'missing'},en),/revisions differ/);
  assert.equal(requests,2);
})().catch(error=>{console.error(error);process.exitCode=1;});
