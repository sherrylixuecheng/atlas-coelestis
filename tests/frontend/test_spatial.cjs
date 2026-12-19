// Focused regression tests for the browser's classic-script layout and spatial APIs.
// Run with: node tests/frontend/test_spatial.cjs
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const root = path.resolve(__dirname, '../..');
const context = vm.createContext({});
for (const file of ['atlas.js', 'layout.js', 'kg-layout.js', 'spatial.js', 'webxr.js']) {
  const source = fs.readFileSync(path.join(root, 'site', 'js', file), 'utf8');
  vm.runInContext(source, context, {filename: file});
}
const api = vm.runInContext('({Atlas, AtlasLayout, AtlasSpatial, AtlasWebXR})', context);
assert.ok(api.Atlas, 'atlas.js should load as a classic script');
assert.ok(api.AtlasLayout && typeof api.AtlasLayout.compute === 'function');
assert.ok(api.AtlasSpatial && typeof api.AtlasSpatial.create === 'function');
assert.ok(api.AtlasWebXR && typeof api.AtlasWebXR.enter === 'function');

const fixture = {
  directions: [
    {n: 1, en: 'One', zh: '一', fields: ['Chemistry']},
    {n: 2, en: 'Two', zh: '二', fields: ['Physics']}
  ],
  theories: [
    {id: 'T-1', name: 'First', dir: 1, status: 'proved', depends: [], propositions: [
      {id: 'T-1.1', name: 'Child', lean: 'Example.first'}
    ]},
    {id: 'T-2', name: 'Second', dir: 2, status: 'todo', depends: ['T-1'], propositions: [
      {id: 'T-2.1', name: 'Other child', lean: 'Example.second'}
    ]}
  ]
};
const first = api.AtlasLayout.compute(structuredClone(fixture));
const second = api.AtlasLayout.compute(structuredClone(fixture));
assert.deepEqual(JSON.parse(JSON.stringify(first)), JSON.parse(JSON.stringify(second)),
  'layout output should be deterministic');
assert.equal(first.stars.length, fixture.theories.length);
assert.ok(first.stars.every(star => Number.isFinite(star.x) && Number.isFinite(star.y)));
assert.ok(first.dirs && first.byId);
assert.ok(first.graph);

const selectCalls = [];
const focusCalls = [];
const openCalls = [];
const spatial = api.AtlasSpatial.create({
  stars: first.stars,
  graph: first.graph,
  select: value => selectCalls.push(value),
  focus: value => focusCalls.push(value),
  open: value => openCalls.push(value)
});
assert.ok(spatial.nodes.some(node => node.id === 'T-1' && node.z === api.AtlasSpatial.depthOf(1)),
  'spatial nodes without z should receive deterministic visual depth');
assert.ok(spatial.edges.some(edge => edge.from === 'T-2' && edge.to === 'T-1' && edge.type === 'depends'));
assert.equal(spatial.resolve('T-1').theoryId, 'T-1');
assert.deepEqual(JSON.parse(JSON.stringify(spatial.resolve('T-1.1'))), {
  theoryId: 'T-1', propositionId: 'T-1.1', lean: 'Example.first'
});
assert.deepEqual(JSON.parse(JSON.stringify(spatial.resolve('Example.second'))), {
  theoryId: 'T-2', propositionId: 'T-2.1', lean: 'Example.second'
});
assert.equal(spatial.resolve('missing'), null);
assert.equal(spatial.resolve('T-1.1 extra'), null);
for (const action of ['select', 'focus', 'open']) {
  assert.equal(spatial.dispatch(action, 'Example.first'), true);
  assert.equal(spatial.dispatch(action, 'missing'), false);
}
assert.equal(spatial.dispatch('constructor', 'T-1'), false);
assert.equal(spatial.edges.length, 1);
assert.equal(selectCalls.length, 1);
assert.equal(focusCalls.length, 1);
assert.equal(openCalls.length, 1);

const zLayout = api.AtlasLayout.compute({...fixture, theories: fixture.theories.map(theory => ({...theory, z: 7}))});
assert.ok(api.AtlasSpatial.create(zLayout).nodes.every(star => star.z === 7), 'provided z coordinates should be preserved');
const zeroLayout = api.AtlasLayout.compute({...fixture, theories: fixture.theories.map(theory => ({...theory, z: 0}))});
assert.ok(api.AtlasSpatial.create(zeroLayout).nodes.every(star => star.z === 0), 'explicit zero depth should be preserved');
const duplicate = {...fixture, theories: [...fixture.theories, {
  id: 'T-3', name: 'Third', dir: 1, status: 'todo', propositions: [
    {id: 'T-3.1', name: 'Duplicate child', lean: 'Example.first'}
  ]
}]};
const ambiguousLayout = api.AtlasLayout.compute(duplicate);
const ambiguous = api.AtlasSpatial.create({stars: ambiguousLayout.stars, graph: ambiguousLayout.graph});
assert.equal(ambiguous.resolve('Example.first'), null, 'ambiguous qualified Lean names should not resolve');

const real = JSON.parse(fs.readFileSync(path.join(root, 'site', 'sky.json'), 'utf8'));
const realLayout = api.AtlasLayout.compute(real);
const realApi = api.AtlasSpatial.create({stars: realLayout.stars, graph: realLayout.graph});
assert.equal(realApi.nodes.length, real.theories.length);
assert.ok(new Set(realApi.nodes.map(node => node.z)).size > 1, 'the real spatial chart has depth');
assert.ok(realApi.nodes.every(n => [n.x,n.y,n.z].every(Number.isFinite)));
const field = api.AtlasSpatial.create({...realLayout,immersive:true});
assert.deepEqual(field.edges,realApi.edges);
assert.deepEqual(field.nodes.map(n=>n.id), realApi.nodes.map(n=>n.id));
assert.deepEqual(field.nodes,api.AtlasSpatial.create({...realLayout,immersive:true}).nodes);
assert.equal(new Set(field.nodes.map(n=>[n.x>0,n.y>0,n.z>0].join())).size,8);
assert.ok(field.nodes.every(n=>Math.hypot(n.x,n.y,n.z)>2.5 && Math.hypot(n.x,n.y,n.z)<=12));
assert.ok(field.dust.length && !realApi.dust.length);
// Both spatial viewers use the same volumetric scene and the same groups as 2D.
const universe=api.AtlasSpatial.create({...realLayout,immersive:true,universe:true});
assert.deepEqual(universe.edges,field.edges);
assert.deepEqual(universe.dust,field.dust);
assert.equal(universe.nodes.length,field.nodes.length);
assert.ok(universe.nodes.every(n=>[n.x,n.y,n.z].every(Number.isFinite) &&
  Math.hypot(n.x,n.y,n.z)>=2.599 && Math.hypot(n.x,n.y,n.z)<=12.001));
assert.equal(new Set(universe.nodes.map(n=>[n.x>0,n.y>0,n.z>0].join())).size,8);
const positions=new Map(universe.nodes.map(n=>[n.id,n]));
const flat=field.nodes.map(n=>({...n}));
const ids=new Map(flat.map(n=>[n.id,n]));
const groups=context.KG.clusterLayout(flat,field.edges.map(e=>({a:ids.get(e.from),b:ids.get(e.to)})));
assert.deepEqual(universe.clusters.map(c=>[c.id,c.ids]),groups.map(g=>[g.hub.id,g.stars.map(s=>s.id)]));
const linked=new Set(field.edges.flatMap(e=>[e.from,e.to]));
for(const c of universe.clusters){
  assert.ok([c.x,c.y,c.z].every(Number.isFinite));
  for(const id of c.ids)assert.equal(positions.get(id).cluster,c.id);
}
for(const n of universe.nodes)assert.equal(n.cluster===null,!linked.has(n.id));
assert.deepEqual(api.AtlasSpatial.create({...first,universe:true}).resolve('T-1.1'),spatial.resolve('T-1.1'));
assert.ok(realLayout.stars.every(n=>n.cluster===undefined));
const names = real.theories.flatMap(t => t.propositions || []).filter(p => !p.retired).map(p => p.lean);
assert.ok(names.length);
for (const theory of real.theories) {
  for (const p of theory.propositions || []) {
    if (p.retired) continue;
    const record = realApi.resolve(p.id);
    assert.equal(record.theoryId, theory.id);
    assert.equal(record.propositionId, p.id);
    assert.equal(record.lean, p.lean);
    assert.deepEqual(realApi.resolve(p.lean), names.indexOf(p.lean) === names.lastIndexOf(p.lean) ? record : null);
  }
}

(async () => {
  const unavailable = {};
  assert.equal(api.AtlasWebXR.supported(unavailable), false);
  assert.equal(await api.AtlasWebXR.canEnter(unavailable), false);
  assert.throws(() => api.AtlasWebXR.enter({nav: unavailable}), /unavailable/);
  const calls = [];
  const nav = {xr: {
    isSessionSupported: async mode => mode === 'immersive-vr',
    requestSession: async (mode, options) => { calls.push([mode, options]); return {end: async () => {}}; }
  }};
  assert.equal(await api.AtlasWebXR.canEnter(nav), true);
  const session = await api.AtlasWebXR.enter({nav, options: {optionalFeatures: ['local-floor']}});
  assert.equal(typeof session.end, 'function');
  assert.deepEqual(JSON.parse(JSON.stringify(calls)), [['immersive-vr', {optionalFeatures: ['local-floor']}]]);
  console.log('spatial and WebXR interface checks passed');
})().catch(error => { console.error(error); process.exitCode = 1; });
