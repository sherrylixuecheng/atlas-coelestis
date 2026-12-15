const assert = require('node:assert/strict');
require('../../site/js/personal-archive.js');
const { build, markdown } = globalThis.PersonalArchive;
const sky = require('../../site/sky.json');
const p = sky.theories.find(t => t.id === 'QM-01').propositions[0];
const data = build({ records: [{ id: 'r', kind: 'annotation', title: '<script>x</script>', text: '[x](javascript:alert(1))\n# injected', refs: ['QM-01', p.id, 'missing'], updatedAt: 'now', secret: 'no' }], theories: sky, harness: ['brief'], exportedAt: '2026-01-01T00:00:00.000Z' });
assert.deepEqual(Object.keys(data), ['format', 'version', 'source', 'exportedAt', 'records', 'references', 'relations', 'harness']);
assert.equal(data.records[0].secret, undefined);
assert.deepEqual(data.references[1].lean, [p.lean]);
assert.deepEqual(data.references[1].sources, [p.url]);
assert.deepEqual(data.references[2], { id: 'missing', name: '', lean: [], sources: [] });
assert(!data.relations.some(r => r.from === 'QM-01' && r.to === p.id));
const graph = build({records:[{refs:['A','B','A.1','B.1']}], theories:[{id:'A',depends:['B'],propositions:[{id:'A.1',depends:['B.1']}]},{id:'B',propositions:[{id:'B.1'}]}]});
assert.deepEqual(graph.relations,[{from:'A',to:'B',type:'depends'},{from:'A.1',to:'B.1',type:'depends'}]);
for (const lang of ['zh','en']) {
  const md = markdown(data,lang);
  assert(!md.includes('<script>'));
  assert(!md.includes('\n# injected'));
  assert(md.includes('\\[x\\]\\(javascript:alert\\(1\\)\\)'));
}
console.log('personal archive tests passed');
