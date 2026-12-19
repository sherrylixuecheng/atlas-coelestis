const assert = require('node:assert/strict');
global.window = {};
require('../site/js/kg-science.js');
const sky = { theories: [
  { id: 'A', name: 'A', depends: ['B'], propositions: [{ id: 'A.1' }] },
  { id: 'B', name: 'B', generalizes: ['C'] },
  { id: 'C', name: 'C', approximates: ['A'] },
  { id: 'D', name: 'D' }
] };
const get = (id, limit = 22) => window.KG.science({ sky, id, limit, tr: (_, en) => en });
const graph = get('A.1');
assert.deepEqual(graph.nodes.map(n => n.id), ['A', 'B', 'C']);
assert.deepEqual(graph.edges, [{ from: 'A', to: 'B', kind: 'depends' }, { from: 'B', to: 'C', kind: 'generalizes' }, { from: 'C', to: 'A', kind: 'approximates' }]);
assert.equal(get('A', 2).nodes.length, 2);
assert.equal(get('A', 2).groups[0].rows.length, 2);
assert.equal(get('D').nodes.length, 1);
assert.deepEqual(get('missing').nodes, []);
assert.deepEqual(get('A'), get('A'));
console.log('science graph tests passed');
