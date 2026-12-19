const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {resolve} = require('node:path');
const {runInNewContext} = require('node:vm');

const window = {};
runInNewContext(readFileSync(resolve(__dirname, '../site/js/kg-lean.js'), 'utf8'), {window});
const entries = [
  {id: 'AA-01.1', lean: 'Lib.bad'},
  {id: 'AA-01.2', lean: 'Lib.focus'},
  {id: 'AA-01.3', lean: 'Lib.focus'},
  {id: 'BB-01.1', lean: 'Lib.theorem'},
  {id: 'BB-01.2', lean: 'Lib.hidden', retired: true}
];
const sky = {theories: [
  {id: 'AA-01', propositions: entries.slice(0, 3)},
  {id: 'BB-01', propositions: entries.slice(3)}
]};
const proof = {
  nodes: {
    'Lib.focus': {deps: ['Lib.helper', 'Lib.theorem', 'Lib.theorem', 'Lib.missing'], truncated: true},
    'Lib.helper': {deps: ['Lib.hidden']},
    'Lib.theorem': {deps: []},
    'Lib.hidden': {deps: []},
    'Lib.caller': {deps: ['Lib.focus', 'Lib.focus']}
  },
  propositionRoots: {
    'AA-01.1': 'Lib.focus',
    'AA-01.2': 'Lib.focus',
    'AA-01.3': 'Lib.focus',
    'BB-01.1': 'Lib.theorem',
    'BB-01.2': 'Lib.hidden'
  },
  roots: {'AA-01': ['Lib.focus'], 'BB-01': ['Lib.theorem', 'Lib.hidden']}
};
const build = (id, limit = 22, tr = (_, en) => en) => window.KG.lean({sky, proof, id, tr, limit});
const graph = build('AA-01');
assert.equal(graph.nodes.find(node => node.focus).id, 'AA-01.2');
assert.equal(build('AA-01.3').nodes.find(node => node.focus).id, 'AA-01.3');
assert.equal(build('AA-01.1').nodes.length, 0);
assert.equal(build('BB-01.2').nodes.length, 0);
assert.equal(graph.nodes.length, 4);
assert.deepEqual(Array.from(build('AA-01', 3).groups[1].rows,r=>r.id), ['BB-01.1','lean:Lib.helper']);
assert.equal(graph.edges.map(({from, to}) => from + '>' + to).join(','),
  'lean:Lib.caller>AA-01.2,AA-01.2>BB-01.1,AA-01.2>lean:Lib.helper');
assert.match(graph.summary, /1 direct caller and 2 directly referenced declarations/);
assert.ok(graph.details.some(detail => detail.includes('omits')));
assert.ok(graph.details.some(detail => detail.includes('AA-01.3')));
assert.equal(build('AA-01', 3).nodes.map(node => node.id).join(','), 'AA-01.2,lean:Lib.caller,BB-01.1');
assert.ok(build('AA-01', 3).details.some(detail => detail.includes('Showing')));
assert.equal(build('lean:Lib.helper').edges.map(({from, to}) => from + '>' + to).join(','),
  'AA-01.2>lean:Lib.helper,lean:Lib.helper>lean:Lib.hidden');
assert.match(build('AA-01', 22, zh => zh).title, /编译引用/);

console.log('Lean graph checks passed');
