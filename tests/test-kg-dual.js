// Run with node tests/test-kg-dual.js
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const context = vm.createContext({window: {}});
vm.runInContext(fs.readFileSync(path.join(__dirname, '../site/js/atlas.js'), 'utf8'), context);
vm.runInContext(fs.readFileSync(path.join(__dirname, '../site/js/kg-dual.js'), 'utf8'), context);
const {dual} = context.window.KG;
const tr = (_zh, en) => en;
const proposition = (id, lean) => ({id, lean, name: lean});
const theory = (id, propositions, relations = {}) => ({id, name: id, propositions, ...relations});

const sky = {theories: [
  theory('A', [proposition('A.1', 'a'), proposition('A.2', 'a'), proposition('A.3', 'within'),
    proposition('A.4', 'absent'), proposition('A.5', 'changed'), proposition('A.6', 'cut'),
    proposition('A.7', 'missing'), {...proposition('A.8', 'retired'), retired: true}],
    {generalizes: ['B'], approximates: ['H'], equivalent: ['G']}),
  theory('B', [proposition('B.1', 'b')]),
  theory('C', [proposition('C.1', 'c')], {depends: ['A']}),
  theory('D', [proposition('D.1', 'd')]),
  theory('E', [proposition('E.1', 'shared')]),
  theory('F', [proposition('F.1', 'shared')]),
  theory('G', [proposition('G.1', 'g')], {equivalent: ['A']}),
  theory('H', [proposition('H.1', 'absentNeighbor')]),
  theory('I', [proposition('I.1', 'i')], {approximates: ['A']}),
  theory('J', [proposition('J.1', 'j')]),
]};
const proof = {
  propositionRoots: Object.fromEntries([
    ['A.1', 'a'], ['A.2', 'a'], ['A.3', 'within'], ['A.5', 'old'], ['A.6', 'cut'],
    ['A.7', 'missing'], ['A.8', 'retired'], ['B.1', 'b'], ['C.1', 'c'], ['D.1', 'd'],
    ['E.1', 'shared'], ['F.1', 'shared'], ['G.1', 'g'], ['I.1', 'i'], ['J.1', 'j']
  ]),
  nodes: Object.fromEntries([
    ['a', ['a', 'b', 'b', 'c', 'd', 'shared', 'within', 'old', 'cut', 'retired', 'helper']],
    ['within', []], ['b', []], ['c', []], ['d', []], ['shared', []],
    ['g', ['a']], ['i', ['helper']], ['j', ['b']], ['helper', ['i']], ['old', ['a']],
    ['cut', ['a']], ['retired', ['a']]
  ].map(([name, deps]) => [name, {deps, truncated: name === 'cut'}]))
};

const view = dual({sky, proof, id: 'A.2', tr});
const hasEdge = (from, to, kind) => view.edges.some(edge =>
  edge.from === from && edge.to === to && edge.kind === kind);
assert.ok(view.nodes.some(node => node.id === 'A' && node.focus));
assert.ok(view.nodes.some(node => node.id === 'A.2' && node.focus && node.title.includes('A.1, A.2')));
assert.ok(!view.nodes.some(node => node.id === 'A.1'), 'one diagram node per compiled declaration');
assert.ok(hasEdge('A', 'B', 'generalizes'));
assert.ok(hasEdge('C', 'A', 'depends'));
assert.ok(hasEdge('A', 'H', 'approximates'));
assert.equal(view.edges.filter(edge => edge.kind === 'equivalent').length, 1);
assert.ok(hasEdge('A.2', 'B.1', 'calls'));
assert.ok(hasEdge('A.2', 'C.1', 'calls'));
assert.ok(hasEdge('A.2', 'E.1', 'calls'));
assert.ok(hasEdge('G.1', 'A.2', 'calls'));
assert.ok(hasEdge('A', 'A.2', 'membership'));
assert.ok(!view.edges.some(edge => edge.to === 'E.1' && edge.kind === 'membership'));
assert.equal(view.edges.filter(edge => edge.kind === 'calls').length, 6);
assert.match(view.details.join('\n'), /Direct numbered references · 6 total · 1 within a theory/);
assert.match(view.details.join('\n'), /Same-direction catalogue relation · 2 · A → B, G → A/);
assert.match(view.details.join('\n'), /Reverse catalogue relation only · 1 · A → C/);
assert.match(view.details.join('\n'), /No catalogue relation in either direction · 1 · A → D/);
assert.match(view.details.join('\n'), /References involving declarations with multiple catalogue parents · 1/);
assert.match(view.details.join('\n'), /Mapped catalogue pairs with no observed direct numbered reference in either direction · 1/);
assert.match(view.details.join('\n'), /without an unambiguously mapped compiled proposition · 1 · H/);
assert.match(view.details.join('\n'), /without a complete, name-matched compiled root · 4 · A.4, A.5, A.6, A.7/);

for (const limit of [1, 2, 3, 6, 12, 22]) {
  const limited = dual({sky, proof, id: 'A.2', tr, limit});
  assert.ok(limited.nodes.length <= limit);
  for (const node of limited.nodes) {
    assert.ok(node.x >= 90 && node.x <= 910 && node.y >= 50 && node.y <= 600);
  }
  for (const edge of limited.edges) {
    assert.ok(limited.nodes.some(node => node.id === edge.from));
    assert.ok(limited.nodes.some(node => node.id === edge.to));
  }
}
assert.match(dual({sky, id: 'A', tr}).details[0], /Loading the compiled snapshot/);
assert.match(dual({sky, proof: false, id: 'A', tr}).details[0], /Compiled proof data is unavailable/);
assert.equal(dual({sky, proof, id: 'A.8', tr}).nodes.length, 0, 'retired IDs are not selectable');
console.log('Knowledge graph dual-layer tests passed');
