const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const context = {};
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
