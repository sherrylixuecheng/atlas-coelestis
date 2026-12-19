const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const context = vm.createContext({});
context.window = context;
for (const file of ['atlas','references']) {
  vm.runInContext(fs.readFileSync(path.join(__dirname,'../site/js',file+'.js'),'utf8'), context);
}
const refs = context.AtlasReferences;
const paper = {ids:['A','B','C'], roles:{A:[{role:'model'}],B:[{role:'proof'}]}};
assert.equal(refs.keys.length,7);
assert(refs.matches(paper,'model',null));
assert(!refs.matches(paper,'model','B'));
assert(refs.matches(paper,'unclassified','C'));
assert(!refs.matches(paper,'unclassified','A'));
assert(refs.matches({ids:['A']},'unclassified','A'));
const en = (_, english) => english;
const html = refs.render({references:[{citation:'<title>',roles:[
  {role:'proof',locator:'<svg>',scope:'<script>',propositions:['A.1']}
]}]}, en);
assert.match(html,/Proof A.1/);
assert(!/<svg>|<script>|<title>/.test(html));
assert.match(refs.render({ref:'Old record'},en),/Old record/);
