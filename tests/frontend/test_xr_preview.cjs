// Preview-page wiring can be checked without a browser or headset.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const source = fs.readFileSync(path.resolve(__dirname, '../../site/js/xr-preview.js'), 'utf8');
const page = fs.readFileSync(path.resolve(__dirname, '../../site/xr-preview.html'), 'utf8');
assert.match(page, /Headset-only rendering/);
assert.match(page, /spatial-3d\.html/);

const stable = fs.readFileSync(path.resolve(__dirname, '../../site/index.html'), 'utf8');
assert.doesNotMatch(stable, /webxr-enter|js\/webxr\.js|css\/webxr\.css|js\/spatial-titles\.js/);
const atlasScript = fs.readFileSync(path.resolve(__dirname, '../../site/js/atlas.js'), 'utf8');
const titleScript = fs.readFileSync(path.resolve(__dirname, '../../site/js/spatial-titles.js'), 'utf8');
const getTitle = vm.runInNewContext(titleScript + '\nspatialTitle');
const actual = require('../../site/sky.json').theories.find(t => t.id === 'QM-02');
assert.match(getTitle(actual, 'zh'), /变分原理/);
assert.equal(getTitle(actual, 'en'), actual.name);
assert.equal(getTitle({...actual, name: 'Changed scope'}, 'zh'), 'Changed scope');
assert.equal(getTitle({...actual, zh: '目录标题'}, 'zh'), '目录标题');

class Element {
  constructor() { this.listeners = new Map(); this.disabled = false; this.hidden = true; this.textContent = ''; this.href = ''; }
  addEventListener(name, callback) { this.listeners.set(name, callback); }
  removeEventListener(name, callback) { if (this.listeners.get(name) === callback) this.listeners.delete(name); }
  click() { this.listeners.get('click')?.(); }
}
function makeDocument() {
  const elements = new Map(['xr-canvas','enter-xr','exit-xr','xr-status','selected-title','selected-meta','selected-summary','open-entry']
    .map(id => [id, new Element()]));
  return {elements, documentElement: {lang: ''}, getElementById: id => elements.get(id)};
}
function dependencies({supported = true, onEnter, startFailure, explanations = {}, attachSession, endFailure} = {}) {
  const doc = makeDocument();
  const direction = {n: 8, en: 'Quantum foundations', zh: '量子基础'};
  const theory = {id: 'QM-02', dir: 8, status: 'proved', en: 'Rayleigh–Ritz', zh: '瑞利–里茨原理'};
  const secondTheory = {id: 'QM-03', dir: 8, status: 'todo', en: 'Second theory', zh: '第二条理论'};
  const theories = [theory, secondTheory];
  const stars = theories.map((item, i) => ({...item, x: i + 1, y: 2, z: 0, mag: i}));
  const scene = {nodes: stars};
  let selection, read, lastCard = null;
  let attachCount = 0, destroyCount = 0, startCount = 0, ended = 0, sessionNumber = 0;
  let inGesture = false;
  const renderer = {
    mount(canvas, snapshot, options) {
      assert.equal(canvas, doc.getElementById('xr-canvas'));
      assert.equal(snapshot.nodes.length, 2);
      selection = options.onSelect;
      read = options.onRead;
      return {
        attachSession: session => { attachCount++; return attachSession?.(session) ?? Promise.resolve(); },
        setCard: card => { lastCard = card; },
        destroy: () => destroyCount++
      };
    }
  };
  const xr = {
    async canEnter() { return supported; },
    start(options) {
      assert.equal(inGesture, true, 'requestSession is initiated inside the click handler');
      startCount++;
      onEnter?.(options);
      if (startFailure) return Promise.reject(startFailure);
      let hasEnded = false;
      const handle = {
        session: {id: `session-${++sessionNumber}`},
        get ended() { return hasEnded; },
        async end() {
          if (hasEnded) return;
          ended++;
          if (endFailure && ended === 1) throw endFailure;
          hasEnded = true;
          options.onEnd();
        }
      };
      return Promise.resolve(handle);
    }
  };
  const els = doc.elements;
  els.get('enter-xr').click = () => { inGesture = true; els.get('enter-xr').listeners.get('click')?.(); inGesture = false; };
  const context = vm.createContext({URLSearchParams, console: {error() {}}});
  vm.runInContext(atlasScript, context);
  vm.runInContext(titleScript, context);
  vm.runInContext(fs.readFileSync(path.resolve(__dirname, '../../site/js/xr-reading.js'), 'utf8'), context);
  vm.runInContext(source, context);
  const init = vm.runInContext('AtlasXRPreview.init', context);
  const navigation = [];
  const controller = init({
    doc, loc: {search: '?lang=zh', assign: href => navigation.push(href)},
    fetcher: async resource => resource === 'sky.json'
      ? ({ok: true, json: async () => ({theories, directions: [direction]})})
      : ({ok: true, json: async () => explanations}),
    xr, spatial: {create: () => scene}, layout: {compute: () => ({stars, graph: {}})}, rendererFactory: renderer,
    atlas: {translator: () => (zh, en) => zh, statusLabel: key => key}, nav: {}, clone: value => value
  });
  return {
    doc, controller, els, navigation,
    get stats() { return {attachCount, destroyCount, startCount, ended}; },
    get selection() { return selection; }, get read() { return read; }, get card() { return lastCard; }
  };
}

async function flush() { await new Promise(resolve => setImmediate(resolve)); }

(async () => {
  const app = dependencies({
    onEnter: options => assert.deepEqual(Array.from(options.options.optionalFeatures), ['local-floor']),
    explanations: {
      'QM-02': {en: '**Statement.** Exact English statement.\n\nLonger note.', zh: '**内容。** 精确中文陈述。\n\n更多说明。', reviewed: 'Reviewer 2026-12-14'},
      'QM-03': {en: 'Unreviewed English note.', zh: '未审核中文说明。', reviewed: null}
    }
  });
  await app.controller.ready;
  assert.equal(app.doc.documentElement.lang, 'zh');
  assert.equal(app.els.get('enter-xr').disabled, false);
  app.els.get('enter-xr').click();
  assert.equal(app.stats.startCount, 1);
  await flush();
  assert.equal(app.stats.attachCount, 1);
  app.selection({id: 'QM-02'});
  assert.equal(app.els.get('selected-title').textContent, '瑞利–里茨原理');
  assert.equal(app.els.get('selected-meta').textContent, 'QM-02 · 量子基础 · proved');
  assert.equal(app.els.get('selected-summary').textContent, '精确中文陈述。');
  assert.equal(app.els.get('selected-summary').hidden, false);
  assert.deepEqual(JSON.parse(JSON.stringify(app.card)), {
    id: 'QM-02', title: '瑞利–里茨原理', status: '量子基础 · proved', summary: '精确中文陈述。', readLabel: '在二维星图中阅读'
  });
  assert.equal(app.els.get('open-entry').href, './?lang=zh&star=QM-02');
  app.read('QM-02');
  await flush();
  assert.equal(app.stats.ended, 1, 'reading a card ends the current headset session');
  assert.deepEqual(app.navigation, ['./?lang=zh&star=QM-02']);

  app.selection({id: 'QM-03'});
  assert.equal(app.els.get('selected-title').textContent, '第二条理论');
  assert.equal(app.els.get('selected-summary').hidden, true, 'unreviewed bilingual explanation is not shown');
  assert.equal(app.card.summary, null);
  app.els.get('enter-xr').click();
  await flush();
  assert.equal(app.stats.attachCount, 2);
  app.els.get('exit-xr').click();
  await flush();
  assert.equal(app.stats.ended, 2);
  assert.equal(app.els.get('enter-xr').disabled, false);
  app.controller.destroy();
  assert.equal(app.stats.destroyCount, 1);

  const unsupported = dependencies({supported: false});
  await unsupported.controller.ready;
  assert.equal(unsupported.els.get('enter-xr').disabled, true);
  assert.match(unsupported.els.get('xr-status').textContent, /不支持/);
  unsupported.els.get('enter-xr').click();
  assert.equal(unsupported.stats.startCount, 0);
  unsupported.controller.destroy();

  const denied = dependencies({startFailure: Error('permission denied')});
  await denied.controller.ready;
  denied.els.get('enter-xr').click();
  await flush();
  assert.match(denied.els.get('xr-status').textContent, /permission denied/);
  assert.equal(denied.els.get('enter-xr').disabled, false);
  denied.controller.destroy();

  const destroyedDuringEntry = dependencies();
  await destroyedDuringEntry.controller.ready;
  destroyedDuringEntry.els.get('enter-xr').click();
  destroyedDuringEntry.controller.destroy();
  await flush();
  assert.equal(destroyedDuringEntry.stats.ended, 1, 'a session that resolves after destroy is immediately ended');
  assert.equal(destroyedDuringEntry.stats.attachCount, 0);

  const attachFailed = dependencies({attachSession: async () => { throw Error('renderer attach failed'); }});
  await attachFailed.controller.ready;
  attachFailed.els.get('enter-xr').click();
  await flush();
  assert.equal(attachFailed.stats.ended, 1, 'renderer attach failure ends its matching session');
  assert.equal(attachFailed.els.get('enter-xr').disabled, false, 'failed attach restores entry UI');
  attachFailed.controller.destroy();

  const attachAndEndFailed = dependencies({
    attachSession: async () => { throw Error('renderer attach failed'); },
    endFailure: Error('session end failed')
  });
  await attachAndEndFailed.controller.ready;
  attachAndEndFailed.els.get('enter-xr').click();
  await flush();
  assert.equal(attachAndEndFailed.els.get('exit-xr').disabled, false,
    'failed cleanup keeps the handle available for an exit retry');
  attachAndEndFailed.els.get('exit-xr').click();
  await flush();
  assert.equal(attachAndEndFailed.stats.ended, 2);
  assert.equal(attachAndEndFailed.els.get('enter-xr').disabled, false);
  attachAndEndFailed.controller.destroy();

  let resolveFirst, rejectFirst, resolveSecond;
  const racing = dependencies({attachSession: session => {
    if (session.id === 'session-1') return new Promise((resolve, reject) => { resolveFirst = resolve; rejectFirst = reject; });
    return new Promise(resolve => { resolveSecond = resolve; });
  }});
  await racing.controller.ready;
  racing.els.get('enter-xr').click();
  await flush();
  racing.els.get('exit-xr').click();
  await flush();
  racing.els.get('enter-xr').click();
  await flush();
  rejectFirst(Error('late old attach failure'));
  await flush();
  assert.match(racing.els.get('xr-status').textContent, /正在请求头显会话|已进入头显/,
    'late failure from the previous session does not overwrite current status');
  resolveSecond();
  await flush();
  assert.match(racing.els.get('xr-status').textContent, /已进入头显/);
  racing.controller.destroy();

  console.log('XR preview wiring checks passed');
})().catch(error => {
  console.error(error);
  process.exitCode = 1;
});

// Card pages use only explicit catalogue records and retain their parent ID for Read.
{
  const scope = vm.createContext({OrbitData:{companions:{'A.1':[[17,'x = 1',['特例','Case'],['一','One']]]}},spatialTitle:t=>t.name});
  vm.runInContext(atlasScript, scope);
  const pages = vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/xr-reading.js'),'utf8')+'\nXRReading.pages',scope);
  let shown, visited;
  const a = {id:'A',propositions:[{id:'A.1',name:'Claim',lean:'Example.claim'},{retired:true,id:'A.2'}],depends:['B','missing']};
  pages(a,new Map([['B',{name:'Prior'}]]),'en',card=>shown=card,t=>visited=t.id)({id:'A',title:'Theory'});
  shown.actions[0].run();
  assert.equal(shown.summary,'Example.claim');
  shown.actions.at(-1).run();
  assert.match(shown.status,/Editorial · Case · L17/);
  shown.actions.at(-1).run();
  assert.equal(shown.id,'A');
  assert.equal(shown.title,'Prior');
  shown.actions.find(a=>a.label==='Visit').run();
  assert.equal(visited,'B');
}

// Headset room cards only consult a private note after the reader requests it.
{
  let reads = 0, card, visited;
  const scope = vm.createContext({spatialTitle:t=>t.name,SpatialRooms:{
    shelfEntries:(items,d)=>items.filter(t=>t.dir===d),
    readNote:id=>{reads++;return 'memo '+id;}
  }});
  vm.runInContext(atlasScript, scope);
  const pages = vm.runInContext(fs.readFileSync(path.resolve(__dirname,'../../site/js/xr-reading.js'),'utf8')+'\nXRReading.pages',scope);
  const a={id:'A',name:'Alpha',dir:1,referenceYear:1900}, b={id:'B',name:'Beta',dir:1,referenceYear:1901};
  pages(a,new Map([['A',a],['B',b]]),'en',next=>card=next,t=>visited=t.id)({id:'A',title:a.name});
  const choose = label => card.actions.find(a=>a.label===label).run();
  choose('Almanac'); choose('›'); assert.match(card.summary,/1901/);
  choose('Back'); choose('Shelf'); choose('›'); choose('Visit'); assert.equal(visited,'B');
  assert.equal(reads,0);
  choose('Back'); choose('Note'); assert.equal(card.summary,'memo A');
}
