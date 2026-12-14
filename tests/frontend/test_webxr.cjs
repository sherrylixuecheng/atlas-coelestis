// WebXR capability and session lifecycle tests use only Node's built-in modules.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const root = path.resolve(__dirname, '../..');
const context = vm.createContext({});
vm.runInContext(fs.readFileSync(path.join(root, 'site/js/webxr.js'), 'utf8'), context);
const xr = vm.runInContext('AtlasWebXR', context);

class FakeSession {
  constructor() { this.listeners = new Map(); this.endCalls = 0; }
  addEventListener(type, callback) { this.listeners.set(type, callback); }
  removeEventListener(type, callback) {
    if (this.listeners.get(type) === callback) this.listeners.delete(type);
  }
  async end() {
    this.endCalls++;
    this.listeners.get('end')?.({type: 'end'});
  }
}

(async () => {
  assert.equal(xr.supported({}), false);
  assert.equal(await xr.canEnter({}), false);
  await assert.rejects(xr.start({nav: {}}), /unavailable/);

  const unsupported = {xr: {isSessionSupported: async () => { throw Error('denied'); }, requestSession: async () => {}}};
  assert.equal(await xr.canEnter(unsupported), false);

  const session = new FakeSession();
  const nav = {xr: {
    isSessionSupported: async kind => kind === 'immersive-vr',
    requestSession: async (kind, options) => {
      assert.equal(kind, 'immersive-vr');
      assert.deepEqual(options, {optionalFeatures: ['local-floor']});
      return session;
    }
  }};
  let endings = 0;
  const handle = await xr.start({nav, options: {optionalFeatures: ['local-floor']}, onEnd: () => endings++});
  assert.equal(handle.ended, false);
  session.listeners.get('end')({type: 'end'}); // headset or browser ended the session
  assert.equal(handle.ended, true);
  assert.equal(endings, 1);
  await handle.end();
  assert.equal(session.endCalls, 0, 'end is idempotent after an external session end');

  const second = new FakeSession();
  const secondHandle = await xr.start({nav: {...nav, xr: {...nav.xr, requestSession: async () => second}}, onEnd: () => endings++});
  await secondHandle.end();
  assert.equal(secondHandle.ended, true);
  assert.equal(second.endCalls, 1);
  assert.equal(endings, 2);

  const retrySession = new FakeSession();
  let retryCalls = 0;
  retrySession.end = async () => {
    retryCalls++;
    if (retryCalls === 1) throw Error('temporary end failure');
    retrySession.listeners.get('end')?.({type: 'end'});
  };
  const retryHandle = await xr.start({nav: {...nav, xr: {...nav.xr, requestSession: async () => retrySession}}});
  const failedEnd = retryHandle.end();
  const concurrentEnd = retryHandle.end();
  assert.equal(failedEnd, concurrentEnd, 'concurrent end calls share one in-flight request');
  await assert.rejects(failedEnd, /temporary end failure/);
  assert.equal(retryHandle.ended, false, 'a rejected end remains retryable');
  await retryHandle.end();
  assert.equal(retryHandle.ended, true);
  assert.equal(retryCalls, 2);

  const failure = Error('permission denied');
  let reported;
  await assert.rejects(xr.start({nav: {...nav, xr: {...nav.xr, requestSession: async () => { throw failure; }}}, onError: e => reported = e}), failure);
  assert.equal(reported, failure);
  console.log('WebXR lifecycle checks passed');
})().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
