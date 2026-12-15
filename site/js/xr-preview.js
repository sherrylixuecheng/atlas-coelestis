// Isolated bilingual WebXR entry point; no controls are added to the stable atlas.
const AtlasXRPreview = (() => {
  function init({
    doc = document, loc = location, fetcher = fetch,
    xr = AtlasWebXR, spatial = AtlasSpatial, layout = AtlasLayout,
    rendererFactory = AtlasXRRenderer, atlas = Atlas,
    nav = typeof navigator === 'undefined' ? undefined : navigator,
    clone = value => structuredClone(value), log = console
  } = {}) {
    const lang = new URLSearchParams(loc.search || '').get('lang') === 'zh' ? 'zh' : 'en';
    doc.documentElement.lang = lang;
    for (const link of doc.querySelectorAll?.('a.back, a.desktop-link') || []) {
      const url = new URL(link.href);
      url.searchParams.set('lang', lang);
      link.href = url.href;
    }
    const ui = Object.fromEntries(['xr-canvas','enter-xr','exit-xr','xr-status','selected-title','selected-meta','selected-summary','open-entry']
      .map(id => [id, doc.getElementById(id)]));
    const say = (zh, en) => lang === 'zh' ? zh : en;
    const translate = atlas.translator(() => lang);
    let renderer = null, activeHandle = null, pendingStart = null;
    let resolve, currentProp;
    let canEnter = false, destroyed = false, currentTheoryId = null;

    function setStatus(zh, en) { ui['xr-status'].textContent = say(zh, en); }
    function endState(attempt) {
      if (destroyed) return;
      if (destroyed || (pendingStart !== attempt && activeHandle !== attempt.handle)) return;
      activeHandle = null;
      pendingStart = null;
      ui['exit-xr'].disabled = true;
      ui['enter-xr'].disabled = !canEnter;
      setStatus('头显会话已结束。可以重新进入，或返回二维星图。', 'Headset session ended. You can re-enter or return to the 2D atlas.');
    }
    function extractRecordedSummary(record, language) {
      if (!record || typeof record.reviewed !== 'string' || !record.reviewed.trim()) return null;
      if (typeof record.en !== 'string' || !record.en.trim() || typeof record.zh !== 'string' || !record.zh.trim()) return null;
      const extractOpeningParagraph = text => {
        const first = text.trim().split(/\n\s*\n/)[0]?.trim();
        if (!first) return null;
        // Remove only Markdown emphasis around the source's opening label; keep prose literal.
        return first.replace(/^\*\*[^*]+\*\*\s*/, '').replace(/\*\*(.*?)\*\*/g, '$1').trim() || null;
      };
      const zh = extractOpeningParagraph(record.zh), en = extractOpeningParagraph(record.en);
      return zh && en ? (language === 'zh' ? zh : en) : null;
    }
    function selectTheory({id: theoryId,propositionId}, anchorId = theoryId, section) {
      const theory = theoriesById.get(theoryId);
      if (!theory) return;
      currentTheoryId = theory.id;
      function syncReading(pid) {
        currentProp=pid;
        const key=pid || theory.id;
        for (const link of doc.querySelectorAll?.('a.back, a.desktop-link') || []) {
          const url = new URL(link.href);
          url.searchParams.set('star',key);
          link.href = url.href;
        }
        ui['open-entry'].href = `./?lang=${lang}&star=${encodeURIComponent(key)}`;
      }
      syncReading(propositionId);
      const title = spatialTitle(theory, lang);
      ui['selected-title'].textContent = title;
      const direction = directionsById.get(theory.dir);
      const directionName = direction ? (direction[lang] || direction.en) : `Direction ${theory.dir}`;
      const status = atlas.statusLabel(theory.status, translate);
      ui['selected-meta'].textContent = `${theory.id} · ${directionName} · ${status}`;
      ui['open-entry'].hidden = false;
      const summary = extractRecordedSummary(explanationsById[theory.id], lang);
      ui['selected-summary'].textContent = summary || '';
      ui['selected-summary'].hidden = !summary;
      const card = {
        id: theory.id,
        title,
        status: directionName + " · " + status,
        summary,
        readLabel: say('在二维星图中阅读', 'Read in 2D atlas')
      };
      if (!renderer) return;
      XRReading.pages(theory,theoriesById,lang,c => {syncReading(c.propositionId);renderer.setCard(c,anchorId);},target => selectTheory(target,anchorId), currentProp, section)(card);
    }

    function setupSearch() {
      const form = doc.getElementById('xr-search');
      if (!form) return;
      Nocturne.init({container:doc.getElementById('xr-music'),tr:say});
      const field = doc.getElementById('xr-query'), list = doc.getElementById('xr-options');
      const items = [...theoriesById.values()];
      for (const t of items) list.append(new Option(spatialTitle(t,lang),t.id));
      field.oninput = () => field.setCustomValidity('');
      form.onsubmit = event => {
        event.preventDefault();
        const q = field.value.trim().toLowerCase();
        const target = resolve?.(q.toUpperCase()) || resolve?.(field.value.trim());
        if (target) return selectTheory({id:target.theoryId,propositionId:target.propositionId});
        const t = theoriesById.get(q.toUpperCase()) || items.find(t => q && [t.name,spatialTitle(t,lang)].some(s => s.toLowerCase().includes(q)));
        if (t) selectTheory(t);
        else {
          field.setCustomValidity(say('未找到这颗星','No matching star'));
          field.reportValidity();
        }
      };
      const initial = new URLSearchParams(loc.search).get('star');
      const target = resolve?.(initial);
      if (target) {field.value = initial; selectTheory({id:target.theoryId,propositionId:target.propositionId});return;}
      if (theoriesById.has(initial)) { field.value = initial; selectTheory({id:initial}); }
    }

    let theoriesById = new Map(), directionsById = new Map(), explanationsById = {};
    async function load() {
      try {
        const [response, explanationResponse] = await Promise.all([
          fetcher('sky.json'),
          fetcher('explain.json').catch(() => null)
        ]);
        if (!response.ok) throw new Error(`sky.json: ${response.status}`);
        const data = await response.json();
        if (explanationResponse?.ok) {
          try { explanationsById = await explanationResponse.json(); }
          catch { explanationsById = {}; }
        }
        const {stars, graph} = layout.compute(clone(data));
        const scene = spatial.create({stars, graph, immersive:true});
        if (!scene.nodes.length) throw new Error('The chart has no theory nodes.');
        resolve = scene.resolve;
        theoriesById = new Map(data.theories.map(theory => [theory.id, theory]));
        directionsById = new Map(data.directions.map(direction => [direction.n, direction]));
        if (destroyed) return;
        setupSearch();
        canEnter = await xr.canEnter(nav);
        if (destroyed) return;
        if (canEnter) renderer = rendererFactory.mount(ui['xr-canvas'], scene, {onSelect: selectTheory, onRead: readTheory,
          galleryOptions:{lang,books:data.theories,open:(id,section)=>{
            const key=id || currentTheoryId || data.theories[0].id;
            selectTheory({id:key},key,section);
          }}});
        ui['enter-xr'].disabled = !canEnter;
        setStatus(canEnter
          ? '支持 WebXR；点击“进入头显”以开始坐姿观星。' : '此浏览器或设备不支持沉浸式 WebXR；可查看桌面原型或返回二维星图。',
        canEnter
          ? 'WebXR is available. Select “Enter headset” to begin the seated observatory.' : 'Immersive WebXR is unavailable here. Try the desktop preview or return to the 2D atlas.');
      } catch (error) {
        if (destroyed) return;
        ui['enter-xr'].disabled = true;
        setStatus('星图或渲染器未能载入；请使用本地 HTTP 服务或 HTTPS 页面打开。', 'The chart or renderer could not load. Open this page through a local HTTP server or HTTPS.');
        ui['selected-title'].textContent = say('预览不可用', 'Preview unavailable');
        log.error(error);
      }
    }

    async function readTheory(key) {
      const theoryId = typeof key === 'string' ? key : key?.id;
      if (!theoryId || !theoriesById.has(theoryId)) return;
      const href = `./?lang=${lang}&star=${encodeURIComponent(theoryId === currentTheoryId && currentProp || theoryId)}`;
      if (activeHandle && !activeHandle.ended) {
        try { await activeHandle.end(); }
        catch (error) {
          setStatus(`退出头显时出错：${error.message || error}`, `Could not exit the headset: ${error.message || error}`);
          return;
        }
      }
      if (typeof loc.assign === 'function') loc.assign(href);
      else loc.href = href;
    }
    function openSelected(event) {
      event.preventDefault();
      if (currentTheoryId) readTheory(currentTheoryId);
    }

    // requestSession must remain directly inside this user-gesture handler.
    async function enterFromClick() {
      if (!renderer || !canEnter || activeHandle || pendingStart || destroyed) return;
      const attempt = {handle: null};
      pendingStart = attempt;
      ui['enter-xr'].disabled = true;
      ui['exit-xr'].disabled = true;
      setStatus('正在请求头显会话…', 'Requesting a headset session…');
      try {
        const handle = await xr.start({
          nav, options: {optionalFeatures: ['local-floor']},
          onEnd: () => endState(attempt)
        });
        attempt.handle = handle;
        if (destroyed || pendingStart !== attempt) {
          if (!handle.ended) await handle.end();
          return;
        }
        pendingStart = null;
        activeHandle = handle;
        ui['exit-xr'].disabled = false;
        const gallery=doc.getElementById('xr-gallery')?.checked;
        await renderer.attachSession(handle.session,currentTheoryId,gallery);
        if (activeHandle === handle && !destroyed && currentTheoryId && !gallery) selectTheory({id:currentTheoryId,propositionId:currentProp});
        if (!destroyed && activeHandle === handle && !handle.ended) setStatus('已进入头显。使用控制器指向星点并触发选择；按系统按钮退出。', 'Headset active. Point a controller at a star and select it; use the system control to exit.');
      } catch (error) {
        if (destroyed || (pendingStart !== attempt && activeHandle !== attempt.handle)) return;
        if (pendingStart === attempt) pendingStart = null;
        if (attempt.handle && !attempt.handle.ended) {
          try { await attempt.handle.end(); }
          catch { /* Retain the exit control so the user can retry. */ }
        }
        if (destroyed || pendingStart || (activeHandle && activeHandle !== attempt.handle)) return;
        ui['exit-xr'].disabled = !activeHandle;
        ui['enter-xr'].disabled = !!activeHandle || !canEnter;
        setStatus(`头显会话未能启动：${error.message || error}`, `Could not start the headset session: ${error.message || error}`);
        log.error(error);
      }
    }
    async function exitFromClick() {
      if (!activeHandle) return;
      try { await activeHandle.end(); }
      catch (error) { setStatus(`退出头显时出错：${error.message || error}`, `Could not exit the headset: ${error.message || error}`); }
    }

    ui['enter-xr'].addEventListener('click', enterFromClick);
    ui['exit-xr'].addEventListener('click', exitFromClick);
    ui['open-entry'].addEventListener('click', openSelected);
    const ready = load();
    return {
      ready,
      destroy() {
        if (destroyed) return;
        destroyed = true;
        pendingStart = null;
        ui['enter-xr'].removeEventListener('click', enterFromClick);
        ui['exit-xr'].removeEventListener('click', exitFromClick);
        ui['open-entry'].removeEventListener('click', openSelected);
        renderer?.destroy();
        if (activeHandle && !activeHandle.ended) activeHandle.end().catch(() => {});
      }
    };
  }
  return {init};
})();

if (typeof document !== 'undefined' && document.getElementById('xr-canvas')) {
  if (typeof AtlasWebXR === 'undefined' || typeof AtlasXRRenderer === 'undefined' ||
      typeof spatialTitle === 'undefined' || typeof AtlasSpatial === 'undefined' || typeof AtlasLayout === 'undefined' || typeof Atlas === 'undefined') {
    document.getElementById('xr-status').textContent =
      '预览脚本加载不完整，请刷新或返回二维星图。 · A preview script failed to load. Reload or return to the 2D atlas.';
  } else AtlasXRPreview.init();
}
