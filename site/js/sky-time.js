// Chronology uses only the earliest cited publication year supplied by the catalogue.
window.SkyTime = (() => {
  'use strict';
  function mount({data, scene, lang, host, render, clear, focus, selected}) {
    const records = Array.isArray(data) ? data : (data?.stars || data?.theories || []);
    const years = new Map(records.map(t => [t.id, Number.isInteger(t.referenceYear) ? t.referenceYear : null]));
    const dated = [...years.values()].filter(Number.isInteger);
    const min = dated.length ? Math.min(...dated) : 0, max = dated.length ? Math.max(...dated) : 0;
    const zh = typeof lang === 'function' ? lang('中','en') === '中' : String(lang || '').toLowerCase().startsWith('zh');
    const tr = (a,b) => zh ? a : b;
    let active = false, year = min, showUndated = false, timer = null;
    const toggle = document.createElement('button');
    toggle.type = 'button'; toggle.className = 'st-toggle';
    toggle.textContent = tr('时光星图','Time sky');
    toggle.setAttribute('aria-expanded','false');
    host.append(toggle);
    const panel = document.createElement('section');
    panel.className = 'st-panel'; panel.hidden = true;
    panel.setAttribute('aria-label',tr('文献年代星图','Cited-year sky'));
    panel.innerHTML = `<div class="st-header"><span>✧ CHRONOLOGIA</span><button type="button" data-close aria-label="${tr('关闭时间模式','Close time mode')}">×</button></div>
      <h2>${tr('拨动时光','Travel through time')}</h2>
      <p>${tr('按所引文献中最早的出版年显示；并非理论发现或收入图谱的年份。','Stars appear by their earliest cited publication year, not the year of discovery or admission to the atlas.')}</p>
      <div class="st-dial"><span>${tr('最早所引文献出版年','Earliest cited publication year')}</span><output data-year></output><input data-range type="range" min="${min}" max="${max}" step="1" aria-label="${tr('所引文献出版年','Cited publication year')}"><div class="st-controls"><button type="button" data-prev aria-label="${tr('后退一百年','Back 100 years')}">−100</button><button type="button" data-play></button><button type="button" data-next aria-label="${tr('前进一百年','Forward 100 years')}">+100</button></div></div>
      <button type="button" data-latest></button>
      <label class="st-undated"><input type="checkbox" data-undated> ${tr('显示未纪年条目','Show undated entries')} <span data-count></span></label>
      <p class="st-note">${tr('未纪年表示没有已核对的所引文献年份。关闭后恢复完整星图。','Undated means no checked cited year. Closing restores the full sky.')}</p>`;
    document.body.append(panel);
    const range = panel.querySelector('[data-range]'), output = panel.querySelector('[data-year]');
    const play = panel.querySelector('[data-play]'), check = panel.querySelector('[data-undated]');
    const count = panel.querySelector('[data-count]');
    count.textContent = '(' + (scene.nodes.filter(n => !Number.isInteger(years.get(n.id))).length) + ')';
    const latest=panel.querySelector('[data-latest]');
    const ordered=records.filter(t=>Number.isInteger(t.referenceYear)).sort((a,b)=>a.referenceYear-b.referenceYear);
    function sync() {
      const shown=ordered.filter(t=>t.referenceYear<=year), t=shown.at(-1);
      latest.hidden=!t;
      if(t){
        latest.textContent=tr('定位','Find')+' '+t.id+' · '+t.referenceYear+'  ('+shown.length+'/'+ordered.length+')';
        latest.onclick=()=>{stop();focus?.(t.id);};
      }
      range.value = String(year); output.textContent = dated.length ? String(year) : '—';
      play.textContent = timer ? tr('暂停','Pause') : tr('播放','Play');
      play.setAttribute('aria-label',timer ? tr('暂停时间播放','Pause time playback') : tr('播放时间','Play time'));
      play.disabled = !dated.length || motion?.matches; range.disabled = !dated.length;
    }
    const motion = window.matchMedia?.('(prefers-reduced-motion: reduce)');
    motion?.addEventListener?.('change', () => { if (motion.matches) stop(); else sync(); });
    function clearHidden() { if (!selected) { clear?.(); return; } const id = selected(); if (id && !visible({id})) clear?.(); }
    function stop() { if (timer !== null) { clearInterval(timer); timer = null; } sync(); }
    function setYear(value) { year = Math.max(min,Math.min(max,value)); sync(); clearHidden(); render?.(); }
    function open() { if (active) return; active = true; panel.hidden = false; toggle.setAttribute('aria-expanded','true'); clearHidden(); sync(); render?.(); }
    function close() { if (!active) return; stop(); active = false; panel.hidden = true; toggle.setAttribute('aria-expanded','false'); render?.(); toggle.focus(); }
    toggle.addEventListener('click', () => active ? close() : open());
    panel.querySelector('[data-close]').addEventListener('click',close);
    panel.querySelector('[data-prev]').addEventListener('click',() => { stop(); setYear(year-100); });
    panel.querySelector('[data-next]').addEventListener('click',() => { stop(); setYear(year+100); });
    range.addEventListener('input',() => { const value = Number(range.value); stop(); setYear(value); });
    check.addEventListener('change',() => { showUndated = check.checked; clearHidden(); render?.(); });
    play.addEventListener('click',() => {
      if (timer !== null) { stop(); return; }
      if (motion?.matches) return;
      if (year >= max) setYear(min);
      timer = setInterval(() => { if (year >= max) { stop(); return; } const next=ordered.find(t=>t.referenceYear>year); setYear(next && next.referenceYear-year>5?next.referenceYear:year+1); if (year >= max) stop(); },160);
      sync();
    });
    function visible(node) {
      if (!active) return true;
      const y = years.get(node.id);
      return Number.isInteger(y) ? y <= year : showUndated;
    }
    // A still halo identifies the stars entering at the selected year, without motion.
    function draw(ctx, view) {
      if (!active) return;
      ctx.save(); ctx.strokeStyle = '#f3d38e'; ctx.lineWidth = 1; ctx.globalAlpha = .7;
      for (const node of scene.nodes) {
        if (years.get(node.id) !== year) continue;
        const p = view(node); if (!p) continue;
        ctx.beginPath(); ctx.arc(p.x,p.y,9,0,Math.PI*2); ctx.stroke();
      }
      ctx.restore();
    }
    sync();
    return {visible, draw, open, close, pause:()=>{ if (timer !== null) stop(); }};
  }
  return {mount};
})();
