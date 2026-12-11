/* A small, local companion to the atlas. No catalogue data is changed. */
(() => {
  'use strict';
  window.initVoyage = ({ stars, dirs, select, lang, quiet, edges }) => {
    const byId = new Map(stars.map(s => [s.id, s]));
    const dirById = new Map(dirs.map(d => [d.n, d]));
    const readSet = key => { try { const v = JSON.parse(localStorage.getItem(key) || '[]'); return new Set(Array.isArray(v) ? v.filter(x => byId.has(x)) : []); } catch (_) { return new Set(); } };
    const save = (key, set) => { try { localStorage.setItem(key, JSON.stringify([...set])); } catch (_) {} };
    const visited = readSet('atlas-voyage-visited');
    const favorites = readSet('atlas-voyage-favorites');
    const adjacency = new Map(stars.map(s => [s.id, []]));
    for (const e of edges || []) if (byId.has(e.from) && byId.has(e.to) && e.from !== e.to) {
      adjacency.get(e.from).push(e.to); adjacency.get(e.to).push(e.from);
    }
    const zh = () => lang() === 'zh';
    const txt = (cn, en) => zh() ? cn : en;
    const escape = x => String(x ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
    const title = s => `${s.id} · ${s.name}`;
    const entry = document.createElement('button');
    entry.type = 'button'; entry.className = 'btn voyage-entry'; entry.innerHTML = '<svg viewBox="0 0 32 32" aria-hidden="true" focusable="false"><circle cx="16" cy="16" r="12"/><circle cx="16" cy="16" r="9.5"/><path d="M16 2v4M16 26v4M2 16h4M26 16h4M16 7l2.3 6.7L25 16l-6.7 2.3L16 25l-2.3-6.7L7 16l6.7-2.3z"/><path d="M16 10v12M10 16h12"/></svg>'; 
    const panel = document.createElement('section');
    panel.className = 'voyage-panel'; panel.hidden = true;
    panel.setAttribute('aria-label', 'Voyage');
    const quote = document.createElement('div'); quote.className = 'voyage-quote'; quote.setAttribute('aria-live', 'polite');
    document.getElementById('zoom').prepend(entry);
    document.body.append(panel, quote);
    let tab = 'discover', from = '', to = '', path = null, quoteIndex = 0;
    const close = () => { panel.hidden = true; entry.setAttribute('aria-expanded', 'false'); };
    function openStar(id) { const s = byId.get(id); if (!s) return; close(); select(s); }
    function shortest(a, b) {
      if (!byId.has(a) || !byId.has(b)) return null;
      const queue = [a], prev = new Map([[a, null]]);
      for (let i = 0; i < queue.length && !prev.has(b); i++) for (const next of adjacency.get(queue[i])) if (!prev.has(next)) { prev.set(next, queue[i]); queue.push(next); }
      if (!prev.has(b)) return null;
      const result = []; for (let id = b; id !== null; id = prev.get(id)) result.unshift(id); return result;
    }
    function item(s, favorite = false) {
      const d = dirById.get(s.dir);
      return `<li><button class="voyage-star" data-open="${escape(s.id)}"><span>${escape(s.id)}</span><strong>${escape(s.name)}</strong><small>${escape(d ? d[zh() ? 'zh' : 'en'] : '')}</small></button>${favorite ? `<button class="voyage-remove" data-remove="${escape(s.id)}" aria-label="${escape(txt('取消收藏','Remove favorite'))}: ${escape(s.id)}">×</button>` : ''}</li>`;
    }
    function constellation(list) {
      const points = list.map((s, i) => {
        const x = list.length === 1 ? 150 : 20 + (i % 5) * 65;
        const y = 22 + Math.floor(i / 5) * 54 + (i % 2) * 13;
        return { s, x, y };
      });
      const height = Math.max(66, Math.ceil(list.length / 5) * 54 + 16);
      return `<figure class="voyage-constellation"><svg viewBox="0 0 300 ${height}" role="group" aria-label="${txt('个人星座，按收藏顺序排列','Personal constellation, in order saved')}"><polyline points="${points.map(p => `${p.x},${p.y}`).join(' ')}"/>${points.map(({s,x,y}) => `<g class="voyage-constellation-star" role="button" tabindex="0" data-open="${escape(s.id)}" aria-label="${escape(title(s))}"><circle class="voyage-hit" cx="${x}" cy="${y}" r="15"/><circle class="voyage-halo" cx="${x}" cy="${y}" r="7"/><path d="M${x} ${y-6} L${x+2} ${y-2} L${x+6} ${y} L${x+2} ${y+2} L${x} ${y+6} L${x-2} ${y+2} L${x-6} ${y} L${x-2} ${y-2} Z"/><text x="${x}" y="${y+19}" text-anchor="middle">${escape(s.id)}</text></g>`).join('')}</svg><figcaption>${txt('连线仅表示收藏顺序。','Lines indicate the order saved only.')}</figcaption></figure>`;
    }
    function options(value) { return `<option value="">${txt('选择理论…','Choose a theory…')}</option>` + stars.map(s => `<option value="${escape(s.id)}"${s.id === value ? ' selected' : ''}>${escape(title(s))}</option>`).join(''); }
    function render() {
      const tabs = [['discover',txt('漫游','Explore')], ['favorites',txt('收藏','Favorites')], ['path',txt('寻径','Paths')], ['todo',txt('待形式化','Unformalized')]];
      entry.title = txt('漫游星图','Explore the atlas'); entry.setAttribute('aria-label', entry.title);
      panel.setAttribute('aria-label', entry.title);
      let body = '';
      if (tab === 'discover') {
        const left = stars.filter(s => !visited.has(s.id)).length;
        body = `<p>${txt('每一次选择，都是一条新的航线。','Every choice opens a new course.')}</p><button class="voyage-action" data-random ${left ? '' : 'disabled'}>✦ ${txt('随机造访未读之星','Visit an unread star')}</button><p class="voyage-muted">${txt(`尚有 ${left} 颗未读`,`${left} unread stars remain`)}</p><button class="voyage-action voyage-print" data-print>${txt('下载纪念星图 PNG','Download commemorative sky PNG')}</button>`;
      } else if (tab === 'favorites') {
        const list = [...favorites].map(id => byId.get(id)).filter(Boolean);
        body = list.length ? `${constellation(list)}<ul class="voyage-list">${list.map(s => item(s, true)).join('')}</ul>` : `<p class="voyage-muted">${txt('还没有收藏。打开一颗星即可收藏。','No favorites yet. Open a star to save it.')}</p>`;
      } else if (tab === 'todo') {
        const list = stars.filter(s => s.status === 'todo');
        body = `<p class="voyage-muted">${txt('星表中尚待形式化的理论','Catalogue theories awaiting formalization')} · ${list.length}</p><ul class="voyage-list">${list.map(s => item(s)).join('')}</ul>`;
      } else {
        body = `<label>${txt('起点','From')}<select data-end="from">${options(from)}</select></label><label>${txt('终点','To')}<select data-end="to">${options(to)}</select></label><button class="voyage-action" data-find ${from && to ? '' : 'disabled'}>${txt('寻找最短路径','Find shortest path')}</button><p class="voyage-muted">${txt('沿星表中记录的关联双向寻路。','Follows recorded catalogue relationships in either direction.')}</p>`;
        if (path) body += path.length ? `<button class="voyage-action" data-show-path>${txt('在星图展示航线','Show route on the sky')}</button><ol class="voyage-route">${path.map(id => `<li><button data-open="${escape(id)}">${escape(title(byId.get(id)))}</button></li>`).join('')}</ol><p class="voyage-muted">${txt('依次选择星名，沿路阅读。','Select each star to read along the way.')}</p>` : `<p class="voyage-muted">${txt('这两颗星之间尚无已记录的关联路径。','No recorded path connects these stars.')}</p>`;
      }
      panel.innerHTML = `<header><div><span class="voyage-kicker">ATLAS COELESTIS</span><h2>${txt('星间漫游','A voyage among stars')}</h2></div><button class="voyage-close" aria-label="${txt('关闭','Close')}">×</button></header><nav aria-label="${txt('漫游方式','Voyage sections')}">${tabs.map(([id,label]) => `<button data-tab="${id}" aria-pressed="${id === tab}">${label}</button>`).join('')}</nav><div class="voyage-content">${body}</div>`;
      panel.querySelector('.voyage-close').onclick = () => { close(); entry.focus(); };
      panel.querySelectorAll('[data-tab]').forEach(b => b.onclick = () => { tab = b.dataset.tab; render(); panel.querySelector(`[data-tab="${tab}"]`).focus(); });
      panel.querySelectorAll('[data-open]').forEach(b => { b.onclick = () => openStar(b.dataset.open); if (b.namespaceURI === 'http://www.w3.org/2000/svg') b.onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); openStar(b.dataset.open); } }; });
      panel.querySelectorAll('[data-remove]').forEach(b => b.onclick = () => { favorites.delete(b.dataset.remove); save('atlas-voyage-favorites', favorites); render(); });
      panel.querySelectorAll('[data-end]').forEach(el => el.onchange = () => { if (el.dataset.end === 'from') from = el.value; else to = el.value; path = null; render(); });
      const show = panel.querySelector('[data-show-path]'); if (show) show.onclick = () => { if (window.skyModes && typeof window.skyModes.showPath === 'function') { close(); window.skyModes.showPath(path); } };
      const print = panel.querySelector('[data-print]'); if (print) print.onclick = downloadPlate;
      const find = panel.querySelector('[data-find]'); if (find) find.onclick = () => { path = shortest(from, to) || []; render(); };
      const random = panel.querySelector('[data-random]'); if (random) random.onclick = () => { const unread = stars.filter(s => !visited.has(s.id)); if (unread.length) openStar(unread[Math.floor(Math.random() * unread.length)].id); };
    }
    entry.setAttribute('aria-expanded', 'false');
    entry.onclick = () => { if (!panel.hidden) close(); else { render(); panel.hidden = false; entry.setAttribute('aria-expanded', 'true'); panel.querySelector('.voyage-close').focus(); } };
    document.addEventListener('keydown', e => { if (e.key === 'Escape' && !panel.hidden) { close(); entry.focus(); e.stopPropagation(); } });
    document.addEventListener('pointerdown', e => { if (!panel.hidden && !panel.contains(e.target) && e.target !== entry) close(); });
    async function downloadPlate() {
      await document.fonts.load('48px Pinyon');
      const canvas = document.createElement('canvas'); canvas.width = 2400; canvas.height = 2600;
      const g = canvas.getContext('2d'), cx = 1200, cy = 1260, radius = 1030, scale = radius / 1650;
      g.fillStyle = '#081525'; g.fillRect(0, 0, canvas.width, canvas.height);
      const engraving = new Image();
      engraving.src='galactic-dust.png';
      try {
        await engraving.decode();
        g.save();g.globalCompositeOperation='screen';g.globalAlpha=.72;
        g.drawImage(engraving,0,0,2400,2600);g.restore();
      } catch { /* The local chart remains printable without its dust layer. */ }
      g.strokeStyle='#c9ae78';g.lineWidth=2;g.strokeRect(40,40,2320,2520);
      g.lineWidth=1;g.strokeRect(50,50,2300,2500);
      g.save();g.translate(cx,cy);
      for(let i=0;i<360;i++){
        g.rotate(Math.PI/180);g.beginPath();g.moveTo(0,-radius+14);
        g.lineTo(0,-radius+(i%30===29?-22:i%10===9?-8:3));g.stroke();
      }
      g.restore();
      g.fillStyle = '#eee4d1'; g.textAlign = 'center'; g.font = '72px Georgia, serif'; g.fillText('ATLAS COELESTIS', cx, 130);
      g.fillStyle = '#c9ae78'; g.font = '27px Georgia, serif'; g.fillText(zh() ? '星图纪念 · 理论与其关联' : 'A COMMEMORATIVE MAP OF THEORIES', cx, 187);
      g.strokeStyle = '#c9ae78'; g.lineWidth = 3; g.beginPath(); g.arc(cx, cy, radius, 0, 2 * Math.PI); g.stroke();
      g.lineWidth = 1; g.beginPath(); g.arc(cx, cy, radius - 14, 0, 2 * Math.PI); g.stroke();
      g.save(); g.beginPath(); g.arc(cx, cy, radius - 20, 0, 2 * Math.PI); g.clip();
      const point = s => [cx + s.x * scale, cy + s.y * scale];
      g.strokeStyle = 'rgba(201,174,120,.38)'; g.lineWidth = 1.4;
      for (const d of dirs) for (const [a,b] of d.figure || []) { const [x,y] = point(a), [u,v] = point(b); g.beginPath(); g.moveTo(x,y); g.lineTo(u,v); g.stroke(); }
      for (const s of stars) { if (!Number.isFinite(s.x) || !Number.isFinite(s.y)) continue; const [x,y] = point(s); g.fillStyle = s.status === 'proved' ? '#f5d28c' : '#d4d9dc'; g.beginPath(); g.arc(x,y,s.status === 'proved' ? 5 : 3.5,0,2*Math.PI); g.fill(); }
      g.textAlign='center';
      for(const d of dirs){
        const x=cx+d.cx*scale,y=cy+d.cy*scale;
        if(!d.stars.length){
          g.strokeStyle='#c8cfd680';g.setLineDash([2,7]);g.beginPath();g.arc(x,y,d.rc*scale*.76,0,Math.PI*2);g.stroke();g.setLineDash([]);
        }
        const labelY=d.stars.length?Math.max(...d.stars.map(s=>point(s)[1]))+23:y+7;
        g.font='italic 19px Georgia';g.fillStyle=d.stars.length?'#f2d8a4':'#a7b7cd';
        g.fillText(String(d.n).padStart(2,'0'),x,labelY);
      }
      g.save();g.translate(cx,cy);g.fillStyle='#e2c28b';
      for(let i=0;i<8;i++){
        g.beginPath();g.moveTo(-4,0);g.lineTo(0,i%2?-26:-54);g.lineTo(4,0);g.fill();g.rotate(Math.PI/4);
      }
      g.restore();g.restore(); g.fillStyle = '#eee4d1'; g.font = '48px Pinyon, Georgia, serif'; g.fillText('The universe is a proof in progress.', cx, 2410);
      g.fillStyle = '#c9ae78'; g.font = '23px Georgia, serif'; g.fillText(zh() ? `${stars.length} 条理论   ·   ${dirs.length} 个方向   ·   以星座编号为索引` : `${stars.length} theories   ·   ${dirs.length} directions   ·   Catalogue numbers`, cx, 2460);
      const link = document.createElement('a'); link.download = 'atlas-coelestis-sky.png'; link.href = canvas.toDataURL('image/png'); link.click();
    }
    const cover = document.createElement('dialog'); cover.className = 'voyage-cover';
    document.body.append(cover);
    function renderCover() {
      cover.innerHTML = `<div class="voyage-cover-frame"><button class="voyage-cover-close" aria-label="${txt('关闭','Close')}">×</button><img class="voyage-cover-moon" src="moon.png" alt=""><p class="voyage-cover-overline">ATLAS COELESTIS</p><h2>${txt('天穹图志','Atlas Coelestis')}</h2><p class="voyage-cover-subtitle">${txt('物质世界的理论星图','A celestial atlas of the material world')}</p><div class="voyage-cover-rule">✦</div><blockquote>omnis ut est igitur per se natura duabus<br>constitit in rebus; nam corpora sunt et inane …<cite>Lucretius · <i>De rerum natura</i>, I.419–420</cite></blockquote><div class="voyage-cover-seal" aria-label="${txt('藏书印','Bookplate seal')}">${txt('天穹','EX<br>LIBRIS')}</div></div>`;
      cover.querySelector('button').onclick = () => cover.close();
    }
    const mastImage = document.querySelector('.masthead img');
    if (mastImage) {
      mastImage.tabIndex = 0; mastImage.setAttribute('role', 'button');
      const openCover = () => { renderCover(); cover.showModal(); };
      mastImage.addEventListener('click', openCover);
      mastImage.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); openCover(); } });
    }
    function sparkle() {
      if (matchMedia('(prefers-reduced-motion: reduce)').matches) return;
      const source = document.activeElement && document.activeElement.getBoundingClientRect();
      if (!source) return;
      const target = entry.getBoundingClientRect();
      const tx = target.width ? target.left + target.width / 2 : innerWidth - 45, ty = target.height ? target.top : innerHeight - 75;
      for (let i = 0; i < 8; i++) {
        const dot = document.createElement('span'); dot.className = 'voyage-spark';
        dot.style.left = `${source.left + source.width / 2}px`; dot.style.top = `${source.top + source.height / 2}px`;
        dot.style.setProperty('--dx', `${tx - source.left - source.width / 2 + (i - 4) * 5}px`); dot.style.setProperty('--dy', `${ty - source.top - source.height / 2 + (i % 3 - 1) * 12}px`);
        dot.style.animationDelay = `${i * 35}ms`; document.body.append(dot); dot.addEventListener('animationend', () => dot.remove(), { once: true });
      }
    }
    const lines = [
      ['omnis ut est igitur per se natura duabus\nconstitit in rebus; nam corpora sunt et inane …', 'omnis ut est igitur per se natura duabus\nconstitit in rebus; nam corpora sunt et inane …', 'Lucretius · De rerum natura, I.419–420'],
      ['星光需要时间，思想也一样。', 'Starlight takes time; so does thought.'],
      ['在星与星之间，留一点空白给疑问。', 'Between the stars, leave a little room for questions.'],
      ['每一条航线，都始于一次凝望。', 'Every course begins with a moment of attention.']
    ];
    let hideTimer;
    function showQuote() {
      if (!document.body.classList.contains('quiet')) return;
      const line = lines[quoteIndex++ % lines.length]; quote.replaceChildren(document.createTextNode(line[zh() ? 0 : 1])); if (line[2]) { const cite = document.createElement('cite'); cite.textContent = line[2]; quote.append(cite); } quote.classList.add('visible');
      clearTimeout(hideTimer); hideTimer = setTimeout(() => quote.classList.remove('visible'), 8000);
    }
    new MutationObserver(() => { if (mastImage) mastImage.tabIndex = document.body.classList.contains('reading') || document.body.classList.contains('quiet') ? -1 : 0; if (document.body.classList.contains('quiet')) { close(); showQuote(); } else { clearTimeout(hideTimer); quote.classList.remove('visible'); } }).observe(document.body, { attributes: true, attributeFilter: ['class'] });
    setInterval(showQuote, 30000);
    render();
    if (mastImage) mastImage.setAttribute('aria-label', txt('打开卷首语','Open the bookplate'));
    return {
      visit(th) { if (th && byId.has(th.id)) { visited.add(th.id); save('atlas-voyage-visited', visited); } },
      refresh() { render(); if (mastImage) mastImage.setAttribute('aria-label', txt('打开卷首语','Open the bookplate')); if (cover.open) renderCover(); },
      toggleFavorite(th) { if (!th || !byId.has(th.id)) return false; if (favorites.has(th.id)) favorites.delete(th.id); else { favorites.add(th.id); sparkle(); } save('atlas-voyage-favorites', favorites); render(); return favorites.has(th.id); },
      isFavorite(th) { return !!th && favorites.has(th.id); }
    };
  };
})();
