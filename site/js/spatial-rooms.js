// Rooms for the spatial atlas. All dates and declarations come from the supplied catalogue.
window.SpatialRooms = (() => {
  'use strict';
  const escape = Atlas.escape;
  const decade = t => Number.isInteger(t.referenceYear) ? Math.floor(t.referenceYear / 10) * 10 : null;
  const shelfEntries = (stars, dir) => stars.filter(t => String(t.dir) === String(dir));
  const key = id => 'atlas.spatial-room.note.' + id;
  function readNote(id) {
    const state = window.AtlasAtomicStorage?.read(key(id));
    return state && !state.error && !state.legacyChanged ? state.value || '' : '';
  }
  function open(theory, {data, scene, lang, select, openJournal, room:initialRoom} = {}) {
    const stars = data.theories, directions = data.directions;
    const byId = new Map(stars.map(t => [t.id, t]));
    let selected = byId.get(typeof theory === 'string' ? theory : theory?.id) || null;
    let room = initialRoom || 'observatory', era = selected && decade(selected) !== null ? String(decade(selected)) : 'all';
    let shelf = selected?.dir ?? stars[0]?.dir;
    const unsaved = new Map(), sessions = new Map();
    function session(id) {
      if (!sessions.has(id)) {
        const state = window.AtlasAtomicStorage.read(key(id));
        sessions.set(id, {state, writing:false, problem:state.error || (state.legacyChanged ? 'legacy-changed' : ''), revision:0});
      }
      return sessions.get(id);
    }
    async function saveNote(id, text) {
      const item=session(id);
      unsaved.set(id,text);
      item.revision++;
      if (item.writing || item.problem) return;
      item.writing=true;
      while (!item.problem && unsaved.has(id)) {
        const revision=item.revision, value=unsaved.get(id);
        const result=await window.AtlasAtomicStorage.write(key(id),item.state,value);
        if (result.status !== 'saved') { item.problem=result.status; break; }
        item.state=result.state;
        if (item.revision===revision) unsaved.delete(id);
      }
      item.writing=false;
      if (selected?.id===id && room==='desk') {
        const status=dialog.querySelector('.sr-save');
        if (status) status.textContent=item.problem ? tr('保存失败或手记已在别处更改，请复制当前内容。','Could not save or the note changed elsewhere. Copy your current text.') : tr('已保存','Saved');
      }
    }
    const tr = Atlas.translator(() => lang);
    const dialog = document.createElement('dialog');
    dialog.className = 'sr-dialog';
    dialog.setAttribute('aria-label', tr('观象室','Observatory rooms'));
    document.body.append(dialog);
    function close() { if (unsaved.size && !confirm(tr('有未保存的手记，关闭将丢失这些修改。仍要关闭吗？','Unsaved notes will be lost on closing. Close anyway?'))) return false; if (dialog.open) dialog.close(); else dialog.remove(); return true; }
    dialog.addEventListener('cancel', event => { if (unsaved.size && !confirm(tr('有未保存的手记，关闭将丢失这些修改。仍要关闭吗？','Unsaved notes will be lost on closing. Close anyway?'))) event.preventDefault(); });
    dialog.addEventListener('close', () => dialog.remove());
    function focusStar(id,pid) {
      const theory=byId.get(id);
      if (!theory)return;
      const target=theory.propositions?.find(p=>!p.retired && p.id===pid);
      if (close()) select?.(target?.id || id);
    }
    const displayName = t => spatialTitle(t,lang);
    function title(t) { return escape(t.id) + ' <span>·</span> ' + escape(displayName(t)); }
    function directionName(id) {
      const d = directions.find(x => String(x.n) === String(id));
      return d ? tr(d.zh || d.en, d.en || d.zh) : String(id ?? '');
    }
    function list(items) {
      return items.length ? items.map(t => `<button class="sr-leaf" data-read="${escape(t.id)}"><span>${escape(t.referenceYear ?? '—')}</span><strong>${title(t)}</strong><i>↗</i></button>`).join('') : `<p class="sr-empty">${tr('这一页暂无条目。','No entries on this page.')}</p>`;
    }
    function observatory() {
      return `<div class="sr-hero"><div class="sr-hero-copy"><p class="sr-kicker">ATLAS COELESTIS · OBSERVATORIUM</p><h2>${tr('星光下的观象室','The Observatory')}</h2><p>${tr('沿着星光，走进书页、年代与自己的思索。','Follow the light into books, eras, and your own observations.')}</p></div></div>
        <div class="sr-portals"><button data-room="almanac"><b>Ⅰ</b><strong>${tr('星河年鉴','The Almanac')}</strong><span>${tr('转动刻度，浏览文献的年代','Turn the dial through publication years')} →</span></button><button data-room="library"><b>Ⅱ</b><strong>${tr('藏书室','The Library')}</strong><span>${tr('从书架走进真实的 Lean 声明','Open a shelf of Lean declarations')} →</span></button><button data-room="desk"><b>Ⅲ</b><strong>${tr('私人书桌','The Private Desk')}</strong><span>${tr('为一颗星留下手记','Leave a note for a star')} →</span></button></div>`;
    }
    function almanac() {
      const eras = [...new Set(stars.map(decade).filter(n => n !== null))].sort((a,b)=>a-b);
      const rows = stars.filter(t => era === 'all' || (era === 'undated' ? decade(t) === null : decade(t) === Number(era))).sort((a,b)=>(a.referenceYear ?? Infinity)-(b.referenceYear ?? Infinity) || a.id.localeCompare(b.id));
      return `<div class="sr-room-head"><p class="sr-kicker">CHRONOLOGIA · Ⅰ</p><h2>${tr('星河年鉴','The Almanac')}</h2><p>${tr('按所引文献中最早的出版年排列；这不是理论首创时间，也不是收入本图谱的日期。没有已核对出版年的条目列为未纪年。','Ordered by the earliest cited publication year; this is neither a date of discovery nor admission to the atlas. Entries without a checked reference year are undated.')}</p></div>
        <div class="sr-almanac"><div class="sr-dial"><div class="sr-dial-mark"><button data-step="-1" aria-label="${tr('上一档','Previous era')}">‹</button>✧<button data-step="1" aria-label="${tr('下一档','Next era')}">›</button></div><label for="sr-era">${tr('选择年代','Choose an era')}</label><select id="sr-era" data-era><option value="all">${tr('全部年代','All eras')}</option>${eras.map(y=>`<option value="${y}" ${era===String(y)?'selected':''}>${y}–${y+9}</option>`).join('')}<option value="undated" ${era==='undated'?'selected':''}>${tr('未纪年','Undated')}</option></select><small>${tr('文献出版年','Publication year')}</small></div><div class="sr-scroll"><div class="sr-list-title">${tr('年鉴目录','Leaves of the almanac')} <span>${rows.length}</span></div>${list(rows)}</div></div>`;
    }
    function library() {
      const dirs = [...new Set(stars.map(t=>t.dir))];
      const entries = shelfEntries(stars,shelf);
      const c = selected && typeof concordance !== 'undefined' ? concordance[selected.id] : null;
      const props = (selected?.propositions || []).filter(p=>!p.retired && p.lean);
      const source = (selected?.sources || []).find(s=>s.text || s.sha256);
      const at=entries.indexOf(selected);
      const turn=(offset,label)=>entries[at+offset] ? `<button data-read="${escape(entries[at+offset].id)}">${label}</button>` : '';
      return `<div class="sr-room-head"><p class="sr-kicker">BIBLIOTHECA · Ⅱ</p><h2>${tr('藏书室','The Library')}</h2><p>${tr('选择书架和条目，翻开目录中的真实声明。点击声明或公式，返回对应星辰。','Choose a shelf and a catalogue entry. Select a declaration or formula to return to its star.')}</p></div>
        <div class="sr-library"><aside class="sr-shelves"><label for="sr-shelf">${tr('书架','Shelf')}</label><select id="sr-shelf" data-shelf>${dirs.map(d=>`<option value="${escape(d)}" ${String(d)===String(shelf)?'selected':''}>${escape(directionName(d))}</option>`).join('')}</select><div class="sr-books">${entries.map(t=>`<button data-read="${escape(t.id)}" ${t.id===selected?.id?'aria-current="true"':''}><span>${escape(t.id)}</span>${escape(displayName(t))}</button>`).join('')}</div></aside><article class="sr-manuscript">${at>=0?`<div class="sr-turn">${turn(-1,tr('‹ 上一卷','‹ Previous'))}<span>${at+1} / ${entries.length}</span>${turn(1,tr('下一卷 ›','Next ›'))}</div>`:''}${selected ? `<p class="sr-kicker">${escape(selected.id)} · MANUSCRIPTUM</p><h3 tabindex="-1">${escape(displayName(selected))}</h3>${c ? `<button class="sr-formula" data-star="${escape(selected.id)}" title="${escape(tr('返回此星','Return to this star'))}">${escape(c.math.replace(/@[^ ]+/g,''))} <span>✦</span></button><p>${escape(c.gloss?.[tr(0,1)] || '')}</p><small>${escape(c.lib)} · ${escape(c.name)}</small>` : ''}<h4>${tr('Lean 声明','Lean declarations')}</h4>${props.length ? props.map(p=>`<button class="sr-declaration" data-pid="${escape(p.id)}" data-star="${escape(selected.id)}"><span>${escape(p.id)}</span><code>${escape(p.lean)}</code> ↗</button>`).join('') : `<p class="sr-empty">${tr('此条目没有列出的声明。','No declarations are listed for this entry.')}</p>`}${source ? `<details data-lean><summary>${tr('阅读 Lean 源文','Read Lean source')}</summary><pre>${escape(source.text)}</pre></details>` : ''}</article>` : `<p class="sr-empty">${tr('从书架选择一本手稿。','Choose a manuscript from the shelf.')}</p></article>`}</div>`;
    }
    function desk() {
      if (selected) session(selected.id);
      const shared=selected && window.ReadingNotesBridge?.annotation(selected.id);
      const preview=shared ? `<details><summary>${tr('阅读批注','Reading annotation')}</summary><p style="white-space:pre-wrap">${escape(shared)}</p></details>` : '';
      return `<div class="sr-room-head"><p class="sr-kicker">SCRIPTORIUM · Ⅲ</p><h2>${tr('私人书桌','The Private Desk')}</h2><p>${tr('手记仅保存在此浏览器中，按条目分别保存。','Notes are stored in this browser, separately for each entry.')}</p></div><div class="sr-desk"><div class="sr-note"><label for="sr-note-star">${tr('手记所属星辰','Star for this note')}</label><select id="sr-note-star" data-note-star><option value="">${tr('选择一颗星','Choose a star')}</option>${stars.map(t=>`<option value="${escape(t.id)}" ${t.id===selected?.id?'selected':''}>${escape(t.id+' · '+t.name)}</option>`).join('')}</select>${preview}${openJournal ? `<button class="sr-return" data-journal>${tr('打开研究手记与批注','Open research journal and annotations')} ↗</button><p>${tr('二维批注和三维手记分别保存。可以在批注页对读、追加三维手记。','The journal and spatial notes are saved separately. Compare them and append your spatial note in the annotation editor.')}</p>` : ''}${selected ? `<label for="sr-note-text">${tr('你的手记','Your notes')}</label><textarea id="sr-note-text" data-note spellcheck="true" placeholder="${tr('在这里写下你的想法……','Write your thoughts here…')}">${escape(unsaved.has(selected.id) ? unsaved.get(selected.id) : readNote(selected.id))}</textarea><p class="sr-save" aria-live="polite">${unsaved.has(selected.id) ? tr('尚未保存，请在关闭前复制手记','Unsaved. Copy your note before closing.') : sessions.get(selected.id)?.problem ? tr('无法安全读取或保存，请检查其他页面。','Cannot safely read or save. Check other open pages.') : tr('输入时自动保存','Saved as you write')}</p><button class="sr-return" data-star="${escape(selected.id)}">✦ ${tr('返回这颗星','Return to this star')}</button>` : `<p class="sr-empty">${tr('选一颗星，开始书写。','Choose a star to begin writing.')}</p>`}</div></div>`;
    }
    function render() {
      dialog.innerHTML = `<div class="sr-frame"><header class="sr-bar"><button class="sr-brand" data-room="observatory">✦ <span>ATLAS COELESTIS</span></button><nav aria-label="${tr('房间','Rooms')}"><button data-room="almanac" ${room==='almanac'?'aria-current="page"':''}>${tr('年鉴','Almanac')}</button><button data-room="library" ${room==='library'?'aria-current="page"':''}>${tr('藏书室','Library')}</button><button data-room="desk" ${room==='desk'?'aria-current="page"':''}>${tr('书桌','Desk')}</button></nav><button class="sr-close" data-close aria-label="${tr('返回星图','Return to star chart')}">×</button></header><main class="sr-content sr-${room}">${room==='observatory'?observatory():room==='almanac'?almanac():room==='library'?library():desk()}</main><footer>✧ &nbsp; ${tr('观象 · 阅读 · 思索','OBSERVE · READ · REFLECT')} &nbsp; ✧</footer></div>`;
      const source = selected?.sources?.find(s=>s.text || s.sha256);
      if (room !== 'library' || !source?.sha256) return;
      const details = dialog.querySelector('[data-lean]');
      const pre = details.querySelector('pre');
      details.ontoggle = async () => {
        if (!details.open) return;
        pre.textContent = tr('载入源码…','Loading source…');
        try {
          pre.textContent = await leanSourceText(source,tr);
          details.ontoggle = null;
        } catch (error) {
          pre.textContent = tr('无法加载源码 · ','Source unavailable · ') + error.message;
        }
      };
    }
    dialog.addEventListener('click', event => {
      const b = event.target.closest('button'); if (!b || !dialog.contains(b)) return;
      if (b.hasAttribute('data-journal')) { if (close()) openJournal?.(selected?.id); }
      else if (b.hasAttribute('data-close')) close();
      else if (b.dataset.step) {
        const dial=dialog.querySelector('[data-era]');
        const index=(dial.selectedIndex + Number(b.dataset.step) + dial.length) % dial.length;
        era=dial.options[index].value;
        render();
        dialog.querySelector(`[data-step="${b.dataset.step}"]`).focus({preventScroll:true});
      }
      else if (b.dataset.room) { room=b.dataset.room; render(); }
      else if (b.dataset.star) focusStar(b.dataset.star,b.dataset.pid);
      else if (b.dataset.read) { selected=byId.get(b.dataset.read); shelf=selected?.dir; room='library'; render(); dialog.querySelector('.sr-manuscript h3')?.focus?.({preventScroll:true}); }
    });
    dialog.addEventListener('change', event => {
      if (event.target.matches('[data-era]')) { era=event.target.value; render(); }
      else if (event.target.matches('[data-shelf]')) { shelf=event.target.value; selected=null; render(); }
      else if (event.target.matches('[data-note-star]')) { selected=byId.get(event.target.value) || null; render(); }
    });
    dialog.addEventListener('input', event => {
      if (event.target.matches('[data-note]') && selected) {
        saveNote(selected.id,event.target.value);
        dialog.querySelector('.sr-save').textContent=tr('正在保存…','Saving…');
      }
    });
    render();
    if (typeof dialog.showModal === 'function') dialog.showModal(); else dialog.setAttribute('open','');
    return {close};
  }
  return {open, decade, shelfEntries, readNote};
})();
