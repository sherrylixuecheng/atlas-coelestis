/* Portable personal archive: this module has no storage or network access. */
(function (root) {
  'use strict';
  const str = value => typeof value === 'string' ? value : '';
  const strings = value => Array.isArray(value) ? value.filter(x => typeof x === 'string') : [];
  const urls = value => (Array.isArray(value) ? value : []).map(x => typeof x === 'string' ? x : x && x.url).filter(x => typeof x === 'string' && /^https?:\/\//i.test(x));
  const uniq = xs => [...new Set(xs)];
  const types = ['depends', 'generalizes', 'equivalent', 'approximates'];
  function build({ records = [], theories = [], harness = [], exportedAt } = {}) {
    const clean = (Array.isArray(records) ? records : []).map(r => ({
      id: str(r.id), kind: str(r.kind), title: str(r.title), text: str(r.text),
      refs: strings(r.refs), updatedAt: str(r.updatedAt)
    }));
    const list = Array.isArray(theories) ? theories : (theories && Array.isArray(theories.theories) ? theories.theories : []);
    const index = new Map();
    for (const t of list) {
      if (!t || typeof t.id !== 'string') continue;
      index.set(t.id, { item: t, proposition: false });
      for (const p of Array.isArray(t.propositions) ? t.propositions : []) {
        if (p && typeof p.id === 'string') index.set(p.id, { item: p, proposition: true });
      }
    }
    const ids = uniq(clean.flatMap(r => r.refs));
    const selected = new Set(ids);
    const references = ids.map(id => {
      const found = index.get(id), t = found && found.item;
      const lean = t ? (typeof t.lean === 'string' ? [t.lean] : strings(t.lean)) : [];
      return { id, name: t ? str(t.name) : '', lean, sources: t ? uniq(urls(found.proposition ? [t.url] : t.sources)) : [] };
    });
    const relations = [];
    for (const from of ids) {
      const found = index.get(from);
      if (!found) continue;
      for (const type of types) {
        // Only explicit proposition dependencies may connect proposition IDs.
        if (found.proposition && type !== 'depends') continue;
        for (const to of uniq(strings(found.item[type]))) {
          if (selected.has(to)) relations.push({ from, to, type });
        }
      }
    }
    return { format: 'personal-knowledge-archive', version: 1, source: 'atlas-coelestis',
      exportedAt: typeof exportedAt === 'string' ? exportedAt : new Date().toISOString(),
      records: clean, references, relations, harness: strings(harness) };
  }
  // Escape HTML and Markdown metacharacters and flatten line breaks so text cannot
  // introduce headings, links, HTML, or fenced blocks in the rendered document.
  function safe(value) {
    return str(value).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
      .replace(/[\r\n\t]+/g, ' ').replace(/([\\`*_{}\[\]()#!|~+\-.])/g, '\\$1');
  }
  function markdown(archive, lang) {
    const zh = lang === 'zh';
    const out = ['# ' + (zh ? '个人知识档案' : 'Personal knowledge archive'), '',
      (zh ? '导出时间：' : 'Exported: ') + safe(archive.exportedAt), '', '## ' + (zh ? '记录' : 'Records')];
    for (const r of archive.records) {
      out.push('', '### ' + safe(r.title || r.id), '', (zh ? '类型：' : 'Kind: ') + safe(r.kind),
        (zh ? '编号：' : 'ID: ') + safe(r.id), (zh ? '更新时间：' : 'Updated: ') + safe(r.updatedAt),
        '', r.text.split(/\r\n?|\n/).map(safe).join('  \n'), '', (zh ? '引用：' : 'References: ') + r.refs.map(safe).join(', '));
    }
    out.push('', '## ' + (zh ? '引用' : 'References'));
    for (const r of archive.references) out.push('', '- ' + safe(r.id) + ' — ' + safe(r.name),
      '  - Lean: ' + r.lean.map(safe).join(', '), '  - ' + (zh ? '来源：' : 'Sources: ') + r.sources.map(safe).join(', '));
    out.push('', '## ' + (zh ? '关系' : 'Relations'));
    for (const r of archive.relations) out.push('- ' + safe(r.from) + ' → ' + safe(r.to) + ' (' + safe(r.type) + ')');
    out.push('', '## ' + (zh ? '偏好' : 'Preferences'));
    for (const h of archive.harness) out.push('- ' + safe(h));
    return out.join('\n') + '\n';
  }
  root.PersonalArchive = { build, markdown };
})(typeof window === 'undefined' ? globalThis : window);
