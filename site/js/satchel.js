/* A local, explicitly selected portable archive. */
(function (root) {
  'use strict';
  const categories = {
    annotation: ['批注', 'Annotations'], spatial: ['空间笔记', 'Spatial notes'],
    trail: ['足迹', 'Trails'], bookmark: ['书签', 'Bookmarks'],
    question: ['问题', 'Questions'], conjecture: ['猜想', 'Conjectures'],
    'failed-proof': ['未完成的证明', 'Failed proofs'], counterexample: ['反例', 'Counterexamples'],
    connection: ['关联', 'Connections'], revision: ['修订', 'Revisions']
  };
  const preferences = [
    ['采用苏格拉底式提问', 'Use Socratic questions'],
    ['主动寻找反例', 'Look for counterexamples'],
    ['区分猜想与已证结论', 'Distinguish conjectures from established results'],
    ['回顾尚未解决的问题', 'Revisit open questions']
  ];
  let dialog;
  function node(tag, className, value) {
    const el = document.createElement(tag);
    if (className) el.className = className;
    if (value != null) el.textContent = value;
    return el;
  }
  function open(options) {
    options = options || {};
    if (dialog) { dialog.close(); dialog.remove(); }
    const zh = options.lang === 'zh';
    const t = (a, b) => zh ? a : b;
    const records = Array.isArray(options.records) ? options.records : [];
    const theories = Array.isArray(options.theories) ? options.theories : [];
    const selected = new Set();
    const selectedPrefs = new Set();
    dialog = node('dialog', 'satchel');
    dialog.setAttribute('aria-labelledby', 'satchel-title');
    const head = node('header', 'satchel__head');
    const title = node('h2', '', '行囊 · The Scholar’s Satchel');
    title.id = 'satchel-title';
    const close = node('button', 'satchel__close', '×');
    close.type = 'button'; close.setAttribute('aria-label', t('关闭', 'Close'));
    close.addEventListener('click', () => dialog.close());
    head.append(title, close);
    const intro = node('p', 'satchel__intro', t('选择要带走的个人记录。所有选项初始均未选中。', 'Choose the personal records to carry with you. Nothing is selected by default.'));
    const body = node('div', 'satchel__body');
    const controls = node('div', 'satchel__controls');
    const categoryLabel = node('label', '', t('按类别选择', 'Select a category'));
    const select = node('select');
    const placeholder = node('option', '', t('选择类别…', 'Choose category…')); placeholder.value = '';
    select.append(placeholder);
    Object.keys(categories).forEach(kind => {
      if (!records.some(r => r.kind === kind)) return;
      const option = node('option', '', categories[kind][zh ? 0 : 1]); option.value = kind; select.append(option);
    });
    categoryLabel.append(select);
    const addCategory = node('button', '', t('选择此类别', 'Select category')); addCategory.type = 'button';
    const clear = node('button', '', t('清除选择', 'Clear selection')); clear.type = 'button';
    controls.append(categoryLabel, addCategory, clear);
    const list = node('div', 'satchel__records');
    const boxes = [];
    records.forEach((record, index) => {
      const label = node('label', 'satchel__record');
      const input = node('input'); input.type = 'checkbox';
      const desc = node('span');
      desc.append(node('strong', '', record.title || record.text.slice(0,70) || record.id || t('未命名', 'Untitled')),
        node('small', '', [categories[record.kind][zh ? 0 : 1], ...record.refs].join(' · ')));
      label.append(input, desc); list.append(label); boxes.push(input);
      input.addEventListener('change', () => { input.checked ? selected.add(index) : selected.delete(index); update(); });
    });
    if (!records.length) list.append(node('p', 'satchel__empty', t('暂无个人记录。', 'No personal records yet.')));
    const pref = node('fieldset', 'satchel__preferences');
    pref.append(node('legend', '', t('可选学习偏好', 'Optional learning preferences')));
    preferences.forEach((p, index) => {
      const label = node('label'); const input = node('input'); input.type = 'checkbox';
      label.append(input, document.createTextNode(p[zh ? 0 : 1])); pref.append(label);
      input.addEventListener('change', () => { input.checked ? selectedPrefs.add(index) : selectedPrefs.delete(index); update(); });
    });
    const review = node('section', 'satchel__review');
    review.append(node('h3', '', t('导出内容预览', 'Review export contents')));
    const count = node('p', 'satchel__count');
    count.setAttribute('aria-live', 'polite');
    const preview = node('pre', 'satchel__preview');
    preview.tabIndex = 0;
    review.append(count, preview);
    const actions = node('footer', 'satchel__actions');
    const json = node('button', '', t('下载 JSON', 'Download JSON')); json.type = 'button';
    const markdown = node('button', '', t('下载 Markdown', 'Download Markdown')); markdown.type = 'button';
    actions.append(json, markdown);
    body.append(controls, list, pref, review, actions); dialog.append(head, intro, body); document.body.append(dialog);
    function archive() {
      return root.PersonalArchive.build({records: records.filter((_, i) => selected.has(i)), theories,
        harness: preferences.filter((_, i) => selectedPrefs.has(i)).map(p => p[zh ? 0 : 1])});
    }
    let snapshot;
    function update() {
      count.textContent = t(`已选 ${selected.size} 条记录，${selectedPrefs.size} 项偏好。`, `${selected.size} records and ${selectedPrefs.size} preferences selected.`);
      if (!selected.size && !selectedPrefs.size) {
        preview.textContent = t('勾选后可在这里核对完整档案。','Select items to review the full archive here.');
        json.disabled = markdown.disabled = true;
        return;
      }
      try { snapshot = archive(); preview.textContent = JSON.stringify(snapshot, null, 2); json.disabled = markdown.disabled = false; }
      catch (err) { preview.textContent = t('无法生成预览：', 'Unable to generate preview: ') + err.message; json.disabled = markdown.disabled = true; }
    }
    addCategory.addEventListener('click', () => { records.forEach((r, i) => { if (r.kind === select.value && select.value) { selected.add(i); boxes[i].checked = true; } }); update(); });
    clear.addEventListener('click', () => { selected.clear(); selectedPrefs.clear(); pref.querySelectorAll('input').forEach(box => { box.checked=false; }); boxes.forEach(box => { box.checked = false; }); update(); });
    function download(content, type, name) {
      const url = URL.createObjectURL(new Blob([content], {type}));
      const link = node('a'); link.href = url; link.download = name; link.click(); setTimeout(() => URL.revokeObjectURL(url), 1000);
    }
    json.addEventListener('click', () => download(JSON.stringify(snapshot, null, 2), 'application/json', 'scholars-satchel.json'));
    markdown.addEventListener('click', () => download(root.PersonalArchive.markdown(snapshot, zh ? 'zh' : 'en'), 'text/markdown', 'scholars-satchel.md'));
    const currentDialog = dialog;
    currentDialog.addEventListener('close', () => { currentDialog.remove(); if (dialog === currentDialog) dialog = null; }, {once: true});
    dialog.addEventListener('keydown', event => event.stopPropagation());
    update(); dialog.showModal();
  }
  root.Satchel = {open};
})(window);
