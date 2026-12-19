// A role describes one use of a work, never the work as a whole.
window.AtlasReferences = (() => {
  const names = {
    original: ['原始理论', 'Original work'],
    proof: ['证明文献', 'Proof'],
    model: ['模型与假设', 'Model'],
    derivation: ['推导与特例', 'Derivation'],
    conjecture: ['猜想与问题', 'Conjecture'],
    background: ['背景资料', 'Background'],
    formalization: ['形式化成果', 'Formalization']
  };
  const esc = Atlas.escape;
  const label = (role, tr) => tr(...(Object.hasOwn(names, role) ? names[role] : ['未分类', 'Unclassified']));
  function details(roles, tr) {
    if (!roles?.length) return '';
    return roles.map(r => `<details class="citation-role">
      <summary>${esc(label(r.role, tr))} ${esc((r.propositions || []).join(' · '))}</summary>
      <cite>${esc(r.locator)}</cite><span>${esc(r.scope)}</span>
    </details>`).join('');
  }
  function render(star, tr) {
    if (!star.references?.some(link => link.roles?.length)) {
      return star.ref ? `<p class="sub">${esc(star.ref)}</p>` : '';
    }
    return `<section class="citation-list"><strong>${tr('文献与依据', 'Sources and scope')}</strong>
      ${star.references.map(link => `<div>${esc(link.citation)}
        ${details(link.roles, tr) || `<small>${label('', tr)}</small>`}</div>`).join('')}
      <small>${tr('展开查看原文位置与适用范围。角色不代表审核通过。', 'Expand for the passage and its scope. Roles do not certify review.')}</small></section>`;
  }
  function matches(paper, role, id) {
    if (!role) return true;
    return (id ? [id] : paper.ids).some(tid => {
      const roles = paper.roles?.[tid] || [];
      return role === 'unclassified' ? !roles.length : roles.some(r => r.role === role);
    });
  }
  return {keys: Object.keys(names), label, render, matches, details};
})();
