// Proof coverage, contribution and file identity are separate claims.
const originLabels = {
  direct: ['本项目直接证明','Direct proof in this project'],
  derived: ['基于已有结果推导','Derived from existing results'],
  wrapper: ['本库封装上游证明','Local wrapper of an upstream proof'],
  'prior-project': ['沿用早期项目证明','Proof from an earlier project'],
  unknown: ['本库证明，贡献类型待核','Local proof, contribution unclassified'],
  unchanged: ['原样收录','Unchanged copy'],
  modified: ['含本地修改','Locally modified'],
  unverified: ['与上游差异待核','Comparison pending'],
  external: ['仅链接上游，未收录源码','Upstream only, no local copy']
};
function leanSources(th,zh,esc) {
  const text=(cn,en)=>zh?cn:en;
  const label=key=>originLabels[key][zh?0:1];
  const link=(url,title)=>`<a href="${esc(url)}" target="_blank" rel="noopener">${esc(title)} ↗</a>`;
  return th.sources.map((s,i)=>{
    const local=!s.url, directory=s.url?.includes('/tree/');
    const state=local?(th.status==="stated"?text('本库陈述','Local statement'):label(th.contribution||'unknown')):label(s.state);
    const url=`source.html?id=${encodeURIComponent(th.id)}&lang=${zh?'zh':'en'}${i?'&source='+i:''}${s.line?'#L'+s.line:''}`;
    const read=directory?text('站内浏览目录','Browse local files'):text('站内读完整 Lean','Read full Lean here');
    const upstream=directory?text('上游目录','Upstream directory'):text('上游原文','Upstream source');
    return `<div class="lean-source"><b>${esc(state)}</b>
      <small>${esc(s.name)}${directory&&s.count?' · '+s.count+' .lean':''}</small>
      ${local&&th.by?`<small>${esc(th.by)}</small>`:''}
      ${local||s.path?link(url,read):''} ${s.url?link(s.url,upstream):''}</div>`;
  }).join('');
}
