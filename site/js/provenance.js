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
// What one source of an entry is: the proof's contribution for a local file, the file state upstream.
function originLabel(th,s,tr) {
  if (th.status==='port-pending') return Atlas.statusLabel(th.status,tr);
  if (s.draft || th.status==='proof-written') return Atlas.statusLabel('proof-written',tr);
  if (!s.url && th.status==='stated') return Atlas.statusLabel(th.status,tr);
  if (!s.url) {
    const kind=tr(...originLabels[th.contribution||'unknown']);
    return th.by ? kind+' · '+tr('证明者为 ','Proved by ')+th.by : kind;
  }
  return importCredit(s.name,s.fixed_by,s.state,tr);
}
function importCredit(source,model,state,tr) {
  const library=source.split(':')[0];
  const imported=tr('导入自 ','Imported from ')+library;
  if (model && model!=='unknown')
    return tr('导入自 '+library+'，由 '+model+' 修正','Imported from '+library+' and fixed by '+model);
  if (model==='unknown' || state==='modified')
    return imported+tr(' · 含本地修改，修正者待核',' · Locally modified, fixer unknown');
  return !state || state==='external' ? imported : imported+' · '+tr(...originLabels[state]);
}
// Keep proof credit, machine evidence and human review independent.
function proofEvidence(th, source, tr) {
  if (th.status!=='proved' || source.url || source.draft) return '';
  const esc=Atlas.escape, v=th.sandbox;
  const machine=v ? `<details><summary lang="en">✓ Linux Sandbox Verified · ${esc(v.bundle.slice(0,12))}</summary>
    <div>Lake Comparator · ${esc(v.toolchain)} · ${esc(v.checkedAt.slice(0,10))} UTC</div>
    <div>${tr('仅以下声明在此冻结版本中通过验证。','Only these declarations were verified in this frozen bundle.')}</div>
    ${v.declarations.map(name=>`<code>${esc(name)}</code>`).join('')}
    <code>Bundle SHA-256 · ${esc(v.bundle)}</code>
    <code>Receipt SHA-256 · ${esc(v.receipt)}</code></details>`
    : tr('暂无匹配的验证记录','No matching verification record');
  return `<div class="proof-evidence">
    <div>${tr('机器验证','Machine verification')} · ${machine}</div>
    <div>${tr('人工科学审核','Human scientific review')} · ${esc(th.reviewed || tr('待审核','Pending'))}</div>
  </div>`;
}
function leanSources(th,zh) {
  const text=Atlas.translator(()=>zh?'zh':'en'), esc=Atlas.escape;
  const link=(url,title)=>`<a href="${esc(url)}" target="_blank" rel="noopener">${esc(title)} ↗</a>`;
  return th.sources.map((s,i)=>{
    const local=!s.url, directory=s.url?.includes('/tree/');
    const state=originLabel(th,s,text);
    const url=`source.html?id=${encodeURIComponent(th.id)}&lang=${zh?'zh':'en'}${i?'&source='+i:''}${s.line?'#L'+s.line:''}`;
    const read=directory?text('站内浏览目录','Browse local files'):text('站内读完整 Lean','Read full Lean here');
    const upstream=directory?text('上游目录','Upstream directory'):text('上游原文','Upstream source');
    return `<div class="lean-source"><b>${esc(state)}</b>${proofEvidence(th,s,text)}
      <small>${esc(s.name)}${s.declaration?' · '+esc(s.declaration):''}${directory&&s.count?' · '+s.count+' .lean':''}</small>
      ${local||s.path?link(url,read):''} ${s.url?link(s.url,upstream):''}</div>`;
  }).join('');
}

// The statement of the Lean declaration starting at lines[index], within its indented block (at most 48
// lines): up to `:= by` or a line-final `:=`, else the first ` :=` (a bare ` :=` can sit inside the
// statement: `let x := …`, `(n := n)`). A `def` keeps its body. null when there is no `:=`.
function leanStatement(lines,index) {
  const block=lines.slice(index,index+48);
  const stop=block.findIndex((row,k)=>k>0&&(!row.trim()||/^\S/.test(row)));
  const text=block.slice(0,stop<0?undefined:stop).join('\n');
  const end=text.search(/\s:=(?=\s*by\b|[ \t]*$)/m), cut=end>=0?end:text.indexOf(' :=');
  if (cut<0) return null;
  return /^def\s/.test(lines[index])?text:text.slice(0,cut).trimEnd();
}
async function fetchSource(path) {
  const response=await fetch(path);
  if (!response.ok) throw new Error(path+' · HTTP '+response.status);
  return response;
}
// A JSON data file, gunzipped when it is gzip; loaded once, and a failed request can be retried.
function readingData(file) {
  let request;
  return ()=>request??=fetchSource(file).then(async response=>{
    if (!file.endsWith('.gz')) return response.json();
    const bytes=new Uint8Array(await response.arrayBuffer());
    if (bytes[0]!==31) return JSON.parse(new TextDecoder().decode(bytes));
    return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).json();
  }).catch(error=>{request=null; throw error;});
}
// Both readers use the same pinned archive.
const formalChemArchive=readingData('formalchem.gz');
async function formalChem(source,tr) {
  const archive=await formalChemArchive();
  if (!archive.commit || !source.url.includes('/'+archive.commit+'/'))
    throw new Error(tr('星表与 FormalChem 版本不一致','Catalogue and FormalChem revisions differ'));
  return archive;
}
