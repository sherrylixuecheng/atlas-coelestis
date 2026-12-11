const params=new URLSearchParams(location.search);
const zh=params.get('lang')==='zh';
document.documentElement.lang=zh?'zh':'en';
const pre=document.querySelector('#code');
const info=document.querySelector('aside');
const download=document.querySelector('#download');
const tr=(cn,en)=>zh?cn:en;
function showFile(id,path,text){
  document.title=id+' · '+path;
  document.querySelector('h1').textContent=document.title;
  if(download.hasAttribute('href'))URL.revokeObjectURL(download.href);
  download.href=URL.createObjectURL(new Blob([text],{type:'text/plain;charset=utf-8'}));
  download.download=path.split('/').pop();
  download.textContent=tr('下载 .lean 文件','Download .lean');
  download.hidden=false;
  pre.replaceChildren();
  const lines=text.split('\n');
  const declarations=[];
  // This index is lexical and deliberately makes no claim about Lean name resolution.
  lines.forEach((line,i)=>{
    const m=line.match(/^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([\w\u0080-\uFFFF']+)/u);
    if(m) declarations.push({kind:m[1],name:m[2],line:i+1,signature:line.match(/^\s*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev)\s+[\w\u0080-\uFFFF']+\s*:\s*([^:=]+?)\s*:=/u)?.[1]});
  });
  // Only offer an explicit binder type inside the enclosing declaration.
  // Complex binders, shadowing and inference require Lean tooling.
  for(const [i,d] of declarations.entries()){
    const header=lines.slice(d.line-1,(declarations[i+1]?.line||lines.length+1)-1).join('\n').split(':=')[0];
    d.binders=new Map();
    for(const m of header.matchAll(/[({]([\p{L}\d_′' ]+)\s*:\s*([^(){}\n]+(?:\([^()]*\)[^(){}\n]*)*)[)}]/gu)){
      for(const name of m[1].trim().split(/\s+/))d.binders.set(name,m[2].trim());
    }
  }
  const scoped=new Map(declarations.map(d=>[d.line,d]));
  let scope;
  const unique=new Map();
  for(const d of declarations) unique.set(d.name,unique.has(d.name)?null:d);
  const nav=document.querySelector('#declarations'); nav.replaceChildren();
  const heading=document.createElement('h2'); heading.textContent=tr('本文件声明','Declarations'); nav.append(heading);
  const note=document.createElement('p'); note.textContent=tr('按源码文本定位，并非 Lean 依赖分析。','Source-text navigation; not Lean dependency analysis.'); nav.append(note);
  const list=document.createElement('ul'); nav.append(list);
  for(const d of declarations){const li=document.createElement('li'),a=document.createElement('a');a.href='#L'+d.line;a.textContent=d.name;li.append(a);list.append(li);}
  const keywords=new Set('theorem lemma def abbrev structure class inductive instance namespace end section variable variables open import where by exact have let show from fun if then else match with calc rw simp apply intro refine obtain private protected noncomputable'.split(' '));
  lines.forEach((line,i)=>{
    if(scoped.has(i+1))scope=scoped.get(i+1);
    const row=document.createElement('span'),link=document.createElement('a');
    row.id='L'+(i+1); link.href='#'+row.id; link.className='line-number'; link.textContent=i+1; row.append(link);
    // Highlight plain line comments; tokens never become HTML.
    const comment=line.indexOf('--'); const source=comment<0?line:line.slice(0,comment);
    const token=/[\w\u0080-\uFFFF']+/gu; let last=0,match;
    while((match=token.exec(source))){
      row.append(document.createTextNode(source.slice(last,match.index)));
      const word=match[0], decl=unique.get(word); let node;
      if(decl && decl.line!==i+1 && ['theorem','lemma','def','abbrev'].includes(decl.kind)) {node=document.createElement('a');node.className='lemma-link';node.href='#L'+decl.line;node.title=tr('跳至同文件同名声明（文本匹配）','Same-file declaration (text match)');}
      else {node=document.createElement('span');if(keywords.has(word))node.className='keyword';}
      node.textContent=word; if(decl?.signature) node.title=tr('源码中显式写出的类型：','Explicit type in source: ')+decl.signature;
      if(scope?.binders.has(word)){
        node.title=tr('声明中的同名参数 · ','Same-name parameter · ')+word+' : '+scope.binders.get(word);
        node.classList.add('binder');
      }
      row.append(node);last=match.index+word.length;
    }
    row.append(document.createTextNode(source.slice(last)));
    if(comment>=0){const c=document.createElement('span');c.className='comment';c.textContent=line.slice(comment);row.append(c);}
    if(!line)row.append(document.createTextNode(' ')); pre.append(row);
  });
  const annotationRoot=document.querySelector('#annotation');annotationRoot.replaceChildren();
  const plate=typeof plates==='undefined'?null:plates[id];
  const annotatedName={'QM-02':'rayleigh_ritz','QM-04':'hellmann_feynman','EM-02':'bath_dimension_le_fragment'}[id];
  if(plate && path===plate.file && declarations.some(d=>d.name===annotatedName)){
    // folio.js owns this fixed MathML and gloss; discard its excerpt and all other markup.
    const parsed=new DOMParser().parseFromString(annotation(id,zh,x=>x),'text/html');
    const math=parsed.querySelector('math'),gloss=parsed.querySelector('.gloss');
    const label=document.createElement('h2');label.textContent=tr('公式与源码对照','Formula and source');annotationRoot.append(label);
    const declaration=document.createElement('a');const d=declarations.find(d=>d.name===annotatedName);declaration.href='#L'+d.line;declaration.textContent=annotatedName;annotationRoot.append(declaration);
    if(math)annotationRoot.append(document.importNode(math,true));if(gloss){const p=document.createElement('p');p.textContent=gloss.textContent;annotationRoot.append(p);}
  }

  highlight();
}
  function highlight(){
    pre.querySelector('.current')?.classList.remove('current');
    const row=document.getElementById(location.hash.slice(1));
    if(!row || !pre.contains(row))return;
    row.classList.add('current');
    row.scrollIntoView({block:'center'});
  }
  addEventListener('hashchange',highlight);
async function load(){
  const data=await (await fetch('sky.json')).json();
  const th=data.theories.find(t=>t.id===params.get('id'));
  const s=th.sources[Number(params.get('source')||0)];
  const state=k=>originLabels[k][zh?0:1];
  if(s.text){
    info.textContent=[th.status==='stated'?tr('本库陈述','Local statement'):state(th.contribution||'unknown'),th.by].filter(Boolean).join(' · ');
    return showFile(th.id,s.name,s.text);
  }
  if(!s.path)throw new Error();
  const original=document.createElement('a');
  original.href=s.url;
  original.textContent=tr('上游原文','Upstream source')+' ↗';
  info.append(original);
  const response=await fetch('formalchem.gz');
  const raw=await response.arrayBuffer();
  const stream=new Blob([raw]).stream();
  const archive=await new Response(new Uint8Array(raw)[0]===31?
    stream.pipeThrough(new DecompressionStream('gzip')):stream).json();
  if(!s.url.includes('/'+archive.commit+'/'))throw new Error();
  const files=Object.keys(archive.files).filter(f=>f===s.path||f.startsWith(s.path+'/'));
  const path=params.get('file')||files[0];
  if(!files.includes(path))throw new Error();
  const file=archive.files[path];
  const base='https://github.com/FormalChem/FormalChem/blob/'+archive.commit+'/';
  original.href=base+path+(s.line?'#L'+s.line:'');
  info.prepend('FormalChem · '+state(file.state)+' · '+archive.commit.slice(0,10)+' · ');
  if(files.length>1){
    const menu=document.createElement('select');
    menu.setAttribute('aria-label',tr('目录内的文件','Files in this directory'));
    for(const f of files)menu.add(new Option(f.slice(s.path.length+1)+' — '+state(archive.files[f].state),f,false,f===path));
    menu.onchange=()=>{params.set('file',menu.value);location.href='?'+params;};
    info.append(menu);
  }
  const notices=document.createElement('details'),summary=document.createElement('summary');
  summary.textContent=tr('引用、许可证与移植说明','Citation, licences and porting notes');
  notices.append(summary);
  for(const [name,content] of Object.entries(archive.notices)){
    const block=document.createElement('pre');
    block.textContent=name+'\n'+content;
    notices.append(block);
  }
  info.append(notices);
  showFile(th.id,'vendor/FormalChem/'+path,file.text);
}
load().catch(()=>{pre.textContent=tr('本地源码不可用。请检查导出版本或查看上游原文。','Local source unavailable. Check the export or use the upstream link.');});
