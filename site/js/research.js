// Catalogue relationships and editorial notation are distinct from Lean proof steps.
window.Research = (() => {
  let api, tr, dialog, ranking;
  const esc = Atlas.escape;
  const isOpen = t => !Atlas.covered(t);
  const status = t => esc(Atlas.statusLabel(t.status,tr));
  const title = t => esc(t.id+' · '+t.name);
  const sourceOf = t => t.sources.find(s => s.line && (s.text || s.path));
  const hasFormula = id => api.byId.has(id) && !!(Object.hasOwn(symbols,id) ? sourceOf(api.byId.get(id)) : Notation.source(api.byId.get(id)));
  const read = t => '<button data-read="'+esc(t.id)+'">'+tr('翻阅手稿','Open folio')+' ↗</button>';
  const starLink = id => '<button data-read="'+esc(id)+'" title="'+esc(api.byId.get(id).name)+'">'+esc(id)+'</button>';
  function plate(t){
    if(Notation.source(t))return Notation.plate(t,tr);
    const math=annotation(t.id,api.lang()==='zh');
    // Parentheses around H must not stretch to the height of the adjacent quotient.
    return math.replace(/<mo>([()])<\/mo>/g,'<mo stretchy="false">$1</mo>');
  }
  const sourceList = t => leanSources(t,api.lang()==='zh');
  const empty = () => tr('暂无记录','None recorded');

  // Map the annotated statements checked against the named declaration lines.
  // The keys match MathML tokens. Values identify spans in the original Lean text.
  const symbols = {
    'QI-11': [
      ['S',['CHSH.value p'],'S = E₀₀ + E₀₁ + E₁₀ − E₁₁，与 QI-04 使用同一符号约定。','S = E₀₀ + E₀₁ + E₁₀ − E₁₁, with the same sign convention as QI-04.'],
      ['|',['|QIT.Bell.CHSH.value p|'],'对调一方的结果标签，S 变号，绝对值不变。','Swapping one party’s outcome labels reverses S and preserves its magnitude.'],
      ['≤',['IsQuantum p','2 * Real.sqrt 2'],'概率表 p 必须能由有限维量子态和局域二元测量实现。','The table p must admit a finite-dimensional quantum realization with local binary measurements.']
    ],
    'QI-04': [
      ['S',['CHSH.value p'],'S = E₀₀ + E₀₁ + E₁₀ − E₁₁。每个 E 是两方测量结果乘积的期望值。','S = E₀₀ + E₀₁ + E₁₀ − E₁₁. Each E is the mean product of the two outcomes.'],
      ['|',['|QIT.Bell.CHSH.value p|'],'绝对值同时给出上界和下界。','The absolute value encodes both bounds.'],
      ['≤',['(hp : QIT.Bell.IsLocal p)','≤ 2'],'该界要求概率表 p 是局域确定性策略的有限凸组合。','The bound requires p to be a finite convex combination of deterministic local strategies.']
    ],
    'QM-02': [
      ['H',['(H : Matrix (Fin n) (Fin n) ℂ)','(hH : H.IsHermitian)'],'有限维厄米矩阵，hH 是厄米性假设。','A finite Hermitian matrix, with Hermiticity witnessed by hH.'],
      ['ψ',['(ψ : EuclideanSpace ℂ (Fin n))','(hψ : ψ ≠ 0)'],'非零试探态，无需归一化。','A nonzero trial state. Normalization is not required.'],
      ['λ',['(⨅ i, hH.eigenvalues i)'],'有限非空谱的下确界就是最小本征值。','The infimum of this finite nonempty spectrum is its least eigenvalue.'],
      ['≤',['≤'],'不等式给出基态能量的上界。','The inequality bounds the ground energy from above.'],
      ['Re',['(inner ℂ ψ (H.toEuclideanLin ψ)).re'],'取复内积的实部。','The real part of the complex inner product.'],
      ['‖',['‖ψ‖ ^ 2'],'分母是试探态的范数平方。','The denominator is the squared norm of the trial state.']
    ],
    'QM-04': [
      ['γ',["(γ γ' : ℝ → EuclideanSpace ℂ (Fin n))","(hγ : ∀ lam : ℝ, HasDerivAt γ (γ' lam) lam)",'(hnorm : ∀ lam : ℝ, inner ℂ (γ lam) (γ lam) = 1)'],'γ 是可微的归一化本征态路径，本征方程见 heig。','γ is a differentiable path of normalized eigenstates. See heig for the eigenvalue equation.'],
      ['V',['(H0 V : Matrix (Fin n) (Fin n) ℂ)','(hV : V.IsHermitian)'],'V 是厄米扰动矩阵。','V is the Hermitian perturbation matrix.'],
      ['λ',['∀ lam : ℝ, HasDerivAt E'],'实参数 λ 在声明中记作 lam。','The real parameter λ is written lam.'],
      ['E',['(E : ℝ → ℝ)','(E lam : ℂ) • γ lam'],'E 沿本征态路径给出实本征值。','E gives the real eigenvalue along the path.'],
      ['Re',['(inner ℂ (γ lam) (hermOp V (γ lam))).re'],'扰动在当前态中的期望值取实部。','The real part of the expectation of V in the current state.'],
      ['=',['HasDerivAt E ((inner ℂ (γ lam) (hermOp V (γ lam))).re) lam'],'HasDerivAt 同时给出导数的存在性与数值。','HasDerivAt asserts both existence and the value of the derivative.']
    ]
  };

  async function declaration(t) {
    if(Notation.source(t))return Notation.load(t,tr);
    const s = sourceOf(t);
    const text = s.text ?? (await formalChem(s,tr)).files[s.path]?.text;
    const lines = text?.split('\n');
    const statement = lines && /^theorem\s/.test(lines[s.line-1]) && leanStatement(lines,s.line-1);
    if(statement) return statement;
    throw new Error(tr('未能定位定理声明，请查阅完整源码。','Cannot isolate the declaration. See the full source.'));
  }

  function chooser(label,items,current,change) {
    const select = document.createElement('select');
    select.setAttribute('aria-label',label);
    select.replaceChildren(...items.map(t=>new Option(t.id+' · '+t.name,t.id,false,t===current)));
    select.onchange = () => change(api.byId.get(select.value));
    return select;
  }

  function gemini(body,first,second,view) {
    const pair = [first,second||AtlasSelection.compare(first)];
    Instruments.siblings(dialog,'gemini',()=>pair);
    if(!pair[1]) {body.textContent=empty();return;}
    body.innerHTML = `<div class="rs-pair"></div>
      <nav class="atlas-tabs rs-compare" aria-label="${tr('比较方式','Comparison view')}">
        <button data-compare="gemini" aria-controls="rs-leaves">${tr('并排阅读','Side by side')}</button>
        <button data-compare="genealogy" aria-controls="rs-ancestry">${tr('知识血缘','Genealogy')}</button>
      </nav>
      <section class="rs-common"></section>
      <div id="rs-leaves" class="rs-book"><article></article><article></article></div>
      <div id="rs-ancestry" hidden></div>`;
    const leaves=body.querySelector('.rs-book'),analysis=body.querySelector('#rs-ancestry');
    const modes=body.querySelectorAll('[data-compare]');
    for(const button of modes){
      AtlasGuide.tag(button,button.dataset.compare);
      button.onclick=()=>{view=button.dataset.compare;display();};
    }
    function display(){
      for(const button of modes)button.setAttribute('aria-pressed',String(button.dataset.compare===view));
      leaves.hidden=view!=='gemini';
      analysis.hidden=view!=='genealogy';
      // Reuse both panels across mode changes, including open declarations and the chosen ancestor.
      if(!analysis.hidden&&!analysis.childElementCount)Lineage.genealogy(analysis,pair.map(t=>t.id));
    }
    const menus = pair.map((t,i)=>chooser(i?tr('右页','Right leaf'):tr('左页','Left leaf'),api.stars,t,next=>{
      if(next===pair[1-i])pair[1-i]=pair[i];
      pair[i]=next;
      render();
    }));
    body.querySelector('.rs-pair').append(...menus);
    const pages = body.querySelectorAll('article');
    function render(){
      const [a,b]=pair;
      const common=a.depends.filter(id=>b.depends.includes(id)&&api.byId.has(id));
      const route=api.shortest(a.id,b.id);
      const gaps=route?.filter(id=>isOpen(api.byId.get(id)))||[];
      body.querySelector('.rs-common').innerHTML =
        '<div>'+tr('共同直接前置','Shared direct prerequisites')+'　'+(common.map(starLink).join(' ')||empty())+'</div>'+
        (route?'<div>'+tr('最短目录路径（四类关系均可逆向）','Shortest catalogue path (all four relations, either way)')+'　'+route.map(starLink).join(' · ')+
          ' <button data-route>'+tr('星图寻径','Show on map')+' ↗</button></div>'+
          '<div class="rs-gaps">'+tr('沿途未完整形式化（含端点）','Incomplete on this path, including endpoints')+' · '+gaps.length+'　'+
          gaps.map(id=>starLink(id)+' '+status(api.byId.get(id))).join('　')+'</div>':tr('暂无关联路径','No recorded route'));
      const link=body.querySelector('[data-route]');
      if(link)link.onclick=()=>{dialog.close();api.showPath(a.id,b.id);};
      pair.forEach((t,i)=>{
        menus[i].value=t.id;
        const page=pages[i];
        page.innerHTML='<small>'+esc(t.id)+'　·　'+status(t)+'</small><h3>'+esc(t.name)+'</h3>'+
          '<p>'+esc(api.setting(t.setting))+'</p>'+plate(t)+
          (t.note?'<p>'+esc(t.note)+'</p>':'')+
          '<div>'+tr('直接前置','Direct prerequisites')+'　'+(t.depends.filter(id=>api.byId.has(id)).map(starLink).join(' ')||empty())+'</div>'+
          (hasFormula(t.id)?Notation.link(t,tr,api.lang())+'<details><summary>'+tr('展开 Lean 声明','Read Lean declaration')+'</summary><pre></pre></details>':'')+
          sourceList(t)+read(t);
        Notation.notice(page,t.id);
        const details=page.querySelector('details');
        if(details)details.ontoggle=async()=>{
          if(!details.open)return;
          const pre=details.querySelector('pre');
          pre.textContent=tr('载入中…','Loading…');
          try{pre.textContent=await declaration(t);details.ontoggle=null;}
          catch(error){pre.textContent=error.message;}
        };
      });
      analysis.replaceChildren();
      display();
    }
    render();
  }

  function frontier(body,first){
    // Each reachable open entry contributes once, including across converging branches.
    ranking ??= api.stars.filter(isOpen).map(t=>{
      const pending=[];
      for(const [id,node] of api.walk(t.id,'next')){
        if(node.depth && isOpen(api.byId.get(id)))pending.push(id);
      }
      return {t,pending,direct:pending.filter(id=>api.byId.get(id).depends.includes(t.id)).length};
    }).sort((a,b)=>b.pending.length-a.pending.length || b.direct-a.direct || a.t.id.localeCompare(b.t.id));
    body.innerHTML='<h3>'+tr('暗星探索','Dark stars')+'</h3><p>'+
      tr('暗星标记目录中待形式化的条目。科学上是否仍是开放问题，需要独立的文献证据。','Dark stars mark entries awaiting formalization in the catalogue. A claim that the problem remains open in science requires separate literature evidence.')+'</p>'+
      '<div class="rs-dark-view"></div><p>'+tr('下表按直接或间接依赖该条目、且尚未完整形式化的条目数排序。数量反映目录中记录的关系。',
      'The list ranks entries by distinct unfinished descendants in the catalogue dependency graph.')+'</p>'+
      '<div class="rs-pair"><input type="search" autocomplete="off"><select></select></div>'+
      '<p role="status"></p><div class="rs-ranks"></div><button data-more>'+tr('再看十二项','Show twelve more')+'</button>';
    const search=body.querySelector('input'), filter=body.querySelector('select'), more=body.querySelector('[data-more]');
    search.placeholder=tr('查找编号或理论名','Find by ID or title');
    search.setAttribute('aria-label',search.placeholder);
    filter.setAttribute('aria-label',tr('形式化状态','Formalization status'));
    filter.append(new Option(tr('全部未完成条目','All unfinished entries'),''));
    for(const key of new Set(ranking.map(r=>r.t.status))){
      const label=key==='todo'?tr('暗星 · 待形式化','Dark stars · To be formalized'):Atlas.statusLabel(key,tr);
      filter.append(new Option(label,key));
    }
    const spotlight=body.querySelector('.rs-dark-view');
    function inspect(t, bringIntoView){
      const dependencies=t.depends.map(id=>api.byId.get(id)).filter(Boolean);
      spotlight.innerHTML=`<article class="rs-dark-star" aria-labelledby="rs-dark-title">
        <small>${status(t)} · ${esc(api.setting(t.setting))}</small>
        <h3 id="rs-dark-title" tabindex="-1">${title(t)}</h3>
        <p>${tr('目前可从目录题名、书目与所列前置理论着手核对。','Begin with the catalogue title, references and recorded prerequisites.')}</p>
        <h4>${tr('已知证据','Evidence')}</h4>
        <p>${tr('目录尚未登记本条的 Lean 对应项。上游覆盖情况有待核查。','This entry has no Lean mapping in the catalogue. Upstream coverage is unverified here.')}</p>
        ${t.note?`<p>${esc(t.note)}</p>`:''}
        ${t.ref?`<p class="rs-dark-ref">${esc(t.ref)}</p>`:''}
        <h4>${tr('可以从这里开始','Where to begin')}</h4>
        <p>${tr('先选定一个明确的版本，核对文献中的条件和结论，再检查已有 Lean 声明是否覆盖这个版本。','Choose a precise version, check the assumptions and conclusion against the literature, then check whether an existing Lean declaration covers it.')}</p>
        ${dependencies.length?`<div class="rs-dark-deps">${tr('目录前置','Catalogue prerequisites')} ${dependencies.map(dep=>`<button data-read="${esc(dep.id)}" aria-label="${title(dep)} · ${status(dep)}">${esc(dep.id)} · ${status(dep)}</button>`).join(' ')}</div>`:''}
        ${read(t)}
        </article>`;
      if(bringIntoView)spotlight.querySelector('h3').focus();
    }
    if(first?.status==='todo'){
      filter.value='todo';
      inspect(first,false);
    }
    const rows=body.querySelector('.rs-ranks');
    let matches;
    function update(){
      const q=search.value.trim().toLowerCase();
      matches=ranking.filter(({t})=>(!filter.value||filter.value===t.status)&&(t.id+' '+t.name).toLowerCase().includes(q));
      body.querySelector('[role=status]').textContent=matches.length+tr(' 项 · 未完成后续总数 / 其中直接后续',' entries · Unfinished descendants / direct subset');
      rows.replaceChildren();
      append();
    }
    function append(){
      const start=rows.childElementCount;
      for(const {t,pending,direct} of matches.slice(start,start+12)){
        const row=document.createElement('article');
        row.innerHTML='<div><small>'+esc(t.id)+' · '+status(t)+'</small><h3>'+esc(t.name)+'</h3></div>'+
          '<b>'+pending.length+' / '+direct+'</b><div>'+read(t)+
          (t.status==='todo'?' <button data-inspect>'+tr('查看暗星记录','Inspect dark star')+'</button>':'')+
          (pending.length?' <button data-wave>'+tr('查看全部后续星图','Map all descendants')+' ↗</button>':'')+'</div>'+
          (pending.length?'<details><summary>'+tr('未完成的后续','Unfinished descendants')+'</summary></details>':'');
        const inspectButton=row.querySelector('[data-inspect]');
        if(inspectButton)inspectButton.onclick=()=>inspect(t,true);
        if(pending.length){
          row.querySelector('[data-wave]').onclick=()=>{dialog.close();window.Celestial.open(t,'next');};
          const details=row.querySelector('details');
          details.ontoggle=()=>{if(details.open){details.insertAdjacentHTML('beforeend',pending.map(starLink).join(' '));details.ontoggle=null;}};
        }
        rows.append(row);
      }
      more.hidden=rows.childElementCount>=matches.length;
      if(start)rows.children[start].querySelector('button').focus();
    }
    search.oninput=filter.onchange=update;
    more.onclick=append;
    update();
  }

  function formula(body,first) {
    const items=api.stars.filter(t=>hasFormula(t.id));
    if(!items.length){body.textContent=empty();return;}
    const current=AtlasSelection.pick('formula',items,first);
    Instruments.siblings(dialog,'formula',()=>[api.byId.get(body.querySelector('select').value)]);
    const area=document.createElement('article');
    body.append(chooser(tr('批注条目','Annotated entry'),items,current,render),area);
    render(current,AtlasSelection.notice(current,first));
    async function render(t,notice=''){
      const indexed=Notation.source(t);
      area.innerHTML=(notice?'<p>'+notice+'</p>':'')+'<h3>'+title(t)+'</h3>'+Notation.link(t,tr,api.lang())+plate(t)+
        (indexed?'<small>'+tr('题签选取声明中的一项结论，省略了部分参数。适用条件请见下方声明与原文件的上下文。','The inscription abbreviates a selected conclusion. See the declaration and surrounding file for assumptions.')+'</small>':'')+
        '<p>'+tr('点按公式符号，或用下方按键对照 Lean 声明。','Select a symbol or focus a key below to inspect the Lean declaration.')+'</p>'+
        '<div class="rs-keys"></div><p role="status"></p><pre class="rs-declaration"></pre>'+sourceList(t)+read(t);
      const guideReady=AtlasGuide.formulaRoute(area,t);
      Notation.notice(area,t.id);
      const pre=area.querySelector('.rs-declaration');
      pre.textContent=tr('载入声明…','Loading declaration…');
      let text;
      try{text=await declaration(t);}catch(error){pre.textContent=error.message;return;}
      if(!pre.isConnected)return;
      if(indexed){
        try {Notation.bind(area,t,text,tr);Lexicon.bind(area,t);guideReady?.();}
        catch(error){area.querySelector('[role=status]').textContent=error.message;}
        return;
      }
      const groups=symbols[t.id];
      const tokens=[...area.querySelectorAll('mi, mo')];
      const note=area.querySelector('[role=status]');
      if(groups.some(([symbol,parts])=>!tokens.some(x=>x.textContent===symbol)||parts.some(p=>!text.includes(p)))){
        pre.textContent=text;
        note.textContent=tr('声明或公式已变动，符号批注待复核。','Statement or formula changed. Symbol annotations await review.');
        return;
      }
      const keys=area.querySelector('.rs-keys');
      for(const [symbol,parts,zh,en] of groups){
        const btn=document.createElement('button');
        btn.textContent=({'|':'|S|','λ':t.id==='QM-02'?'λₘᵢₙ':'λ','‖':'‖ψ‖²'})[symbol]||symbol;
        keys.append(btn);
        const select=()=>{
          for(const key of keys.children)key.setAttribute('aria-pressed',String(key===btn));
          for(const x of tokens)x.classList.toggle('rs-active',x.textContent===symbol);
          note.textContent=tr(zh,en);
          const spans=parts.map(p=>[text.indexOf(p),p]).sort((a,b)=>a[0]-b[0]);
          let pos=0;
          pre.replaceChildren();
          for(const [index,part] of spans){
            const mark=document.createElement('mark');
            mark.textContent=part;
            pre.append(text.slice(pos,index),mark);
            pos=index+part.length;
          }
          pre.append(text.slice(pos));
        };
        for(const control of [btn,...tokens.filter(x=>x.textContent===symbol)]){
          control.addEventListener('pointerenter',select);
          control.addEventListener('click',select);
          control.classList.add('rs-token');
        }
        btn.onfocus=select;
      }
      keys.firstChild.click();
      Lexicon.bind(area,t);
    }
  }

  function init(shared){
    api=shared;
    tr=api.tr;
    dialog=document.createElement('dialog');
    dialog.className='research';
    dialog.setAttribute('aria-labelledby','research-title');
    document.body.append(dialog);
    dialog.onclick=e=>{
      const btn=e.target.closest('[data-read]');
      if(btn){dialog.close();api.select(api.byId.get(btn.dataset.read));}
    };
  }
  function open(mode,star,second){
    const view=mode;
    if(mode==='genealogy')mode='gemini';
    const headings={gemini:tr('双星对读','Gemini'),frontier:tr('知识疆界','Terra Incognita'),formula:tr('公式与 Lean','Formula & Lean')};
    const first=star||api.selected()||(mode==='gemini'?AtlasSelection.suggest(mode,t=>t.depends.length):null);
    dialog.lang=api.lang();
    dialog.dataset.mode=mode;
    dialog.innerHTML='<header><span aria-hidden="true">☙　✧　❧</span><h2 id="research-title">'+headings[mode]+'</h2>'+
      '<button data-close aria-label="'+tr('关闭','Close')+'" autofocus>×</button></header><div class="rs-body"></div>';
    dialog.querySelector('header button').onclick=()=>dialog.close();
    if(!dialog.open)dialog.showModal();
    if(mode==='frontier')Instruments.siblings(dialog,mode);
    ({gemini,frontier,formula})[mode](dialog.querySelector('.rs-body'),first,second,view);
  }
  return {init,open,hasFormula};
})();
