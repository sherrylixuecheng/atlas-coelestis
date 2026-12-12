// Companion to the atlas. The questions and notation are editorial, never Lean statements.
window.Library = (() => {
  'use strict';
  const esc = Atlas.escape;
  const plates = {
    1: ['⟨ψ, Hψ⟩', '一束光落下，怎样从量子态读出能量的期望值？', 'How do we read the expected energy from a quantum state?'],
    2: ['a†ᵢ aⱼ', '若粒子数也可改变，如何记下一次跃迁？', 'How can we describe a transition when particle number itself can change?'],
    3: ['FC = SCε', '一个电子眼中的其余电子，能否化作一片平均场？', 'What does one electron see in the average field of the others?'],
    4: ['Ψ = ∑ᵢ cᵢ Φᵢ', '叠起一页页电子组态，离精确的波函数还有多远？', 'How close does a superposition of configurations bring us to the exact state?'],
    5: ['E[ρ]', '只留下电子密度，还能知道多少基态的故事？', 'What can the density alone tell us about the ground state?'],
    6: ['ρᴬ = Trᴮ ρ', '若只看世界的一角，怎样留下环境的痕迹？', 'What traces of the environment remain when we keep only a fragment?'],
    7: ['{γᵃ, γᵇ} = 2gᵃᵇ I', '当速度逼近光速，电子的方程如何改写？', 'How does the equation of an electron change near the speed of light?'],
    8: ['δ⟨A⟩', '轻轻扰动一个分子，怎样从回应里读出它的性质？', 'What can a faint perturbation reveal about a molecule?'],
    9: ['Eₙ − E₀', '吸收一束光之后，分子会踏上哪一张势能面？', 'Which energy surface will a molecule follow after absorbing light?'],
    10: ['U†U = I', '时间向前，量子态如何守住总概率？', 'How is probability preserved as a quantum state evolves?'],
    11: ['φᴬ ± φᴮ', '同一对原子轨道，怎样写出成键与反键两种组合？', 'How can the same two orbitals form bonding and antibonding pairs?'],
    12: ['−C₆ / R⁶', '两个中性原子相隔很远，何以仍有微弱的吸引？', 'Why do two neutral atoms still attract each other at a distance?'],
    13: ['χ(g) = tr D(g)', '把分子转过一个角度，哪些性质仍旧如初？', 'What remains unchanged when a molecule is turned?'],
    14: ['|E| − |V| + 1', '在连通的分子图中，有多少个独立的环？', 'How many independent rings can we read from a connected molecular graph?'],
    15: ['Z = ∑ᵢ exp(−βEᵢ)', '无数微观状态，如何汇成一个热力学量？', 'How do microscopic states add up to a thermodynamic quantity?'],
    16: ['d𝐜/dt = S𝐯', '在交织的反应网络里，哪些总量始终守恒？', 'Which totals survive every reaction in a network?'],
    17: ['k = A exp(−Eₐ/RT)', '温度稍升，反应的时钟会快多少？', 'How much faster does a reaction run when warmed?'],
    18: ['G = H − TS', '当温度与压强固定，哪一种变化更有利？', 'At fixed temperature and pressure, which changes are favoured?'],
    19: ['Eₙ = ℏω(n + ½)', '一根看不见的弹簧，如何在光谱上留下刻痕？', 'How does an invisible spring leave lines in a spectrum?'],
    20: ['(q, p) ↦ (q′, p′)', '轨迹穿过相空间，怎样看一小团初态的演化？', 'How does a cloud of initial states move through phase space?'],
    21: ['m · kg · s · mol', '一次称量与一串数字之间，单位扮演什么角色？', 'What binds a measurement to its number and unit?'],
    22: ['η = E − Eeq', '电极偏离平衡时，电流怎样回应？', 'How does current respond as an electrode leaves equilibrium?'],
    23: ['θ = KP / (1 + KP)', '当表面的空位越来越少，多少分子还能停留？', 'As vacant sites disappear, how many molecules can still bind?'],
    24: ['I₀ / I = 1 + Kₛᵥ[Q]', '一束荧光渐渐暗去，怎样读出猝灭的线索？', 'What can fading fluorescence tell us about quenching?'],
    25: ['∑ᵢ zᵢ cᵢ = 0', '一滴溶液里，正负电荷如何取得平衡？', 'How do the charges in a drop of solution balance?'],
    26: ['HOMO · LUMO', '两分子相遇，哪些轨道先参与反应？', 'Which orbitals come into play as two molecules meet?'],
    27: ['²S₁/₂　·　³P₂', '电子的角动量怎样合写成一个谱项符号？', 'How do angular momenta combine in an atomic term symbol?'],
    28: ['S𝐯 = 0', '通量不停流动，浓度何以保持不变？', 'How can concentrations stay constant while fluxes flow?'],
    29: ['N(t) = N₀ exp(−λt)', '古老样本里，哪些原子还记得时间？', 'Which atoms in an ancient sample still keep time?'],
    30: ['E · pH', '水的酸碱度改变，哪一种物种占据优势？', 'Which species prevails as the acidity of water changes?'],
    31: ['τ = V / Q', '稳定流动时，液体在容器里的平均停留时间有多长？', 'What is the mean residence time in a vessel with steady flow?'],
    32: ['T² ∝ a³', '从行星的一圈轨迹，怎样读出一年的长度？', 'How is the length of a year written into a planetary orbit?'],
    33: ['n₁ sin θ₁ = n₂ sin θ₂', '一道光穿过水面，为什么改变了方向？', 'Why does a ray bend as it enters water?'],
    34: ['c²Δt² − |Δ𝐱|²', '不同的时钟与尺子，怎样认出同一段时空间隔？', 'Which interval do observers with different clocks and rulers agree on?'],
    35: ['G = Ric − ½ R g', '时空的几何如何约束物质的运动？', 'How does the geometry of spacetime constrain matter?'],
    36: ['ΔA ΔB ≥ |⟨[A,B]⟩| / 2', '一对观测量能同时有多确定？', 'How sharp can two observables be at once?'],
    37: ['[φ(x), φ(y)]', '光都来不及抵达的两处，场的观测如何相容？', 'How are field measurements related at spacelike separation?'],
    38: ['F ↦ U F U⁻¹', '换一套局域标架，场强如何变换？', 'How does a field strength transform under a change of local frame?'],
    39: ['t½ = ln 2 / λ', '一群原子核里，还剩一半要等多久？', 'How long until half a population of nuclei remains?'],
    40: ['Eₙ = −Z² Ry / n²', '氢的谱线为何向一个极限聚拢？', 'Why do hydrogen lines crowd towards a limit?'],
    41: ['m = tanh(β(Jm + h))', '微小的自旋，怎样在低温下形成共同的方向？', 'How can tiny spins choose a common direction in the cold?'],
    42: ['⟨Δx²⟩ = 2Dt', '沿一条直线漫步，粒子会离起点多远？', 'How far does a diffusing particle wander along a line?'],
    43: ['𝐒ᵢ · 𝐒ⱼ', '两个自旋的相互作用，如何延展为磁性？', 'How does the interaction of two spins grow into magnetism?'],
    44: ['p + ρv²/2 + ρgh', '顺着一条流线，压强与速度怎样彼此消长？', 'How do pressure and speed trade places along a streamline?'],
    45: ['J ∝ V^(3/2) / d²', '当带电粒子汇聚，电场如何限制流过的电流？', 'How does accumulated charge limit an electric current?'],
    46: ['S(ρ) = −tr(ρ log ρ)', '一个混合态中，有多少不确定性？', 'How much uncertainty is held in a mixed state?'],
    47: ['θ(ξ)', '从恒星中心向外，密度怎样渐渐变小？', 'How does density fall away from the heart of a star?'],
    48: ['2d sin θ = nλ', '让光照进晶体，哪些方向会亮起来？', 'Which directions light up when waves enter a crystal?'],
    49: ['ψₖ(r) = exp(ik·r) uₖ(r)', '在重复的晶格中，电子波如何延伸？', 'How does an electron wave cross a repeating lattice?'],
    50: ['σ = nq²D / kT', '离子的漫步，如何成为可测量的电导？', 'How does the wandering of ions become measurable conductivity?'],
    51: ['Δμ = 2γΩ / r', '同一种物质，颗粒的大小为何影响溶解度？', 'Why can grains of the same substance differ in solubility?'],
    52: ['σᵢⱼ = Cᵢⱼₖₗ εₖₗ', '晶体的对称性会留下多少个独立的弹性常数？', 'How many elastic constants survive crystal symmetry?'],
    53: ['Xₙ = 1 / (1 − p)', '一个个单体相连，分子链能长到哪里？', 'How long can a chain grow as monomers join?'],
    54: ['(ε − 1) / (ε + 2)', '微观的极化，怎样改变一块材料对光的回应？', 'How does microscopic polarization shape a material’s response to light?'],
    55: ['X = 1 − exp(−Vₑ)', '新相从一点点晶核长起，何时能覆盖半片视野？', 'As nuclei grow, when will the new phase fill half the field?']
  };

  // Each station poses an editorial question. Only catalogue edges get arrows.
  const voyages = [
    ['从原子到物质', 'From Atoms to Matter', [
      ['AM-02','从氢的分立能级出发。若再添一个原子核，电子的家在哪里？','Begin with the discrete levels of hydrogen. Add a second nucleus. Where can the electron live?'],
      ['CB-01','把两处原子轨道相加或相减，比较同一个电子的两种归宿。','Add and subtract orbitals on two centres. Compare the two homes of a single electron.'],
      ['CB-02','第二个电子到来，氢分子的图画里多了交换的线索。','A second electron enters. Look for the role of exchange in the hydrogen molecule.'],
      ['IM-03','把中性分子拉开，留意仍未消失的色散吸引。','Pull neutral molecules apart and watch for the lingering attraction of dispersion.']
    ]],
    ['能量的最低处','In Search of the Ground State',[
      ['QM-01','从一次测量开始。能量的期望值如何随量子态而改变？','Start with a measurement. How does the expected energy vary with the state?'],
      ['QM-02','在试探态之间寻找最低处，留意什么使它成为上界。','Seek the lowest trial energy. What makes it an upper bound?'],
      ['MF-02','现在只在行列式之间寻找驻点。驻点一定是最低点吗？','Restrict the search to determinants. Must every stationary point be a minimum?'],
      ['DF-04','先固定密度，再在给出该密度的状态之间寻找最低能量。','Fix the density first. Which states yield that density at the lowest internal energy?']
    ]],
    ['对称性的语言','The Language of Symmetry',[
      ['SS-02','试着将一个周期晶格旋转五分之一圈，拼合处发生了什么？','Turn a periodic lattice through a fifth of a circle. Where do the pieces fail to meet?'],
      ['SY-01','把所有使形状复原的点操作收在一起，读出一个群。','Gather the point operations that restore a shape and read them as a group.'],
      ['SY-02','用特征标比较两种表示，正交性告诉我们什么？','Compare representations through their characters. What does orthogonality tell us?'],
      ['SY-03','用投影算符挑出一个对称性分量，看看还剩下什么。','Select a symmetry component with a projection operator. What remains?']
    ]],
    ['从混沌到秩序','From Disorder to Order',[
      ['SM-01','让每个微观状态在配分函数里占一席之地。','Give each microstate its weight in the partition function.'],
      ['CP-02','翻转所有自旋。没有外场时，有限系统会偏爱哪个方向？','Reverse every spin. At zero field, which sign does a finite system prefer?'],
      ['CP-03','沿二维晶格的畴壁行走，考察低温下自发磁化的条件。','Trace a domain wall on the square lattice. Under what conditions can magnetization persist in the cold?']
    ]],
    ['晶体的秘密','The Secret of Crystals',[
      ['SS-01','从一片衍射斑点，倒推晶格间距。','Read the spacing of lattice planes from a pattern of diffracted light.'],
      ['SS-02','回到实空间，寻找与平移周期共存的旋转。','Return to real space. Which rotations can coexist with periodic translations?'],
      ['SY-01','把晶体的旋转与镜面对称整理成点群。','Arrange the rotations and reflections of a crystal into its point group.'],
      ['EA-02','轻轻挤压一块晶体，点群还会约束它的形变。','Gently compress the crystal. How does its point group constrain elasticity?']
    ]]
  ];

  let api, tr, book, guide, mode, dir, route = 0, stop = 0, noteId, active = false;
  const storage = 'atlas-observationes-v1';
  let notes = new Map(), trail = [], volatile = false;
  const number = n => String(n).padStart(2, '0');
  const label = s => esc(s.id + ' · ' + s.name);
  const name = d => esc(d[api.lang()]);
  function init(context) {
    api = context;
    tr = api.tr;
    try {
      const data = JSON.parse(localStorage.getItem(storage) || '{}');
      if (Array.isArray(data.notes)) notes = new Map(data.notes.filter(row =>
        Array.isArray(row) && typeof row[0] === 'string' && typeof row[1]?.text === 'string'));
      if (Array.isArray(data.trail)) trail = data.trail.filter(id => api.byId.has(id)).slice(-100);
    } catch { volatile = true; }
    book = document.createElement('dialog');
    book.className = 'lib-book';
    book.setAttribute('aria-labelledby', 'lib-title');
    guide = document.createElement('aside');
    guide.className = 'lib-guide';
    guide.hidden = true;
    document.body.append(book,guide);
    book.addEventListener('keydown', e => e.stopPropagation());
    book.onclick = e => {
      const b = e.target.closest('button');
      if (!b) return;
      const item = b.dataset;
      if (b.hasAttribute('data-close')) book.close();
      if (item.dir) { dir = api.dirs.find(d => d.n === +item.dir); render('[data-index]'); }
      if (item.star || item.locate) {
        book.close();
        if (item.star) api.select(api.byId.get(item.star));
        else api.selectDir(dir);
      }
      if (item.stop) travel(+item.stop);
      if (item.note) { noteId = item.note; render('textarea'); }
      if (item.export) download();
      if (item.favorite) {
        const star = api.byId.get(noteId);
        const saved = api.voyage.toggleFavorite(star);
        if (api.selected() === star) {
          const ribbon = document.getElementById('favorite');
          if (ribbon) {
            ribbon.textContent = saved ? '★' : '☆';
            ribbon.setAttribute('aria-pressed',String(saved));
            ribbon.title = saved ? tr('取消收藏','Remove favorite') : tr('收藏','Save star');
            ribbon.setAttribute('aria-label',ribbon.title);
          }
        }
        render('[data-favorite]');
      }
    };
    guide.onclick = e => {
      const b = e.target.closest('button');
      if (!b) return;
      if (b.hasAttribute('data-exit')) { active = false; showGuide(); }
      else if (b.dataset.step) travel(stop + +b.dataset.step);
      else open('tours');
    };
  }
  function save() {
    if (volatile) return;
    try { localStorage.setItem(storage, JSON.stringify({notes:[...notes],trail})); }
    catch { volatile = true; }
  }
  function visit(star) {
    if (!api) return;
    if (trail.at(-1) !== star.id) { trail.push(star.id); trail = trail.slice(-100); save(); }
    if (active && stationList()[stop]?.[0] !== star.id) { active = false; showGuide(); }
  }
  function open(key) {
    mode = key;
    dir = api.dirs.find(d => d.n === api.selected()?.dir) || api.selectedDir() || dir || api.dirs[0];
    noteId = api.selected()?.id || noteId || trail.at(-1) || api.stars[0]?.id;
    render();
    if (!book.open) book.showModal();
  }
  function render(focus) {
    const [latin,title] = {
      plates:['Uranometria',tr('星座图鉴','Constellation plates')],
      tours:['Itineraria',tr('星间旅程','Guided voyages')],
      notes:['Observationes',tr('私人观测手记','Observation journal')]
    }[mode];
    book.innerHTML = `<header><span>${latin}</span><h2 id="lib-title">${title}</h2>
      <button data-close aria-label="${tr('关闭','Close')}">×</button></header>
      <div class="lib-sheet">${mode==='plates' ? platePage() : mode==='tours' ? tourPage() : journal()}</div>`;
    const index = book.querySelector('[data-index]');
    index.onchange = () => {
      if (mode === 'plates') dir = api.dirs[index.value];
      else if (mode === 'tours') { route = +index.value; stop = 0; active = false; showGuide(); }
      else noteId = index.value;
      render('[data-index]');
    };
    if (mode === 'notes') {
      const text = book.querySelector('textarea'), question = book.querySelector('[data-question]');
      const update = () => {
        const entry = { text:text.value, question:question.checked };
        if (entry.text.trim() || entry.question) notes.set(noteId,entry);
        else notes.delete(noteId);
        save();
        book.dispatchEvent(new CustomEvent('journal-change',{detail:noteId}));
        book.querySelector('output').textContent = saveStatus();
        book.querySelector('[data-journal]').innerHTML = notesList();
      };
      text.oninput = question.onchange = update;
    }
    book.querySelector('.lib-sheet').scrollTop = 0;
    if (focus) book.querySelector(focus)?.focus();
  }
  function picker(items,selected,aria) {
    return `<select data-index aria-label="${aria}">${items.map(([val,title]) =>
      `<option value="${esc(val)}"${val===selected?' selected':''}>${title}</option>`).join('')}</select>`;
  }
  function platePage() {
    const [formula,zh,en] = plates[dir.n] || ['',dir.zh,dir.en];
    const statuses = new Map(), linked = new Set();
    for (const s of dir.stars) {
      statuses.set(s.status, (statuses.get(s.status)||0)+1);
      for (const {id} of api.neighbours.get(s.id)) {
        const n=api.byId.get(id).dir;
        if (n!==dir.n) linked.add(n);
      }
    }
    const idx = api.dirs.indexOf(dir);
    const turn = delta => api.dirs[(idx+delta+api.dirs.length)%api.dirs.length].n;
    return `<section class="lib-plate"><div class="lib-row">
      <button data-dir="${turn(-1)}" aria-label="${tr('前一幅','Previous plate')}">‹</button>
      ${picker(api.dirs.map((d,i)=>[i,number(d.n)+' · '+name(d)]),idx,tr('选择星座','Choose constellation'))}
      <button data-dir="${turn(1)}" aria-label="${tr('后一幅','Next plate')}">›</button></div>
      <figure>${atlasPlates.svg(dir.n)}<figcaption>Tab. ${number(dir.n)}</figcaption></figure>
      <h3>${name(dir)}</h3><p>${tr(zh,en)}</p>
      <p class="lib-math">${esc(formula)}</p><small>${tr('题签仅作示意，假设见各篇。','Illustrative notation. See the entries for assumptions.')}</small>
      <button data-locate="1">✧ ${tr('星图定位','Locate on chart')}</button></section>
      <section><h3>${tr('本座诸星','Stars in this plate')} · ${dir.stars.length}</h3>
      <p class="lib-summary">${[...statuses].map(([k,n])=>esc(Atlas.statusLabel(k,tr))+' '+n).join(' · ')}</p>
      <div class="lib-list">${dir.stars.map(s=>`<button data-star="${esc(s.id)}">${label(s)}<small>${esc(Atlas.statusLabel(s.status,tr))}${s.depends.length ? ' · '+tr('前置 ','Requires ')+esc(s.depends.join(', ')) : ''}</small></button>`).join('')}</div>
      ${linked.size?`<h4>${tr('目录关联星座','Linked constellations')}</h4>${api.dirs.filter(d=>linked.has(d.n)).map(d=>`<button data-dir="${d.n}">${name(d)}</button>`).join('')}`:''}</section>`;
  }
  function stationList() { return voyages[route][2].filter(([id])=>api.byId.has(id)); }
  function tourPage() {
    const list = stationList(), star = api.byId.get(list[0]?.[0]);
    return `<section class="lib-plate">${picker(voyages.map(([z,e],i)=>[i,number(i+1)+' · '+tr(z,e)]),route,tr('选择航线','Choose a voyage'))}
      <figure>${star?atlasPlates.svg(star.dir):''}<figcaption>Iter ${number(route+1)}</figcaption></figure>
      <h3>${tr(...voyages[route])}</h3><p>${tr('按故事顺序阅读。箭头只标记目录中直接记录的前置关系。','Read in narrative order. Arrows mark direct prerequisites recorded in the catalogue.')}</p>
      ${list.length?`<button data-stop="${stop}">✧ ${stop ? tr('从此站继续','Resume here') : tr('启程','Depart')}</button>`:''}</section>
      <section><h3>${tr('沿途手稿','Manuscripts en route')}</h3><div class="lib-list">${list.map(([id,z,e],i)=>{
        const s=api.byId.get(id), previous=list[i-1]?.[0];
        const edge=s.depends.includes(previous)?previous+' → '+id:api.byId.get(previous)?.depends.includes(id)?id+' → '+previous:'';
        return `<button data-stop="${i}">${i?`<small>${esc(edge || tr('叙事转场','Narrative transition'))}</small>`:''}<b>${number(i+1)}</b> ${label(s)}<span>${tr(z,e)}</span></button>`;
      }).join('')}</div></section>`;
  }
  function travel(i) {
    const target=stationList()[i];
    if (!target) return;
    stop=i; active=true;
    book.close();
    api.select(api.byId.get(target[0]));
    showGuide();
    guide.querySelector('[data-resume]').focus({preventScroll:true});
  }
  function showGuide() {
    guide.hidden=!active;
    if (!active) return;
    const list=stationList(), [id,z,e]=list[stop];
    guide.setAttribute('aria-label',tr('星间旅程','Guided voyages'));
    guide.innerHTML=`<div class="lib-row">
      <button data-step="-1" ${stop?'':'disabled'} aria-label="${tr('上一站','Previous stop')}">←</button>
      <button data-resume>${tr(...voyages[route])} · ${stop+1}/${list.length}</button>
      ${stop+1<list.length?`<button data-step="1" aria-label="${tr('下一站','Next stop')}">→</button>`:`<button data-exit>${tr('完成','Finish')}</button>`}
      <button data-exit aria-label="${tr('结束漫游','End voyage')}">×</button></div><p aria-live="polite">${esc(id)} · ${tr(z,e)}</p>`;
  }
  function notesList() {
    return [...notes].reverse().map(([id,n])=>`<button data-note="${esc(id)}"${api.byId.has(id)?'':' disabled'}>${n.question?'? ':''}${esc(id)} <small>${esc(n.text.slice(0,56))}</small></button>`).join('') || tr('此页待你落笔。','This page awaits your pen.');
  }
  function saveStatus() {
    return volatile ? tr('无法本地保存，请先导出。','Storage unavailable. Export before leaving.') : tr('手记与最近 100 次阅读仅存于此浏览器。','Notes and the last 100 visits stay in this browser.');
  }
  function journal() {
    const entry = notes.get(noteId), star=api.byId.get(noteId);
    const saved=api.voyage.isFavorite(star);
    return `<section>${picker(api.stars.map(s=>[s.id,label(s)]),noteId,tr('批注对象','Annotate a star'))}
      <h3>${label(star)}</h3>
      <textarea aria-label="${tr('手记','Notes')}" placeholder="${tr('在页边写下你的思索……','A thought in the margin…')}">${esc(entry?.text)}</textarea>
      <div class="lib-row"><label><input type="checkbox" data-question ${entry?.question?'checked':''}> ${tr('存疑待查','Open question')}</label>
      <button data-favorite="1" aria-pressed="${saved}">${saved?'★ '+tr('已收藏','Saved'):'☆ '+tr('收藏','Save star')}</button>
      <button data-star="${esc(noteId)}">${tr('读手稿','Read folio')}</button></div>
      <output>${saveStatus()}</output><button data-export="1">${tr('导出全部手记','Export journal')} ↓ Markdown</button></section>
      <section><h3>${tr('页边批注','Marginalia')}</h3><div class="lib-list" data-journal>${notesList()}</div>
      <h4>${tr('阅读足迹 · 最近在前','Reading trail · latest first')}</h4>
      ${[...trail].reverse().map(id=>`<button data-note="${esc(id)}">${esc(id)}</button>`).join(' ') || tr('尚未翻阅手稿。','No manuscripts visited yet.')}</section>`;
  }
  function download() {
    const lines=['# Atlas Coelestis · Observationes',''];
    for(const [id,n] of notes) {
      lines.push('## '+id+' · '+(api.byId.get(id)?.name||''),'');
      if(n.question) lines.push('- [ ] '+tr('存疑待查','Open question'),'');
      lines.push(n.text,'');
    }
    lines.push('## '+tr('阅读足迹 · 按阅读顺序','Reading trail · chronological'),'',trail.join(' → '),'');
    Atlas.download('Atlas-Observationes.md',lines.join('\n'),'text/markdown;charset=utf-8');
  }
  function refresh() { if(book?.open) render(); if(active) showGuide(); }
  function endTour() { active = false; if(guide) guide.hidden = true; }
  function journalView(id,onChange) {
    const update=e=>{if(e.detail===id)onChange(notes.get(id));};
    book.addEventListener('journal-change',update);
    return {note:notes.get(id),recent:[...new Set([...trail].reverse())].slice(0,5),
      disconnect:()=>book.removeEventListener('journal-change',update)};
  }
  return {init,open,visit,refresh,endTour,journalView};
})();
