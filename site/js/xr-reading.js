// A small, controller-readable index. Editorial companions stay separate from Lean declarations.
const XRReading = (() => {
  function pages(theory, byId, lang, show, visit, initialProp, section) {
    const tr = Atlas.translator(() => lang);
    const leaves = [];
    let start = -1;
    for (const p of theory.propositions || []) {
      if (p.retired) continue;
      if (p.id === initialProp) start=leaves.length;
      leaves.push({propositionId:p.id,title:tr(OrbitData.titles?.[p.id] || p.name,p.name),status:p.id + (p.kind === 'statement' ? tr(' · 仅陈述',' · Statement only') : ''),summary:p.lean});
      for (const [line,title,kind,description] of OrbitData.companions[p.id] || []) {
        leaves.push({propositionId:p.id,title,status:p.id + ' · ' + tr('编辑选例 · ','Editorial · ') + tr(...kind) + ' · L' + line,summary:tr(...description)});
      }
    }
    for (const id of theory.depends || []) {
      const prior = byId.get(id);
      if (prior) leaves.push({title:spatialTitle(prior,lang),status:tr('目录前置理论','Catalogue prerequisite') + ' · ' + id,
        summary:prior.name,visit:() => visit({id})});
    }
    return home => {
      const menu = [];
      if (leaves.length) menu.push({label:tr('命题与前置','Propositions & links')+' · '+leaves.length,run:() => turn(0)});
      if (typeof SpatialRooms !== 'undefined') {
        const stars = [...byId.values()];
        function browse(list, index, caption) {
          const t = list[index];
          const actions = [{label:tr('返回','Back'),run:() => turn(-1)}];
          if (index > 0) actions.unshift({label:'‹',run:() => browse(list,index-1,caption)});
          if (t.id !== theory.id) actions.push({label:tr('查看','Visit'),run:() => visit(t)});
          if (index+1 < list.length) actions.push({label:'›',run:() => browse(list,index+1,caption)});
          show({...home,title:spatialTitle(t,lang),status:caption+' · '+(index+1)+' / '+list.length,
            summary:t.id+' · '+tr('所引文献出版年','Cited publication year')+' '+(t.referenceYear ?? '—'),actions});
        }
        menu.push({section:'almanac',label:tr('年鉴','Almanac'),run:() => {
          const dated = stars.filter(t => Number.isInteger(t.referenceYear)).sort((a,b)=>a.referenceYear-b.referenceYear);
          if (dated.length) browse(dated,Math.max(0,dated.indexOf(theory)),tr('星河年鉴','Almanac'));
          else show({...home,summary:tr('暂无纪年','No dated entries'),actions:menu});
        }});
        menu.push({section:'library',label:tr('书架','Shelf'),run:() => {
          const shelf = SpatialRooms.shelfEntries(stars,theory.dir);
          browse(shelf,shelf.indexOf(theory),tr('同方向书架','Same direction'));
        }});
        menu.push({section:'desk',label:tr('手记','Note'),run:() => show({...home,status:tr('私人手记 · 本机节选','Private note · local excerpt'),
          summary:SpatialRooms.readNote(theory.id) || globalThis.ReadingNotesBridge?.annotation(theory.id) || tr('在桌面观象台的私人书桌写下手记。','Write at the private desk in the desktop Observatory.'),actions:menu})});
      }
      if (!menu.length) return show(home);
      function turn(i) {
        const leaf = leaves[i];
        const actions = [{label:tr('返回','Back'),run:() => turn(-1)}];
        if (i > 0) actions.unshift({label:'‹',run:() => turn(i-1)});
        if (leaf?.visit) actions.push({label:tr('查看','Visit'),run:leaf.visit});
        if (i+1 < leaves.length) actions.push({label:'›',run:() => turn(i+1)});
        show(leaf ? {...home,...leaf,status:(i+1)+' / '+leaves.length+'   '+leaf.status,actions}
          : {...home,actions:menu});
      }
      const entry=section && menu.find(item=>item.section===section);
      if(entry)entry.run(); else turn(start);
    };
  }
  return {pages};
})();
