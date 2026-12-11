# Star map prototype

A first, catalogue-only sky. Each catalogue direction is one constellation; each theory is one star.
Browse by field, search by name or identifier, or zoom in to reveal constellation names. The crescent in `moon.png` is a local copy of `docs/assets/atlas-coelestis-lean.png` for standalone hosting.

```bash
python3.11 scripts/export_sky.py                                 # catalog/*.toml + ROADMAP.md -> site/sky.json
python3 -m http.server 8731 --directory site                  # then open http://localhost:8731
```

## Data contract (`sky.json`)

The map reads `sky.json`. Export and deploy the companion `formalchem.gz` alongside it. Only the source reader loads that archive, on demand. It includes the vendored Lean files and attribution notices. See [proof provenance and releases](../docs/provenance.md).

- `phases[]`: `id` (1–4), `en`, `zh`, `range` = [first, last] direction number.
- `directions[]` (55): `n`, `en`, `zh`, `scope`, `phase`, `charted` (has a catalogue),
  `fields` (one or more of Chemistry, Physics, Materials), `topics` (searchable English and Chinese subtopics),
  `namespace` (Lean namespace or null), `catalog` (path, only when charted).
- `theories[]`: `id`, `name`, `dir` (direction number), `who`, `year` (drafts unless `ref` is set),
  `setting`, `status` (todo | stated | proved | imported | imported-partial | imported-statement),
  `depends` and optional `generalizes`, `approximates`, `equivalent` (theory ids), `from` (a list of `FormalChem:<id>` or `lean_dft:<Module>` sources), `note`, `ref` (verified references as one display string, built from `catalog/refs/*.bib`, or null).

  `sources` lists complete local modules with a declaration line or pinned upstream URLs.
  The local reader in `source.html` opens at the first listed declaration and offers a .lean download.
  Upstream file and directory links use the revisions in [import notes](../docs/imports.md).
  A source link alone does not establish proof coverage. When updating a pin, check the module paths and directory list in the exporter.

`depends` and the other links are curated catalogue relations, not dependencies extracted from Lean
(their meaning is in `scripts/graph.py`). A later Lean export should add its edges as a separate
field so the two kinds stay distinguishable.

`python3 scripts/graph.py export OUT` writes the same knowledge graph in node-link form for graph
tools: theory and source nodes, and links with `rel` in depends | generalizes | approximates |
equivalent | formalized_in.

## Reading the chart

See [scale and zoom conventions](../docs/visual-identity.md#interactive-sky--交互星图) for sector widths, label thresholds and the proposed proof view.

- Chemistry, Physics and Materials science share one sky. Directions with two fields straddle their common boundary. Those with three sit near the pole. Each direction appears once on the map and in every relevant menu.
- Star glyph by status (local declaration including wrappers / upstream / partial or statement / to formalize), so status
  does not rely on colour alone.
- Constellation lines are a minimum spanning tree over star positions, drawn only as the figure;
  catalogue dependencies appear as dashed lines when a star is selected.
- Uncharted directions are dotted outlines.


The [roadmap](../ROADMAP.md) supplies the shared direction numbers and bilingual topics. The exporter defaults to the field of the roadmap phase for other directions. Keep the table separators intact when editing. Topic selection shows the bilingual term within its parent direction. Counts refer to the parent catalogue. Cross-listing never adds stars.


## Viewing the plate

Drag the graduated rim to rotate the sky. Drag inside to pan, scroll or pinch to zoom, and choose Whole sky to restore the original orientation and scale.

沿刻度外圈拖动旋转星盘，拖动盘内平移，滚轮或双指缩放。点击「全图」恢复初始朝向与比例。

Use ✧ beside the zoom controls to hide the navigation. Press Escape or use ↩ to restore it.
At close range, stars display catalogue IDs. Select one to highlight its catalogue neighbours.
Pale blue dashes lead from prerequisites to the selected star. Gold dashes lead to theories that build on it. Follow a link in the reading panel and use the back button to retrace your path. Previous and next follow catalogue order within the constellation.

浅蓝虚线从前置理论汇入选中的星，金色虚线通往以它为基础的理论。点开详情中的链接可以沿分支阅读，返回键沿原路回溯。上一颗和下一颗按同一星座内的目录顺序切换。

The background in `nebula.png` and the dust lane in `galactic-dust.png` are decorative.


## The folio and the compass · 手稿与指南针

Select a star to open the vellum leaf. Cover closes the book, and pressing the leather cover opens it again. The ribbon saves a favorite. On small screens ⤢ expands the sheet. The three annotated plates in `folio.js` (QM-02, QM-04, EM-02) include MathML and excerpts from the named Lean files. These are static editorial selections. Check them against the source if the proofs change.

点星翻阅手稿，按「封面」合书，再点皮面开卷。红色书签可收藏，手机上按 ⤢ 展开书页。QM-02、QM-04 和 EM-02 三页附有公式与证明节选。节选来自各页注明的 Lean 文件，源文件更新后需要重新核对。

The branch key reflects the relations recorded for each theory. Expand one neighbour with + or a whole layer with the toolbar. In the compass menu, paths traverse recorded relations in either direction. They need not be proof chains. Favorites and reading history stay in browser local storage. The personal constellation connects stars in the order saved.

书页列出目录已有的关系。按「＋」可展开一颗关联星，也可整层展开。指南针中的寻径沿目录关系双向搜索，路径不保证是推导链。收藏和阅读记录保存在浏览器本地，个人星座按收藏顺序连线。静观模式可暂停自转，并遵循系统的减少动态效果设置。

Pinyon Script and Ma Shan Zheng are bundled from Fontsource under the licenses in [fonts](fonts/). The leather and vellum textures are decorative.
