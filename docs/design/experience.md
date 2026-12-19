# Atlas Coelestis · Reading experience

[简体中文](experience.zh-CN.md) · English

Three design notes: how readers discover theories, where familiar tools now live, and the spatial (3D and headset) extension.

## Discovery

Atlas invites readers to encounter an established theory as a question before opening its proof. The existing four spaces remain the entrances. The atlas is a database of known theories and formalizations today, with a longer-term ambition to host new proofs and reviewed contributions.

### Design commitments

- An answer is always available on request. Hints unfold deliberately and never award points or ranks.
- A scientific claim, its assumptions, a counterexample and a Lean declaration need explicit, traceable evidence. An unrecorded case remains unknown.
- “Not formalized in Atlas”, “not yet found in the survey”, and “an open research question” are distinct. An unfinished catalogue entry does not establish that a problem is open.
- Personal notes and conjectures stay local by default. Offer export and import, explain that browser storage can be cleared, and do not silently publish them.
- A reader's proposed path is personal reasoning. Catalogue edges and Lean dependencies have distinct meanings and require separate evidence.
- Match the existing manuscript, star chart and study. Support keyboard, screen readers, small screens and reduced motion.

### Four rooms

The star chart can reveal incomplete formalizations and let readers compare their own connections with recorded ones. The almanac can present a historically sourced question before its later resolution. The library holds manuscripts, hints, sources and assumption experiments. The study holds private thoughts, counterexamples, failed proofs and revisions.

### Delivery

**P0 — Unfinished manuscripts and research journal.** Offer Read, Explore and Reconstruct only for carefully authored examples with assumptions, staged hints and an accessible complete answer. Let readers write without accounts. A journal must support multiple entries, explicit categories, revision or retention of earlier thoughts, and portable export/import.

**P1 — Assumptions, uncharted stars and personal paths.** Start with a small curated collection of cases, not an automatic inference engine. Each assumption change needs a documented result or counterexample and its source; otherwise say unknown. An uncharted-star record should explain the known theory, formalization status, evidence and a realistic starting point. A path is a reader's ordered sequence plus reasons; revealing catalogue relations is an optional comparison, not automatic grading.

**P2 — Historical context and Lean practice.** Build historical prompts from reviewed sources with dates and source links. Start Lean practice with curated exercises, a clearly labelled editable proof and links to the complete declaration. Static publication can store and export drafts but cannot verify arbitrary Lean code by itself. A future execution service must pin Lean and Mathlib versions, isolate jobs, limit resources, and return actual compiler diagnostics. Never present an illustrative or unexecuted proof as verified.

**P3 — Socratic companion.** The future companion asks about the reader's argument, makes the relevant assumptions visible, offers progressively more direct hints and allows immediate answers. It must identify uncertainty, separate generated text from checked sources and Lean output, and avoid claiming verification without it. Require an explicit action before sending private notes to any external service. The model, data policy, cost controls and service deployment are future decisions. A static interface alone cannot supply live AI.

### Verification

Check both languages, desktop and narrow layouts, keyboard navigation, empty and unknown states, direct-answer access, source links, local-storage failure and journal export/import. For every worked scientific example, check the actual hypotheses and counterexample independently of the UI. Record what is implemented separately from what remains a proposal.

## Finding a familiar tool

[Chinese README](../../README.zh-CN.md) · [English README](../../README.md) · [Visitor guide](../../site/README.md#guide)

Open the crescent to enter the observatory and type a familiar tool name; press Enter to go straight to it. An exact match takes precedence over words in descriptions. For example, **Genealogy** opens the analysis tab in Gemini and **Quid Si** opens the hypothesis controls in Experimentum. Use the chart search for theories.

### Five changes

| Earlier name | Where to go | What stays with you |
|---|---|---|
| The Stargazer’s Study | The Study ([Chinese screenshot](../assets/study-zh.jpg) · [English screenshot](../assets/study-en.jpg)) | All ten objects are on one desk and can be clicked directly. The text index, recent reading and personal routes are below it. |
| Genealogy | Gemini → Genealogy ([Chinese screenshot](../assets/pair-zh.jpg) · [English screenshot](../assets/pair-en.jpg)) | Both tabs share one pair of theories and one catalogue route. Switch views without losing the selected pair, route or expanded source. |
| Quid Si | Bibliotheca → armillary sphere → Experimentum | Choose a condition and record a prediction or reveal the result directly. Checked cases use fixed inputs, a worked calculation and a link to the Lean statement; back in Experimentum the original model can still be adjusted. |
| Dark stars | Bibliotheca → Terra Incognita, or a folio marked To be formalized | Inspect catalogue status, evidence and starting points. A claim of an open problem needs separate literature evidence. |
| Sands of time | Almanac → Play by year ([Chinese screenshot](../assets/river-zh.jpg) · [English screenshot](../assets/river-en.jpg)) | The chart measures elapsed years. Playback gives each recorded year equal time. |
| Two chronologies, Editions | Almanac → Project history ([Chinese screenshot](../assets/history-zh.jpg) · [English screenshot](../assets/history-en.jpg)) | Compare years and browse editions in one window. Switch tabs without losing the entry or revision. Edition projection and SVG export remain available. |

### A short visit

1. In Gemini, compare `CB-01` with `MF-02`, switch to Genealogy and find their shared prerequisite `QM-02`.
2. Open the `QM-02` folio, set the trial angle to 45° and switch to Quid Si to examine the example without Hermiticity.
3. From the manuscript, enter the Study and use the quill to save a question. Use the globe to open the Almanac and compare the cited sources with the project record.

### Why keep separate views?

| Tools | Distinction |
|---|---|
| Ripples of Thought / Within a proof | Curated dependencies and compiled Lean references answer different questions. |
| Terra Incognita / Open ground | The first shows unfinished downstream theories, the second prerequisite coverage. Neither downstream reach nor prerequisite coverage predicts proof difficulty. |
| Chronos / Two chronologies | Publication dates filter stars; the atlas’s revision history records what was catalogued when. They are different records. |
| Paths / My atlas | The first computes shortest paths; the second is a reading order the reader arranges. A curated reading order may intentionally depart from a shortest path. |

## Theatrum Coeleste

*An immersive atlas of the physical sciences.*

Looking up from the observatory, the constellations point to theories. Walking up to a star, a reader can open a page of the manuscript and follow a line of a formula to the proof it depends on.

**Engineering status**　The 2D, 3D and headset entrances share theory and proposition IDs. Desktop supports exploring tilted orbits, a rotatable proof network and playback of the sky by the publication year of cited sources. The web page and the headset share the 3D room geometry, bookshelves and ray targets. Desktop readers can walk. Seated WebXR uses explicit point-and-select transitions and still awaits validation on a physical device.

### 01 · Scene contract

| Layer | Responsibility | Boundary |
|---|---|---|
| [sky.json](../../site/sky.json) | Theories, sources, propositions and relations exported from the catalogue | IDs are maintained in the catalogue. Coordinates are not written back to the catalogue |
| [Atlas.graph](../../site/js/atlas.js) | Typed theory adjacency lists and paths | Directions and types come from the catalogue |
| [AtlasLayout.compute](../../site/js/layout.js) | Computes star positions, direction centres, constellation outlines and dust on the objects passed in | The same content in the same order gives the same layout. Copy first if the original data must be kept |
| [AtlasSpatial.create](../../site/js/spatial.js) | Builds node and relation snapshots, resolves identities, dispatches actions | No dependency on the DOM, Canvas, mouse or headset |
| [AtlasDesktop3D](../../site/js/desktop-3d.js) | Desktop Canvas prototype: projects nodes and relations, looking around, moving, selecting stars | Does not represent real physical distance, direction or scale |
| [AtlasWebXR](../../site/js/webxr.js) | Detects immersive VR support and requests a WebXR session after a user action | Does not create a renderer or scene |
| [AtlasXRRenderer](../../site/js/xr-renderer.js) | Draws per-eye views and relations with WebGL/XRWebGLLayer, shows controller ray hit points, handles star selection and the dismiss/read actions of the headset card | Receives the session and the scene snapshot; owns no page text or catalogue data. Stars and cards are an experimental presentation |
| [Headset preview page](../../site/xr-preview.html) | Uses controllers to browse catalogue propositions, examples and prerequisite theories, and returns to the 2D folio on exit | Automatic summaries are allowed only from explanations whose ID matches exactly, whose `reviewed` is non-empty and that have both Chinese and English text. Everything else uses only the catalogue and explicitly marked editorial material |
| [2D adapter](../../site/index.html) | Handles the 2D camera, folio, focus and source links | Keeps the behaviour of the main 2D site; does no XR rendering |

The shared snapshot depends on `atlas.js`, `layout.js` and `spatial.js`. Desktop and WebXR previews load their own adapters; device renderers must not rebuild positions or graph edges on every frame. The function below takes parsed catalogue data and a reader. All three callbacks receive a target record in the same format. A renderer can also consume just the snapshot with no callbacks.

```js
function makeScene(data, reader) {
  const {stars, graph} = AtlasLayout.compute(structuredClone(data));
  return AtlasSpatial.create({
    stars, graph,
    select: target => reader.select(target),
    focus: target => reader.focus(target),
    open: target => reader.open(target)
  });
}
```

Once the star map has initialized, the existing instance can be used directly. Avoid rebuilding the layout in per-frame rendering.

```js
const scene = window.atlasScene;
scene.resolve("QM-02.2");
// {theoryId: "QM-02", propositionId: "QM-02.2",
//  lean: "Coelestis.QuantumFoundations.rayleigh_ritz_attained"}
scene.dispatch("focus", "SS-01");
scene.dispatch("open", "QM-02.2");
```

| Member | Contract |
|---|---|
| `nodes` | One `{id,x,y,z,dir,status,mag}` record per theory. In the default snapshot the origin is the chart centre, x points right, y points down, and units are chart layout units. An explicit z (including 0) is kept. If absent, directions are grouped by direction number in groups of 11 onto five layers at −300, −150, 0, 150 and 300. Immersive mode is described below. `mag` is the display level of the 2D catalogue view; device renderers may map it to their own temporary markers. Neither coordinates nor levels carry physical-space meaning |
| `edges` | Unique `{from,to,type}` catalogue triples, keeping the catalogue direction. Types are `depends`, `generalizes`, `approximates` and `equivalent` |
| `resolve(key)` | Exact match on a theory ID, a valid child proposition ID or its registered original Lean declaration name. Returns `{theoryId,propositionId,lean}`; for a theory-level result the last two are `null`. Unknown or ambiguous keys return `null` |
| `dispatch(action,key)` | Returns `true` when a handler is invoked. Returns `false`, without changing the view, for an unknown action, a missing handler or a key that cannot be resolved uniquely |

**2D behaviour**　`focus` only moves the camera and keeps the current reading selection. `select` opens the folio from the current viewpoint. `open` opens the folio and frames the star. When the latter two receive a child proposition, they move focus to the corresponding source link and leave it to the reader to open the source. The link parameter `?lang=zh&star=QM-02.2` follows the same path. Encode key names and values with URLSearchParams when generating links.

**Identity and scope**　Use catalogue IDs for bookmarks. Node coordinates describe the initial chart, independent of pan, drift and camera rotation. Child propositions share the parent star. Only explicit proposition declarations are indexed. Never infer a Lean name from a file path. Rebuild the snapshot when replacing the catalogue or changing the base layout.

#### Targeting and sessions

Desktop and headset call `AtlasSpatial.create({stars, graph, immersive:true})`. The viewpoint is at the origin, in a right-handed coordinate system with +Y up and −Z as the initial facing, in virtual metres. Direction centres are spread over a sphere by the golden angle; each theory gets an angular offset and an initial distance of 2.6–12 m determined by its ID. Dust at 17–40 m is background only and cannot be selected. IDs, proposition resolution and catalogue edges are unchanged. Angular distance, radius and brightness do not measure scientific similarity.

On desktop, panning shows near-far parallax; the wheel and W/S move forward and back, A/D strafe, and Home resets the view. With reduced motion enabled, the slight sideways drift following the mouse is turned off. In the headset the view follows the device pose and never moves automatically. Long relation lines arc around the viewpoint; cards unfold along the direction of the selected star, and controllers use the same plane to detect clicks. Each controller records its own hover target. The picking window half-angle is provisionally 1.25°, and the perpendicular distance from the ray to a star is at most 0.16 m, pending tuning on a physical device. Candidates are ranked by the square of the tangent of the offset angle; if the previous target's score is no more than 1.25 times the minimum and it is still within picking range, it is kept. Aiming directly at the centre of another star switches to it. Selection and hover rings are drawn separately.

The renderer owns one active attachment. A late reference-space response or frame callback from a previous session cannot replace the current view. Concurrent exit requests share one operation. After an exit failure the user can retry. Reading a card navigates only after a successful exit.

The [spatial interface title translations](../../site/js/spatial-titles.js) are loaded only on the two experimental pages. A catalogue title in the matching language takes precedence; otherwise the Chinese translation is looked up by exact match on the English title. New or renamed entries show the English title until translated. These translations are interface drafts and have nothing to do with scientific review or the admission of explanations.

### 02 · Scientific fidelity

- Star distances, constellation outlines and dust serve recognition. Two nearby stars do not mean the propositions are similar, depend on each other or are equally reliable.
- In the catalogue, A `depends` B means A depends on B. Keep this meaning even when the reader explores in the opposite direction.
- The main star field draws only theory edges. The proposition orbit separately reads explicit prerequisite relations between propositions and the direct references of compiled proof terms. References are shown only when the proposition ID, Lean declaration name, theory root and proof snapshot agree. Without a snapshot the gap is left empty.
- For QM-02, for example, the lower bound and the attainability of the lower bound share one theory entry, each with its own ID and source. Being on the same manuscript page does not imply a proof dependency between them.
- Follow the paper, brass and hand-drawn engraving of the [visual design system](visual-design-system.md). Support colour encoding with shapes, direction markers and text, and provide a still reading mode.

### 03 · Spatial reading and acceptance

| Spatial layer | Implementation and limits | Review path |
|---|---|---|
| P0 · Star systems | The [orbit projection](../../site/js/desktop-3d.js) uses world coordinates and independent inclinations. At the theory level, only `generalizes` produces special cases or limits, shown with a blue ring. At the proposition level, editorial examples produce gold planets. Prerequisite relations do not automatically become planets | Locate AN-02.2 and click a planet to check the example. Locate MF-11 and choose the blue-ringed planet to go to MF-02. Repeat with still mode on |
| P1 · Proof space | [Paths and references](../../site/js/proof-space.js) allow traversal in both directions and keep the original edge types and arrows. Route length counts edges. Compiled references require exact matches; catalogue neighbours are paged 18 per page and direct references 35 per page; the graph shows the current range and the total, and the side panel lists the references traceable in the snapshot | Find a route between AN-02.2 and QM-01, then switch to compiled references. Open and return layer by layer, and check a proposition without a snapshot |
| P2 · Time sky | The [chronometer](../../site/js/sky-time.js) shows entries cumulatively by referenceYear and skips long gaps. This year describes only the cited sources | When advancing the year, keep a selection that is still visible; clear it only when going back before its source year. Opening a dialog or moving to the background should pause playback and star-map redrawing. Closing the chronometer restores the full chart |
| P3 · Rooms | The [3D scene](../../site/js/gallery.js) and [desktop walk](../../site/js/gallery-walk.js) bind 48 volumes per shelf. On desktop, drag to turn and use WASD to step; in the headset, select a nameplate to change position. Without WebGL, desktop keeps a flat reading entrance | Go from the observatory to Bibliotheca, switch shelves, take a book and turn its pages. Go to the Study, write a local note and return to the star map. Check the 2D annotation preview, add a 3D note manually and check that the original text is still there. 3D notes use the original key as legacy data and protect new writes with a shared lock and version check. When the headset uses local-floor, eye height is calibrated from the first valid head pose; stereo views, rays and comfort need review on a physical device |

#### Basic interaction checks

| Stage | Current interaction | Acceptance |
|---|---|---|
| P0 · Navigation | Search for theories, propositions and directions; hover preview; fly to the selected star; a compass shows the heading | Select a star in 2D and check `lang` and `star` in the 3D, headset and return links. Before entering the headset the reader can reposition; after starting, the view does not rotate automatically |
| P1 · Propositions | Approach the selected star or open the proposition orbit. Numbered propositions, examples and compiled references are shown separately | The special cases and corollaries of AN-02.2 can be traced to the original file. View direct references layer by layer and return. A statement-only entry must not be shown as a proof |
| P2 · Comfort | Background drift, slight star twinkle, neighbouring lines brightening. Still mode keeps manual navigation. The nocturne opens in a separate tab on demand | Check the system reduced-motion setting and the desktop still toggle. On a physical device, check stereo legibility, controller hits and comfort |
| P3 · Observatory | The Almanac groups entries by the publication year of the earliest cited source, with undated entries listed separately. Shelves are organized by direction. Notes are stored in the local browser by theory ID | Switch years, return from a formula on a page to the selected star, and reopen notes after switching entries. Rooms offer no account sync or multi-user collaboration |

**First prototype acceptance path**　From the standalone headset preview page, enter the seated star map and confirm the ray hit-point feedback. Select a star and check the focus ring and the card shown in the page language; clicking the card body should dismiss it, and clicking "Read" should end the session and open the 2D entry for the same theory. A card shows a summary only when the theory ID matches exactly and the explanation has a non-empty `reviewed` and both `zh` and `en`; without a qualifying record the explanation is omitted. Then select a theory with no Lean source and confirm that the interface does not invent a proof entrance. Automated tests cover the renderer and session state; they cannot yet verify stereo legibility, ray usability or comfort on a real headset. The pages and catalogue can still be published statically; immersive WebXR needs HTTPS and a compatible device and browser. Do not mark P2 complete before validation on a physical device.

### 04 · Verification

Run from the repository root with Python 3.11 and Node.js 18 or later. The spatial tests use only Node built-in modules.

```sh
bash scripts/check.sh
node tests/frontend/test_spatial.cjs
node tests/frontend/test_desktop_3d.cjs
node tests/frontend/test_webxr.cjs
node tests/frontend/test_xr_renderer.cjs
node tests/frontend/test_xr_preview.cjs
node tests/frontend/test_stellar_orbits.cjs
node tests/frontend/test_spatial_rooms.cjs
node tests/frontend/test_proof_space.cjs
node tests/frontend/test_sky_time.cjs
node tests/frontend/test_gallery.cjs
python3.11 -m unittest discover -s tests -p test_orbit_sources.py
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

Open `http://127.0.0.1:8731/spatial-3d.html` for the desktop prototype, or `http://127.0.0.1:8731/xr-preview.html` to check the page state of the WebXR preview. Validation on a physical headset requires an HTTPS deployment and a compatible device and browser. The desktop prototype is an interactive projection of the catalogue layout, not a spatial model built from physical distances; the relative depth of stars serves only visual layering. The automated WebXR mock does not replace device validation.

Open the [Chinese-language proposition link](http://127.0.0.1:8731/?lang=zh&star=QM-02.2) and confirm that the folio goes to the second proposition and that clicking it shows the corresponding Lean declaration. Then open the [English theory page](http://127.0.0.1:8731/?lang=en&star=SS-01) and check zooming, rotation, search and exit. Check for console errors on desktop and narrow screens. Opening the HTML file directly by double-clicking does not load the catalogue reliably.
