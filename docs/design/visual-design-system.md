# Atlas Coelestis · Visual Design System

[简体中文](visual-design-system.zh-CN.md)

**Edition II**　[Design tokens](../../site/css/design.css) · [Map scale](#interactive-sky) · [Provenance rules](../provenance.md) · [Running the star map](../../site/README.md)

> *The universe is a proof in progress.*

The chart invites exploration and shows distance and connection, the notebook rewards close reading, and the source reader supports verification. All three share one set of ink colours and fine lines. Reduce ornament at each step as reading deepens. Keep the brightest point for the selected star and the quietest part of the leaf for mathematics.

## 01 · Ownership

Load colours, fonts and rhythm from the shared stylesheet [design.css](../../site/css/design.css) before component styles. New components reuse its variables first. Scope overrides to their surface: only clearly defined reading surfaces, such as paper or a dark ground, may redefine the foreground colour locally. Resolve canvas colours once at initialization instead of querying styles every frame. Change the specification and the affected views together. A new data encoding needs a documented meaning, checked before choosing its colour, and a visible key.

### The crescent and four spaces

The crescent opens a brass compass with the bookplate at its centre. The four directions are fixed: the Atlas sits north, the Almanac east, the Study south and Bibliotheca west. After a space is chosen, keep the current catalogue ID visible below the title across spaces. Place new tools in an existing space and include them in bilingual search. A reader who starts from a folio keeps the same catalogue ID.

Keep indigo for the depth of the sky and violet with amber for the Almanac. In the Almanac, only the horizontal axis encodes the publication year of the cited sources; vertical placement only separates stars. Paint the library in muted ochre and slate blue, with the traces of old paper and visible dry brushwork. Lose the shelves and dome in shadow and reserve highlights for candlelight, pages and the moon window. Anchor the four stops to the painting so they move with it. The Study shows a single close view of the desk in the same dry brush and moonlit palette as the gallery. Pair every clickable object in the Study with an equivalent text control. Preserve scales, selection markers and all controls when motion is reduced.

### Related views

When a reader has selected two stars, switching between the comparison and the shared-prerequisite view keeps the same pair; use a shared selector when two views read the same pair of theories. The two experiment tabs share one model and its parameter values. Project history keeps the entry and revision choices separately. Distinguish elapsed years on the Almanac overview, where horizontal distance shows the span of years, from equal time per recorded year during playback, and make the difference visible before switching. Retain searchable names when [combining entrances](experience.md#finding-a-familiar-tool).

### Names and glosses

The first-visit guide follows the reader from the chart to the folio and then to the formula view. Each step explains only the current action, beside the current task, and offers a way to skip or finish. Replay it from **?**. In phone landscape, test that the guide, search and exit controls can each be tapped separately. If reduced motion is enabled during playback, pause automatic year changes and keep manual year selection available.

Keep the poetic title, for example "Ripples of Thought". Use the gloss to say what readers can do and what evidence they will see, for example "Start from the current entry and view its prerequisite theories, or the theories that depend on it, layer by layer", or "Compare two theories for shared prerequisites and Lean lemmas." An unfamiliar name needs a self-contained explanation at its first appearance. Distinguish catalogue relations, Lean references, publication years and the date of cataloguing. Explain where a link opens, for example an external player, and where personal data stays when it is saved locally.

- The [tool directory](../../site/js/instruments.js) holds the bilingual titles, purposes and search text. The [visitor guide](../../site/js/guide.js) is organized by space. Register each new tool's space and check that its gloss, search results and actual behaviour agree.
- Use the same tool key for the search result, folio and room. Give icon controls accessible names. A short description supplements the name. A painted object must also have a text control.
- Glosses can be read on mouse hover and keyboard focus; Esc closes the gloss first. Touch use does not require a long press; tap **?** to read first. Check 320 px narrow screens, long titles in both languages, nested dialogs and edge positions when zoomed.
- Let pointer users move onto a gloss. Hide it on dismissal or navigation. Keep the first tap available for the original action. Verify that the visible guide can be read without hover.

### Tool dialogs

Load [design.css](../../site/css/design.css) first and [surfaces.css](../../site/css/surfaces.css) after individual layouts. For a new native `dialog`, choose `dialog.atlas-instrument` for a dark instrument or `dialog.atlas-volume` for a leather-bound book. Both provide a double brass frame, a backdrop, a script title and a circular close button. Place an `h2` and a button with `data-close` and a localized `aria-label` inside the top-level `header`. Long titles may wrap, and the side columns stay equal as they do; hide the ornaments beside the title on narrow screens. Existing tools use their original selectors.

| Component | Use |
|---|---|
| `--brass-frame`, `--night-ground`, `--calf-ground` | The dialog owns its frame and ground. Local layout styles handle only dimensions and scrolling. |
| `.atlas-leaf`, `--paper-ground` | An inner leaf switches to light-surface controls with dark ink and rubric focus. On a paper texture, keep margin sketches outside live text. |
| `.atlas-tabs`, `.atlas-action` | Toggles maintain `aria-pressed`; mark the active one with a heavier underline. Plain actions have a single edge. |
| `--gutter`, `--tool-title` | From narrow screens to desktop, gutters range from 16 to 32 px and tool titles from 28 to 36 px. |

Keep native keyboard interaction for lists, selects and sliders. Both paper and night surfaces provide a 2 px focus ring. Dialogs fade in and rise 8 px only on first opening. Reduced motion opens them immediately.

## 02 · Colour

| CSS token | sRGB | Use |
|---|---|---|
| `--sky` | `#081525` | Night sky and source-reader ground |
| `--ink` | `#101A2E` | Raised night panels |
| `--starlight` | `#E7EAF0` | Primary text on dark ground |
| `--faint` | `#A1ACC1` | Secondary text and captions on dark ground |
| `--brass` | `#C9AE78` | Brass midtone and scales |
| `--gold` | `#E2C28B` | Actionable text and focus |
| `--patina` | `#75A698` | Patina accents |
| `--ivory` | `#EEE4D1` | Paper base or night reading text |
| `--ink-page` | `#182D44` | Blue-black ink on paper |
| `--rubric` | `#823F2C` | Marginal notes and editorial marks |

Use gold sparingly, over small areas. Nebulae belong only to the background layer; body text needs a stable ground. Check contrast on the final composite, after textures and transparency are applied. Aim for at least 4.5∶1 for body text and 3∶1 for large text and essential graphics. Pair colour with another cue: shape, line style, direction or text.

## 03 · Type and spacing

| Surface | Face | Desktop / small screen, CSS px |
|---|---|---|
| Masthead | Georgia, Songti, regular weight | 36–40 / 24 |
| Folio title | Pinyon Script, Ma Shan Zheng; long titles smaller and wrapped | 38 / 32, long titles 30 / 26 |
| Running heads | Ma Shan Zheng, Georgia | 15–16 / 14–16 |
| Reading text | Georgia, Songti; Ma Shan Zheng for short notes | 15–17 / 15–16 |
| UI | System sans-serif; serif allowed in directories | 13–15 / 13–15 |
| Lean / Code | `--mono`, no ligatures | 14–16 / 13–15 |
| Folios and IDs | Georgia italic, monospaced IDs | 11–14 / 11–14 |

Body line height is 1.55–1.75, headings 1.1–1.25. The spacing base is 4 px, commonly 8, 12, 16, 24 and 32. Titles may lean slightly. Use script for short inscriptions only. Typeset formulas in MathML. Keep mathematics and code upright and selectable; source code keeps its spaces, case and Unicode, and is never set in a handwritten face. Check line breaks in both languages, especially long English titles, identifiers and narrow Chinese columns. Long identifiers may wrap, but copied text must not gain line breaks. Licences for the two bundled fonts are in [fonts](../../site/fonts).

## 04 · Material library

| Part | Treatment |
|---|---|
| [Crescent](../../site/assets/moon.webp) | Keep the position and proportion of the crescent, lattice, stardust and `:= by`. The cover reuses the same image's luminance mask as one die, with the dark and burnished edges offset by about 1 px. |
| Brass astrolabe | Lit from the upper left and darkened at the lower right, with light and dark concentric fine rules around the brass midtone. Small scratches are fixed to the dial and the light source is fixed to the view, so the engraved surface rotates under a stationary light. Keep the scales legible. |
| [Calfskin cover](../../site/assets/notebook-calf.webp) | Preserve the dark brown calfskin, raised cords, worn edges and paper label. The cover ratio is 2∶3, with the title inside the label. |
| [Laid handmade paper](../../site/assets/notebook-leaf.webp) | Modelled on seventeenth-century private scientific notebooks. Leave about 12% at the inner margin for the gutter, geometric sketches and clickable marginalia. Body text starts at 15%. |
| [Corner sprays](../../site/css/ivy.css) | Only the upper-right and lower-left corners, in blue-brown ink, about 13–17% of the page width. Keep the small ornament below the title, clear of the page-turn and close controls. |
| [Nebula](../../site/assets/nebula.webp) and [dust](../../site/assets/galactic-dust.webp) | Low contrast; distant layers move slowly. Decorative stars have no hit target; dim the background on focus. |

## 05 · Plates

Use a single plate per direction, indexed by the stable direction ID; shared directions are drawn only once. Choose one recognizable subject, such as a unit cell, an orbital or a light path. Build depth with long outlines, short hatching and local stippling, and distinguish the silhouette from the hatching. Plates are monochrome vectors: old gold on dark ground, blue-black ink on paper, with lines about 0.5–1.2 px at final size. They are hidden in the overview and appear on zooming in or opening a folio. Illustrations are decorative schematics and carry no invented experimental values, units, coordinates or citations. A schematic promoted to a scientific figure needs its assumptions, a legend and traceable sources.

## 06 · Evidence

| Layer | Rule |
|---|---|
| Stars | The 2D canvas, desktop 3D and the legend share [StarGlyphs](../../site/js/star-glyphs.js); WebXR uses it to generate star textures. Local proofs use a fading gold starburst, upstream proofs a blue-white halo, partial coverage or statements a ring with a dot, and theories awaiting formalization a grey square. Disputed entries keep the catalogue's display level and are explained in text. Pair glyphs with status labels. Brightness guides attention only and does not represent scholarly contribution. |
| Constellations | Solid lines only outline shapes; direction assignments follow the [roadmap](../../ROADMAP.md) and the map layout. |
| Catalogue relations | Prerequisites: ice-blue short dashes. Dependents: gold dash-dot. Generalizations: mint solid. Approximations: pale red dotted. Equivalences: pale violet double line. Arrows follow the order of derivation; equivalence is undirected. Labels and directions are defined in [branches.js](../../site/js/branches.js). |
| Bookmarks and paths | Bookmark lines show the order of bookmarking. Pathfinding may traverse catalogue relations in both directions. Neither establishes a proof dependency. |
| Years | Use sourced publication years and state which date is used. Leave unchecked years blank. A bibliography date does not establish priority. |
| Proofs | Show coverage, contribution type and upstream changes side by side. Keep statements, curated catalogue links, textual source matches and Lean kernel dependencies distinct. |

## 07 · Motion

| Behaviour | Duration | Constraint |
|---|---|---|
| Hover and focus | 160 ms · `--focus-time` | Respond on pointing; focus is always visible |
| Panel entry | 320 ms · `--reveal-time` | Small fade, moving no more than 12 px |
| Page turn | 560 ms · `--turn-time` | Pivot on the spine; the page bends and its shadow follows |
| Camera focus | 480–950 ms | Scales with distance; interrupted by any user drag |
| The Celestial Almanac | 5 s + 0.8 s per row crossed | Only the light on the branches moves; text stays still. Can be paused; under reduced motion keep the static branches and hide the moving light. |
| Contemplation | Slow and continuous | Can be paused; exiting restores navigation |

The default ease-out curve is `cubic-bezier(.2,.65,.25,1)`. Rim drag rotates. Interior drag pans. Pinch or wheel zooms. When the system requests reduced motion, stop inertia, flicker, parallax, autoplay and page-turn deformation and switch directly to the end state, in CSS, canvas and script alike. Keep selection, back and the manual timeline, so every action stays available without animation.

## 08 · Review before handoff

- [ ] Check 1280×800, 390×844 and short landscape layouts. Aim for 40–44 px for important touch targets; provide search and directory alternatives for dense star fields.
- [ ] Exercise Chinese, English, long titles, entries with no dependencies, statement-only entries and entries with several sources. Covers, the four corners and formulas must not be obscured.
- [ ] The keyboard can enter, operate and exit. Escape closes only the topmost layer each time and focus is restored afterwards. Touch does not depend on hover.
- [ ] Test both normal animation and reduced motion. Confirm that contemplation can be paused, selection stays accurate after rotating the dial, and page turns keep bookmarks and sources.
- [ ] Run `python3.11 scripts/export_sky.py` and check the browser console, asset loading and source jumps. After a catalogue change also run `python3.11 scripts/check_catalog.py`.
- [ ] Attach overview, folio and close-up captures of the change to the review, and state which devices or data were not verified.

## 09 · Identity and map geometry

<img src="../assets/atlas-coelestis-lean.png" width="540" alt="A crescent, a crystal lattice and stardust trailing from := by.">

*The universe is a proof in progress.*

Low on the left, the lines of the chart weave into a crystal lattice. In Lean, `:= by` opens a tactic proof. Here the stars pick up where the writing leaves off.

[Full plate](../assets/atlas-coelestis-lean.png) · [Earlier engraving](../assets/atlas-coelestis-engraving.png)

### Motif

- **Stars**: individual ideas and theorems; not every star implies a completed proof.
- **Fine lines**: relationships worth tracing. A visual connection is an invitation to inspect its meaning, not evidence of a formal dependency.
- **The celestial chart**: a frame for discovery, rather than a literal map of the physical universe.

### Interactive sky

The [star map](../../site/README.md) places shared directions between neighbouring fields. Directions shared by all three fields surround the compass rose. A dotted circle marks a direction awaiting a catalogue. Solid lines trace constellation shapes. Dashed links on selection show curated catalogue dependencies.

#### Scale and field size

The angles allocate space for labels and exploration. They stay fixed while browsing. Materials science has fewer directions of its own, and many of its directions are shared with chemistry and physics, so it gets a narrower sector. A large sector carries no claim about the importance, size or proof coverage of a field. The area percentages below refer to the outer band, with the shared centre excluded.

| Field | Arc | Outer band | Clockwise from right |
|---|---:|---:|---|
| Chemistry | 165° | 45.8% | 85° → 250° |
| Physics | 130° | 36.1% | 250° → 380° |
| Materials science | 65° | 18.1% | 20° → 85° |

380° wraps to 20°. Layout angles start at the right. The engraved scale starts at the top. The map radius is 1,580 layout units. The eight shared foundations follow the central dust lane. Directions shared by two fields scatter across a curved transition zone. The sector angles guide placement without drawing borders. See [field assignments](../../ROADMAP.md#map-index-and-provenance).

#### Zoom and detail

The design takes inspiration from [HiPS in Aladin Lite](https://aladin.cds.unistra.fr/hips/), where zooming reveals finer detail. This atlas currently scales a single catalogue in the browser. The scale factor `k` measures CSS pixels per layout unit. The initial view fits the window, so `k = 1` is independent of the initial zoom, and phones and desktops can start at different scales.

| View | Current behaviour |
|---|---|
| Overview · k < 0.15 | Direction numbers, stars and dotted outlines |
| Fields · 0.15 ≤ k < 0.35 | Names up to 114 CSS px wide, otherwise numbers |
| Constellations · k ≥ 0.35 | Full names where space permits |
| Close view · k ≥ 1.5 | Catalogue IDs appear beside stars |
| Theory · select a star | Status, setting, available sources and curated links |

At every scale, a label that would cover a star, a previous label or the rim falls back to its number, then disappears if necessary. Search and field menus remain available. Manual zoom spans 0.075–8. The buttons multiply or divide the scale by 1.5.

#### The Celestial Almanac

The winding stream orders entries by earliest cited year. Blue and gold branches connect the focus to its immediate prerequisites and dependents. Light travels in dependency order, which may run against chronology. Both banks share one chronology. On narrow screens, the text moves to one bank.

#### From the leaf to Lean

The [reading guide](../../site/README.md) follows the theory from a handwritten plate to its complete source where available. Keep manuscript excerpts, source-text jumps and catalogue links visually distinct. A graph derived from Lean proof terms remains future work.

#### Night sky

The ✧ control hides navigation. Escape or ↩ restores it. Gold marks the active constellation and rings pick out related catalogue stars. The engraved curves and background nebula carry no data.
