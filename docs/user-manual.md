# Atlas Coelestis user manual

This manual is for readers using the checked-in interactive atlas. It explains how to start the site, move between its views, read theory and proof records, and understand what the visualizations do and do not establish. The shorter project overview is in [README.md](../README.md); a concise catalogue of tools is in [the site guide](../site/README.md).

[中文手册](user-manual.zh-CN.md)

## Quick task index

[Find a full Lean proof](#task-1)　·　[Compare two entries](#task-2)　·　[Export notes](#task-3)

## 1. Start the atlas

The repository includes the data needed to browse the current chart. Open it through a local server. When `site/index.html` is opened directly, the browser may be unable to read its data. From the repository root, run:

```bash
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

Keep the terminal open while browsing. Visit [the English chart](http://127.0.0.1:8731/?lang=en) or [the Chinese chart](http://127.0.0.1:8731/?lang=zh). Stop the local server with Ctrl+C. Binding to `127.0.0.1` makes it available to this computer only. If port 8731 is busy, choose another port and use it in the address. No package installation or account is needed for ordinary browsing.

The `star` address parameter opens a catalogue ID, for example `?lang=en&star=SS-01`. The `space` parameter opens `atlas`, `almanac`, `library` or `study`. A link can select a public catalogue entry, but it does not contain your notes or browsing history.

![The interactive star chart](assets/sky-en.jpg)

On your first visit, choose **Open SS-01** in **A first reading**, then **Formula & Lean** in the folio. Select λ to highlight `lam`. You can skip or finish the guide at any time. To replay it, choose **? → Start the SS-01 guide** on the chart.

## 2. First reading: one theory, several questions

Search the chart for an ID such as `SS-01`, a title, or an author. Select a star to open its folio. Begin with the setting and assumptions; then check the exact status, references, catalogue relations and available Lean source. The folio is the entry point into the rest of the atlas.

Use the crescent or **Observatory** to move among four spaces while keeping the selected entry: **The Celestial Atlas** for the chart and relationships, **The Celestial Almanac** for publication years and project history, **Bibliotheca** for sources and formalization tools, and **The Study** for local reading notes, favorites and history. Search in the Observatory to find tools by name or description. The **?** guide explains controls in context. On desktop, hover or use Tab to inspect unfamiliar controls; Escape closes many overlays. On touch screens, tap **?** before tapping an illustrated object if you want its description instead of opening it.

![The manuscript folio with a formula and source excerpt](assets/folio-en.jpg)

<a id="task-1"></a>

### From diffraction to a complete proof

1. Select the open folio in [Bibliotheca](http://127.0.0.1:8731/?lang=en&space=library&star=SS-01) for the Lean proof room. You can also open [SS-01](http://127.0.0.1:8731/?lang=en&star=SS-01) directly on the chart.
2. Open **Formula & Lean** and check that the selected ID is `SS-01`. Select λ to highlight `lam`. Follow the theorem name or line number to the full source.
3. Find `bragg_iff_laue` in the [source reader](http://127.0.0.1:8731/source.html?lang=en&id=SS-01). Read the positivity assumptions on spacing and wavelength (`hd` and `hlam`) and compare the equations on either side of `↔`. Check the [FormalChem file in this repository](../vendor/FormalChem/ChemPaperLib/MaterialsAndSolidState/Crystallography.lean#L88). The upstream proof establishes algebraic equivalence of the two conditions.
4. Return to the folio and open **Ripples of thought** to inspect prerequisites and dependents. To run Lean, follow the [build instructions](../README.md#build).

![The open manuscript, second from the left, leads to the Lean proof room.](assets/shelves-en.jpg)

*Figure 1 · The open manuscript, second from the left, leads to the Lean proof room.*

## 3. Read the chart and its relationships

The sky places the 55 research directions in one chart. Search and select a star to highlight its catalogue neighbours. Drag the rim to rotate the chart, drag inside to pan, and use the wheel or pinch gesture to zoom. **Whole sky** restores the initial view. At close zoom, catalogue IDs appear. The chart can also switch between its charted and organic layouts and offer guided motion; palette choices change appearance.

The glyph, rather than color alone, indicates broad formalization coverage: a ray denotes a local proof (including a wrapper), a solid disc an upstream proof, a dotted ring partial coverage, a statement or disputed entry, and a square open work. Read the folio for the exact catalogue status and contribution. A wrapper reuses or adapts another result and does not mean the underlying proof was independently developed here.

Two different kinds of lines must be kept distinct:

- **Catalogue relations** are curated records such as `depends`, `generalizes`, `approximates` and `equivalent`. Ripples of thought follows `depends` to explore prerequisites and dependents. A shortest route may traverse several relation types in either direction; it is a route through the catalogue, not necessarily a derivation.
- **Lean references** are declarations referenced by compiled proof terms. Views such as **Within a proof** follow those references. They answer a different question from the curated theory graph.

The constellation outlines are for orientation. They are not evidence of a mathematical relation. See [the chart guide](../site/README.md#reading-the-chart) for glyph and scale details.

<a id="task-2"></a>

Open **Gemini**, choose `CB-01` on the left and `MF-02` on the right. Switch from **Side by side** to **Genealogy**. Both IDs should stay selected.

![Both entries lead back to QM-02 in the catalogue. Check shared Lean references separately.](assets/pair-en.jpg)

*Figure 2 · Both entries lead back to QM-02 in the catalogue. Check shared Lean references separately.*

### Compare entries and explore open work

Use **Gemini** to compare two entries, including their assumptions, sources, formalization status and shared direct prerequisites. **Genealogy** follows farther back through prerequisite links and can show shared Lean references separately. **Terra Incognita** ranks unfinished entries by the number of unfinished descendants recorded in the catalogue. These counts describe the current graph; they are not estimates of theorem importance or proof difficulty. **Open ground** helps inspect prerequisite coverage and isolated entries.

## 4. Read formulas, experiments and proofs carefully

In Bibliotheca, the laboratory links symbols to their meanings and available Lean declarations. Select a theory and then a symbol, or focus its symbol key with the keyboard. A source link opens the available text, pinned upstream location or external source. Where present, the reader can jump by declaration or line and download a `.lean` file. Vendored sources include their attribution and pinned revision information. A source link by itself does not prove that a catalogue claim is covered by that file; inspect the declaration and the exact theorem.

**Experimentum** offers numerical models with adjustable parameters. Use them to explore consequences of the model and compare settings. They are illustrations, not formal proofs and not experimental measurements. Where an experiment has a paired **Quid Si** view, it removes a stated hypothesis while keeping slider values so the change is easier to inspect. Read the theorem's assumptions to determine whether the model matches its scope.

For each claim, separate four questions: what the cited source says; what the catalogue statement formalizes; what Lean checks; and what the numerical illustration shows. Lean verifies the encoded proposition in its formal context. It does not by itself verify that the proposition faithfully represents a physical system or that a source was historically first.

In the `QM-02` folio, expand **Reading notes → Related concepts**. Follow `DF-05.1` under ground-state energy to visit another folio. These links indicate shared topics. Concept definitions, explanations and propositions have separate reviews. When a draft label appears, check the source and Lean declaration. Explanations preserve TeX source.

Choose **Trace references** beside [`MB-05.1`](http://127.0.0.1:8731/?lang=en&star=MB-05.1). Expand **Numbered proofs citing this directly** and choose `MB-06.1` to see the natural-orbitals proof that uses this result. This list covers direct references captured in the snapshot. For reading order, see the folio’s prerequisites.

The snapshot follows theorems and axioms and stops at definitions. An empty list means the snapshot found no numbered proof citing this result directly. If the snapshot has no matching proof, use the source link beside the proposition ID to inspect the declaration.

## 5. Read dates and provenance

The Almanac can show entries by cited publication year and group theories by recorded dependencies. The displayed publication year is the earliest dated publication among an entry's cited references. An undated item is shown as undated. This is not necessarily the date the underlying idea was first proposed or formalized. A later textbook may explain a principle used in an earlier paper, so a dependency flow can run backward in publication time.

**Project history** records when an entry appears in this project's catalogue revisions. It is distinct from publication chronology and cannot establish when an upstream library first formalized a result. The scholars view follows credited authors on cited editions; two authors appearing on one entry does not by itself mean they coauthored the same work. Consult the linked bibliography and source records for attribution.

![Publication chronology and its relation to the chart](assets/river-en.jpg)

<a id="task-3"></a>

## 6. Keep notes and browsing data private

Enter [The Study](http://127.0.0.1:8731/?lang=en&space=study&star=SS-01) and select the quill. Check the selected ID, write a note and tick **Open question**. Choose **Export journal**. Open the downloaded `Atlas-Observationes.md` and check the ID, question and reading trail.

![Select the quill or its label below the picture to open the journal.](assets/study-en.jpg)

*Figure 3 · Select the quill or its label below the picture to open the journal.*

Favorites, reading history, selected preferences, routes and journal notes are stored by the site in this browser's `localStorage`. They remain in the browser profile on this device; the site does not synchronize them to an account. Anyone with access to the same browser profile may be able to see them. Browser private mode, storage restrictions or clearing site data can prevent saving or erase saved information.

Before clearing browser data or changing devices, select the quill in **The Study**, then choose **Export journal** to save your notes as Markdown. A shared route link includes its selected IDs, title and preface, so review those before sharing. Direct entry links may include IDs and view parameters. Neither includes your journal. The site can link to external references or open the official music video; following those links leaves the local site and is subject to the destination's own privacy practices. The local server command above listens only on this computer.

## 7. Keyboard, motion and small screens

Use Tab to move focus among controls and Enter or Space to activate a focused control. Escape closes a visible gloss or overlay and often returns to the previous view. Use arrow keys in the book spread and Almanac where indicated. Touch users can swipe through the open book; on narrow screens, the spread switches between **Text** and **Sources & links**. The guide's hover glosses have keyboard focus equivalents.

The chart responds to the operating system's reduced-motion preference. Rotation and some playback stop or are suppressed when reduced motion is enabled; controls remain available. On a small screen, ⤢ expands the folio. Select ✧ to hide navigation, press Escape or select ↩ to restore it and use **Whole sky** to reset the chart.

## 8. Common questions

**A theory has a formula but no proof link.** The formula may be an editorial explanation or a statement awaiting review or proof. Check the status and the source list in the folio.

**Why does an arrow or date seem to run backward?** Catalogue relations describe recorded mathematical structure, while dates refer to cited publications. Neither establishes historical influence or priority.

**A note or favorite disappeared.** It may have been saved in another browser profile, blocked by storage settings, or removed when site data was cleared. Export notes regularly; local data is not synchronized.

**The reader does not show a source.** Some entries have only an upstream or external link. A pinned source may also be unavailable if the static snapshot does not contain it. Follow the folio's source link and attribution.

**Where are detailed tool instructions?** See the bilingual [interactive sky guide](../site/README.md). For project status and contribution instructions, see [README.md](../README.md).

## Screenshots

The screenshots are included in this repository and can be opened at full size: [chart](assets/sky-en.jpg), [folio](assets/folio-en.jpg), [shelves](assets/shelves-en.jpg), [private study](assets/study-en.jpg), [comparison](assets/pair-en.jpg), [Almanac](assets/river-en.jpg), [project history](assets/history-en.jpg), and [Observatory](assets/hall-en.jpg).
