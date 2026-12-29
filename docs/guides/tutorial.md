# Atlas Coelestis: a hands-on tutorial

In this 30-minute browser tutorial, you will start from a familiar X-ray diffraction equation, inspect the exact theorem Lean verifies, trace how two theories connect, test what breaks when you drop an assumption, and save a research question of your own. You do not need to install Lean to follow along. For a full reference to controls, keyboard shortcuts and export schemas, see the [user manual](user-manual.md).

[Start the guided tour](https://atlas-coelestis.stream/?lang=en&guide=1) · [Open the chart](https://atlas-coelestis.stream/?lang=en) · [中文](tutorial.zh-CN.md)

## 1. Find a theory and open a numbered proposition

Every star on the chart represents a scientific theory in a stated model setting, and opens a **folio** (its reading panel) containing one or more individually numbered propositions.

1. Open the guided tour link above and click **Try searching SS-01**. Type `SS-01` into the search box and select **SS-01 · Reciprocal lattice, Laue condition, Bragg law**—the theory entry listed above its numbered propositions—to open its folio.
2. Read the model setting near the top of the folio, then scroll to `SS-01.2`. While `SS-01` names the overall theory entry, `SS-01.2` pins one specific Lean theorem inside it. Cite the proposition ID whenever you want to point someone to an exact formal claim.
3. Click **Compare formula & Lean** in the tour prompt (or open **Formula & Lean** directly in the folio). Click λ in the mathematical formula and watch `lam` highlight in the Lean declaration below. Locate the positivity hypothesis on wavelength, `hlam : 0 < lam`, alongside the corresponding spacing hypothesis, `hd`.
4. With λ selected, click **Full proof ↗** to open the [source reader at `bragg_iff_laue`](https://atlas-coelestis.stream/source.html?id=SS-01&source=0&file=ChemPaperLib%2FMaterialsAndSolidState%2FCrystallography.lean&lang=en#L88). Read the hypotheses before `:` and compare the two equations on either side of `↔`. Under those stated positivity assumptions, the theorem proves algebraic equivalence between the real-space Bragg condition and the reciprocal-space Laue condition. (If you prefer to stay in the formula view, click **Finish guide**.)

**Check your reading:** State what `SS-01.2` proves in one sentence that names both its hypotheses and its conclusion. Does the theorem claim anything about measured diffraction peak intensities or structure-factor extinctions? Inspect the Lean declaration before answering.

## 2. Read a local proof and an imported result

Open the [Rayleigh–Ritz folio](https://atlas-coelestis.stream/?lang=en&star=QM-02). This entry splits a textbook variational principle into two distinct formal questions:

| Proposition | Question to ask while reading |
|---|---|
| `QM-02.1` | What lower bound does the theorem establish for any nonzero trial vector? |
| `QM-02.2` | Does the theorem guarantee that some normalized vector actually attains that bound? |

1. Open the Lean source for each proposition. Compare the theorem conclusions before reading the proof steps (Lean’s tactics after `:= by`). In `QM-02.1`, locate the Hermitian-matrix hypothesis and the nonzero-vector condition; in `QM-02.2`, find the existential quantifier (`∃`) that introduces the minimizing state and its unit-norm property.
2. Open the [local Variational module](../../Coelestis/QuantumFoundations/Variational.lean) and trace the declaration called inside its proof. Notice how Atlas separates an **upstream proof** (imported from an external open-source Lean library, here FormalChem) from a **local wrapper** (an Atlas theorem that bridges definitions or notation and credits the upstream theorem doing the mathematical work).
3. Return to `SS-01.2` and compare its provenance trail with `QM-02.1`. Jot down the catalogue ID, full Lean declaration name and source URL for each. Whenever you cite an entry for reproducible research, record the Git commit revision alongside the URL.
4. On the chart, filter stars by proof source to see local and imported results separately, then clear the filter to search across the whole catalogue again. Inside any folio, read the coverage status, scope note and provenance together, and check any **Linux sandbox receipt** (confirming isolated kernel and statement-contract verification) separately from human expert review. See the [four verification axes](../provenance.md#four-verification-axes) for what each signal certifies.

## 3. Follow a relationship and check what supports it

Atlas keeps **hand-curated scientific relationships** (recorded by editors in the catalogue) separate from **compiled Lean references** (extracted mechanically from Lean proof terms).

1. Open [`MB-05.1`](https://atlas-coelestis.stream/?lang=en&star=MB-05.1). Click **Trace references**, expand **Numbered proofs citing this directly**, and select `MB-06.1` to jump to the natural-orbitals theorem that calls it. These links come from a precomputed **proof-reference snapshot** anchored at each proposition’s target declaration (its **root**); whenever a root or call lies outside the snapshot, open the linked `.lean` source file directly to inspect the declaration.
2. Return to the chart and open **Ripples of thought** (the layered dependency explorer) from a folio. Select one prerequisite, read its model setting, and ask which specific assumption or intermediate bound supplies what the downstream theory needs.
3. Open the [English graph comparison view](https://atlas-coelestis.stream/graph.html?lang=en&view=dual&star=CE-06.6) to inspect curated theory links (top layer) alongside compiled Lean references (bottom layer). Switch to **Science** to check the curated relation type and arrow direction; switch to **Lean proofs** to see the declarations referenced on the right—even when the snapshot records zero upstream callers on the left.
4. Return to the 2D chart. Click **Observatory** (the tool menu) beside the zoom controls, type `Gemini` into **Find a tool…**, and open **Gemini** (the side-by-side folio comparator). Set **Left leaf** to `CB-01` and **Right leaf** to `MF-02`, then switch to **Genealogy** (the shared-ancestry view) and locate `QM-02`. Note whether the link you uncovered is a curated prerequisite, a shared compiled Lean reference, or both.

A clear research note always records both IDs, the relationship kind, and the exact source or graph view you inspected. For offline exports and network analysis, see the [knowledge graph guide](../knowledge-graph.md).

## 4. Change a condition and keep a record of your reasoning

1. Return to [`QM-02`](https://atlas-coelestis.stream/?lang=en&star=QM-02). Before looking at the numerical model, predict whether a nonzero trial vector can yield a Rayleigh quotient below the smallest eigenvalue once the matrix is no longer Hermitian.
2. Open **Experimentum** (the interactive numerical laboratory) and set the trial angle to 45°. Switch to **Quid Si** (“What if?”, which drops one theorem hypothesis while keeping your slider settings) and select **Hermiticity · hH** under **Choose a hypothesis to remove**. Pick a prediction and click **Record prediction**, or click **Reveal without a prediction**. Both matrices still have eigenvalues 0 and 1, yet the trial quotient drops from ½ to −½. Verify which Lean hypothesis in `rayleigh_ritz` the perturbed matrix violates.
3. Back in the `QM-02` folio, switch to **Explore** (guided prompts that pause before revealing hints). Sketch the next reasoning step in **My draft**, then click **Show a hint**. You can also try **Reconstruct** to rebuild the argument step by step. If you download a `.lean` exercise to check on your machine, follow [local setup](../setup.md) for the pinned Lean toolchain.
4. Open [The Study](https://atlas-coelestis.stream/?lang=en&space=study&star=QM-02) (your private browser workspace) and select **Quill · Research journal**. Under **Research entries**, set **Category** to **Open question** or **Conjecture**, replace the prefilled `QM-02` in **Related theories or propositions (optional)** with `QM-02.1`, type your question into **Entry**, and click **Save entry**. Confirm that your note appears in the saved list below.
5. Expand **Back up and export** and click **Back up JSON** to download a full, restorable backup of your journal. To export only selected items as a portable archive, open **Scholar’s Satchel · Export**, tick your saved question, and click **Review export contents** before choosing **Download JSON** or **Download Markdown**. Because all notes live solely in your current browser’s local storage, back up anything you want to keep across devices or browser cleanups.

## 5. Place a result in history and return to its proof

1. Open the [Almanac with SS-01 selected](https://atlas-coelestis.stream/?lang=en&space=almanac&star=SS-01) (the chronological view ordered by earliest cited publication year). Locate 1913 and inspect the cited publications listed beneath the entry.
2. Click **Project history ↗** to view `SS-01` across Atlas catalogue editions, and compare the 1913 publication date with when the formalization entered this repository.
3. Return to the [SS-01 folio](https://atlas-coelestis.stream/?lang=en&star=SS-01) and click **View bibliography and sources ↗**. Open one bibliographic record and note what role it plays—whether it supplies the original scientific statement, historical background, or the formalization source—along with any recorded citation role or passage locator.

### Optional: follow the same entry in 3D

From the 2D chart, click **3D** beside the zoom controls, or open [AN-02.2 in the desktop 3D view](https://atlas-coelestis.stream/spatial-3d.html?lang=en&star=AN-02.2) directly. Select **Proofs & paths** to inspect its neighbourhood in three dimensions, then click **← 2D atlas** to return to the 2D chart with `AN-02.2` still selected. The [WebXR preview](https://atlas-coelestis.stream/xr-preview.html?lang=en) provides a separate experimental route for compatible VR headset browsers (verified at the preview-page level; physical headset testing is still ahead). On a desktop or laptop browser, use the desktop 3D view to explore the star field. See [spatial controls](../../site/README.md#knowledge-graph-3d-sky-and-webxr-views) for navigation details.

## 6. Repeat the workflow with your own question

Pick a physical-science theorem you know well enough to teach, locate it in the chart, and write a brief five-point reading note:

1. **Identifiers:** Theory ID, proposition ID and exact Lean declaration name.
2. **Formal claim:** Model setting, the single hypothesis you care most about, and the exact conclusion.
3. **Verification state:** Code provenance (`from` or `by`) together with any Linux sandbox receipt, `fidelity` label or human `reviewed` record shown on the folio.
4. **Connection:** One neighbouring entry linked via a curated prerequisite, a compiled proof reference or a shared concept—naming which link type connects them.
5. **Next question:** One scientific or mathematical question left open after reading the Lean source, plus the next file or paper you would check.

If a display title, formula or prose explanation ever appears broader than what the Lean theorem actually proves, save both wordings and pinpoint the gap in hypotheses or conclusion. Clear boundary notes are among the most valuable contributions to Atlas; see [how to contribute](../../CONTRIBUTING.md) if you would like to report one.

## Browse a local checkout

To run the tutorial against a local Git clone instead of the public website, start the bundled local server from the repository root and open [the local chart](http://127.0.0.1:8731/?lang=en):

```bash
python3 scripts/serve_site.py --port 8731
```

Always browse through this local server rather than opening `site/index.html` as a `file://` URL (which blocks browser data fetches). You can follow any link in this tutorial locally by keeping its path, query string and `#` anchor while replacing `https://atlas-coelestis.stream` with `http://127.0.0.1:8731`. Note that your local checkout and the public site may reflect different catalogue or snapshot revisions.

For storage and troubleshooting questions see [common questions in the user manual](user-manual.md#8-common-questions); for a complete instrument directory see [the site guide](../../site/README.md); and for building Lean proofs locally see [the setup guide](../setup.md).
