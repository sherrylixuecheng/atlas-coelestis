# When does a special case deserve its own entry?

Ask first: **which question can a reader answer with this special case that the general result does not answer directly?** Write the question down before considering an ID. A single fixed parameter value can refute a universal claim; conversely, dozens of parameter instances may only be checking the same formula.

## Calibrating the judgement with three groups of declarations

- **One salt, three treatments.** In the [original declaration](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/SolubilityProductPrecipitation.lean#L152), strict decrease for a 1∶1 salt takes a=b=1 directly in the general theorem, and can serve as an example under AN-02.2. Strict convexity explains how the curve relates to its chords; the general version deserves review first, with the 1∶1 version attached below it. Solubility tending to zero as concentration tends to infinity is a separate question: strict decrease alone does not guarantee a zero limit. A display should state that this is a mathematical extrapolation of the ideal dilute-solution formula.
- **The boundary of a model.** Under specific conditions, the derivative of the [full buffer capacity](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/AcidBase.lean#L132) is nonzero at h=Ka. This explains why the acid-pair peak position of AN-01.4 cannot be carried over to a model with water terms. It neither refutes the original proposition nor finds a new peak position.
- **One model, with the reference system and the numerical benchmark kept apart.** For the [Hubbard dimer](../../vendor/lean_dft/DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) at U=0, the existing DF-03.2 gives, for t>0 and |x|<1, the non-interacting kinetic-energy functional and a potential realizing the given density, and can be used on its own as a Kohn–Sham reference. The interval proof at fixed t=1, U=4, x=1/4 stays next to DF-05.4 for numerical checking. Both are Lean proofs.

## Triage and re-checking

The local triage table `vendor-triage.tsv` (not published) locates each item by source path and full declaration name. First read the definition, hypotheses, conclusion and neighbouring IDs; record the scientific role, the comparison target and the reason; then choose one action. The action values in the table are the literal labels used in the TSV.

| Action | Judgement and next step |
|---|---|
| `送审` (submit for review) | There is an independent question, such as a new property, a counterexample revealing a failure condition, or a solvable model with independent use. State what it gives beyond existing propositions, then follow the [catalogue review process](README.md). |
| `附例` (attached example) | Only a parameter substitution, boundary value or equivalent corollary. Record the substitution conditions, result and source under the bilingual explanation of the parent proposition. If the parent proposition has no ID yet, give its declaration name in the reason first. |
| `基准` (benchmark) | A known answer for fixed inputs. Keep the parameters, units or normalization convention, and the exact value or interval for tests. If it can rule out some universal claim, reconsider submitting it for review. |
| `支撑` (support) | A proof step, rewrite, alias or wrapper. Keep the source pointer. Private declarations are not used as publicly citable Lean names. |
| `待核` (to be checked) | Missing comparison, unclear attribution or ambiguous mathematical interpretation. Record the doubts and assign no ID for now. Unread rows default to this class. |

Being in the same file is only a search hint. The `compare_with` column in the table is for side-by-side reading; it is not written into `depends` and does not mean the item is already linked on the site. The `role` here is a triage term, separate from the formal pre-review fields. Before admission, reread the current source and literature, and re-check existing IDs and upstream attribution. Declaration verification and human scientific review are recorded separately. If an upstream declaration with the same name changes, the judgement must be made again.

## Reproduction worksheet

First generate the candidate table following the [source census](README.md#upstream-source-census--第三方-lean-源码普查), then run the following command from the repository root. The output is for triage only; durable records go in the triage table. Records that have left the candidate queue stay in the triage table and are checked separately for whether they have been catalogued or moved.

```sh
python3.11 - <<'PY'
import csv
from collections import Counter

def read(path):
    with open(path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def key(row):
    return row["file"], row["name"]

notes = read("docs/proposition-candidates/vendor-triage.tsv")
index = {key(r): r for r in notes}
assert len(index) == len(notes), "duplicate triage records"
with open("build/vendor-candidates.tsv", encoding="utf-8", newline="") as source:
    reader = csv.DictReader(source, delimiter="\t")
    rows = list(reader)
counts = Counter(map(key, rows))
with open("build/vendor-triage.tsv", "w", encoding="utf-8", newline="") as f:
    writer = csv.DictWriter(f, [*reader.fieldnames, "action", "role", "compare_with", "reason"], delimiter="\t")
    writer.writeheader()
    for row in rows:
        row["action"] = "待核"
        if counts[key(row)] == 1:
            row.update(index.get(key(row), {}))
        writer.writerow(row)
print(Counter(r["action"] for r in rows))
print("old records to re-check", [k for k in index if counts[k] != 1])
PY
```
