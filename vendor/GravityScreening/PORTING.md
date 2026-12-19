# GR-37.1 · GravityScreening

[Fixed public commit](https://github.com/stalex444/gravity-screening-mechanism/tree/e12402845f5cec5bb89f9f99b36b87b5dea24002)
by Stephanie Alexander. GitHub listed no release or tag when checked on
2026-12-16. The selected upstream paths are the same as the local paths
relative to this package. The [MIT licence](LICENSE) is unchanged. The
selected files carry no additional notices or conflicting file-level terms.

The result concerns the parity-even five-term massless spin-two Fourier
symbol on four-dimensional Minkowski space. It assumes the divergence Ward
identity for all covariant momenta and symmetric test tensors, and formal
self-adjointness for the Lorentz tensor pairing. It forces coefficients
`(a,-2a,a,a,-a)` in the stated convention. The overall scale remains free.
Continuum dynamics, the origin of the five-term ansatz and the proposed
physical screening mechanism are outside this selection. Human scientific
review is pending.

| Upstream path | Pinned Git blob | Port |
|---|---|---|
| `GravityScreening/LorentzPauliFierzSymbol.lean` | `d3a48ca72ef81be203adc450dcb12b6094822b79` | Add the direct Mathlib ring tactic import. Keep the Lorentzian symbol and its Ward and self-adjointness development through the uniqueness theorem. Drop the quartic specialization and upstream diagnostic commands. |
| `GravityScreening/PauliFierzSymbol.lean` | `d19a569d5927a5391130a1801abdac3f1a1160b9` | Keep `FlatIndex`, the symmetric-tensor predicate, the timelike momentum and the three test tensors and symmetry proofs used by the Lorentzian proof. Replace the module docstring to describe this retained material and add direct Mathlib imports for matrix notation and finite-case analysis. Drop the Euclidean symbol development and quartic specialization. |
| `GravityScreening/PauliFierzUniqueness.lean` | `489be6a074d90ca05f9885719e684029f7d5281e` | Replace the unused electric-source import with direct Mathlib real-number and linear-arithmetic imports. Keep the necessary coefficient lemma. Drop the converse coefficient lemma, screening-dependent declarations and diagnostic commands. |
| `LICENSE` | `b488190c7c5b6b831907cd4fbda68db8aca42292` | Copy verbatim. |

GPT-6.2 Sol medium prepared the excerpts and import adjustments. The retained
declarations and proofs are textually unchanged. The selected
closure compiles on Atlas Lean v4.37.0-rc2. The upstream pin uses Lean v4.31.0.
The type of `lorentzPauliFierzSymbol_operatorProperties_unique` was checked,
and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.
