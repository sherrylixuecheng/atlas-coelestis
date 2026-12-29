import CoelestisStatements.QuantumFieldTheory.GoldstoneSoftSpectralWeight

/-!
# QF-11 · Zero-energy atom in a supplied weak spectral limit

The finite-volume field weights are squared order-parameter overlaps at
strictly positive excitation energies. Under a persistent connected pairing,
bounded charge and field weights and a vanishing first charge moment,
every fixed low-energy window carries asymptotic field weight at least
`b^2 / K`, as supplied by the soft spectral weight result. A finite positive
limiting measure agreeing with the finite spectra on a countable family of
continuous cutoffs therefore has an atom of at least that weight at zero.
The cutoffs are one on a shrinking neighborhood and zero outside a larger
shrinking neighborhood. Their integrals tend to the atomic mass by dominated
convergence.

Existence and dynamical identification of the limiting spectral measure
are inputs. This energy atom does not identify a relativistic one-particle
pole. The physical context is Goldstone, Salam and Weinberg, Phys. Rev.
127, 965 (1962), DOI 10.1103/PhysRev.127.965.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A continuous probe that is one up to radius `1/(k+1)` and zero from
radius `2/(k+1)` onwards on the nonnegative energy axis. -/
noncomputable def goldstoneSoftCutoff (k : ℕ) (x : ℝ≥0) : ℝ :=
  max 0 (min 1 (2 - ((k : ℝ) + 1) * x))

theorem goldstone_cutoff_tendsto_atom (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun k => ∫ x, goldstoneSoftCutoff k x ∂μ) atTop (𝓝 (μ.real {0})) := by
  sorry

theorem goldstone_atom_of_weak_field_spectrum {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ≥0) (q a : ∀ n, ι n → ℂ) {b K M : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hE : ∀ n i, 0 < E n i)
    (hpair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hcharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hfield : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hmoment : Tendsto (fun n => ∑ i, (E n i : ℝ) * ‖q n i‖ ^ 2) atTop (𝓝 0))
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hweak : ∀ k : ℕ, Tendsto (fun n => ∑ i, goldstoneSoftCutoff k (E n i) * ‖a n i‖ ^ 2)
      atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂μ))) :
    b ^ 2 / K ≤ μ.real {0} := by
  sorry

end Coelestis.QuantumFieldTheory
