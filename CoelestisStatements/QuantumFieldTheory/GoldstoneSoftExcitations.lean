import Mathlib

/-!
# QF-11 · Soft excitations from a finite-volume spectral sum rule

Index the positive-energy states above the vacuum. q and a are the two
complex matrix elements in a connected charge–order-parameter pairing
(with any conjugation included in a). Their normalizations can depend on
volume. A persistent pairing, bounded order-parameter weight and vanishing
energy-weighted charge sum force an excitation visible to BOTH operators
below every fixed positive threshold, eventually in every volume.
This is a gap obstruction. It does not supply the sum rule from a local
Hamiltonian, a limiting state or a relativistic one-particle pole.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.QuantumFieldTheory

/-- A gap on the joint spectral support controls the connected pairing.
Charge weight invisible to the order parameter need not be gapped. -/
theorem goldstone_joint_gap_bound {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (q a : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ i, 0 ≤ E i) (hgap : ∀ i, q i * a i ≠ 0 → δ ≤ E i) :
    δ * ‖∑ i, q i * a i‖ ^ 2 ≤
      (∑ i, E i * ‖q i‖ ^ 2) * ∑ i, ‖a i‖ ^ 2 := by
  sorry

/-- The state spaces may grow with volume. The conclusion excludes the
vacuum and requires nonzero matrix elements on the same excitation. -/
theorem goldstone_soft_excitations {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ) (q a : ∀ n, ι n → ℂ) {b M : ℝ}
    (hb : 0 < b) (hE : ∀ n i, 0 < E n i)
    (hpair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hweight : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hsum : Tendsto (fun n => ∑ i, E n i * ‖q n i‖ ^ 2) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, 0 < E n i ∧ E n i < δ ∧ q n i * a n i ≠ 0 := by
  sorry

end Coelestis.QuantumFieldTheory
