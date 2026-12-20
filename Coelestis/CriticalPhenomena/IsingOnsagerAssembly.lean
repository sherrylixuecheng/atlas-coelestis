import Coelestis.CriticalPhenomena.IsingJointLimit

/-!
# CP-05 · Finite-width transfer assembly

This assembly collects the unconditional positive transfer eigenpair and strip pressure
limit with the explicit finite-width Onsager spectral identity supplied as a hypothesis.
The Kaufman/Jordan–Wigner derivation of that identity remains separate.
-/
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena
open Filter
open scoped Matrix BigOperators Topology

 theorem ising_onsager_finite_width_assembly (K : ℝ) (hK : 0 < K)
    (r : ℕ → ℝ) (v : ∀ w : ℕ, (Fin (w+1) → Bool) → ℝ)
    (hr : ∀ w, 0 < r w) (hv : ∀ w i, 0 < v w i)
    (he : ∀ w, isingTorusTransfer w K *ᵥ v w = r w • v w)
    (hspec : ∀ w : ℕ, Real.log (r w) =
      ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) :
    ∃ pressure : ℕ → ℝ,
      (∀ w, Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 (pressure w))) ∧
      Tendsto pressure atTop (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  exact isingTorus_iterated_pressure K hK r v hr hv he hspec

end Coelestis.CriticalPhenomena
