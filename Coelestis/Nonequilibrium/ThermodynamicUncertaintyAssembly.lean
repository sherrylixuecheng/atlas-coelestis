import Coelestis.Nonequilibrium.StationaryJumpUncertainty
import Coelestis.Nonequilibrium.ParallelWalkUncertainty
import Coelestis.Nonequilibrium.TURRatioFromCrossBound

/-!
# NE-16 scoped assembly

Assemble the finite-time thermodynamic uncertainty results available in Atlas.
The network branch keeps the stationary finite-network generator moment equations
as explicit hypotheses through `JumpMomentLaw`. The parallel-walk branch gives the
closed independent-channel special case. No path measure or general Markov-current
identification is added here.
-/

set_option autoImplicit false
open Set
open scoped BigOperators InnerProductSpace
namespace Coelestis.Nonequilibrium

/-- Finite-time TUR assembly for the explicit stationary-network and parallel-walk scopes. -/
theorem thermodynamic_uncertainty_assembly
    {V E H : Type*} [Fintype V] [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (src dst : E → V) (a b w : E → ℝ) (π : V → ℝ) (one : H)
    (X Z : ℝ → H) (m dm : ℝ → V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (hp : ∀ i, 0 < π i)
    (hstat : ∀ u : V → ℝ, (∑ e, (a e-b e)*(u (dst e)-u (src e))) = 0)
    (law : JumpMomentLaw src dst a b w (fun e => networkScore (a e) (b e)) π one X Z m dm)
    (T : ℝ) (hT : 0 < T) :
    2 * ⟪one,X T⟫_ℝ ^ 2 ≤
        ‖X T - ⟪one,X T⟫_ℝ • one‖^2 *
          (T * ∑ e, (a e-b e) * Real.log (a e/b e)) := by
  exact stationary_jump_uncertainty src dst a b w π one X Z m dm ha hb hp hstat law T hT

/-- Independent parallel channels satisfy the corresponding weighted TUR. -/
theorem thermodynamic_uncertainty_parallel_assembly
    {ι : Type*} [Fintype ι] (a b w : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {T : ℝ} (hT : 0 < T) :
    2 * (T * ∑ i, w i * (a i - b i))^2 ≤
      (T * ∑ i, w i ^ 2 * (a i + b i)) *
        (T * ∑ i, (a i - b i) * Real.log (a i / b i)) := by
  exact parallelWalkUncertainty a b w ha hb hT

theorem thermodynamic_uncertainty_ratio_assembly
    {V E H : Type*} [Fintype V] [Fintype E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (src dst : E → V) (a b w : E → ℝ) (π : V → ℝ) (one : H)
    (X Z : ℝ → H) (m dm : ℝ → V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (hp : ∀ i, 0 < π i)
    (hstat : ∀ u : V → ℝ, (∑ e, (a e-b e)*(u (dst e)-u (src e))) = 0)
    (law : JumpMomentLaw src dst a b w (fun e => networkScore (a e) (b e)) π one X Z m dm)
    (T : ℝ) (hT : 0 < T)
    (hMean : 0 < ⟪one, X T⟫_ℝ)
    (hSigma : 0 < T * ∑ e, (a e - b e) * Real.log (a e / b e)) :
    2 / (T * ∑ e, (a e - b e) * Real.log (a e / b e)) ≤
      ‖X T - ⟪one, X T⟫_ℝ • one‖ ^ 2 / ⟪one, X T⟫_ℝ ^ 2 := by
  apply tur_ratio_of_cross_bound hMean hSigma
  exact thermodynamic_uncertainty_assembly src dst a b w π one X Z m dm ha hb hp hstat law T hT

end Coelestis.Nonequilibrium
