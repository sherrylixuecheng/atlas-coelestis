import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import ContinuumMechanics.Elastostatics.NavierLame

/-!
# First variation of isotropic elastic energy (EA-30)

Along the affine line of displacements u + t v, the divergence and linear
strain vary affinely. Their quadratic Lamé energy has a constant, a linear,
and a quadratic coefficient. Integrability of all three coefficients gives
the directional derivative of the integrated potential energy, including load work
(EA-30.1). EA-30.2 and EA-30.3 apply this to the Lamé energy of a `C²` displacement on
`ℝⁿ`, measured relative to `u` so that it is finite along compactly supported variations:
EA-18's weak stationarity is exactly the vanishing derivative of that energy along every
smooth variation supported in `U`, and for open `U` (with EA-18.1) this is the pointwise
equilibrium `−div σ(u) = b`. Not covered: variations that are not compactly supported, the
absolute energy `E(u)` when it is infinite, traction and mixed boundary conditions.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory Finset

/-- Bilinear density of isotropic elastic strain energy, given the divergences and strains. -/
def lameDensity {n : ℕ} (lam μ d e : ℝ) (S T : Fin n → Fin n → ℝ) : ℝ :=
  lam * (d * e) + 2 * μ * ∑ i, ∑ j, S i j * T i j

/-- The integrated isotropic elastic energy has the expected first variation. -/
theorem isotropic_energy_first_variation {X : Type*} [MeasurableSpace X] {n : ℕ} (M : Measure X)
    (lam μ : ℝ) (du dv workU workV : X → ℝ) (S T : X → Fin n → Fin n → ℝ)
    (h0 : Integrable (fun x => lameDensity lam μ (du x) (du x) (S x) (S x) / 2 - workU x) M)
    (h1 : Integrable (fun x => lameDensity lam μ (du x) (dv x) (S x) (T x) - workV x) M)
    (h2 : Integrable (fun x => lameDensity lam μ (dv x) (dv x) (T x) (T x) / 2) M) :
    HasDerivAt (fun t : ℝ => ∫ x,
      lameDensity lam μ (du x + t * dv x) (du x + t * dv x)
        (fun i j => S x i j + t * T x i j) (fun i j => S x i j + t * T x i j) / 2 -
        (workU x + t * workV x) ∂M)
      (∫ x, (lameDensity lam μ (du x) (dv x) (S x) (T x) - workV x) ∂M) 0 := by
  sorry


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## EA-30.2, EA-30.3 · Stationarity of the Lamé energy along compactly supported variations

Appended 2026-12-25 by Claude Opus 5.5 medium (R-AM06-FL23-EA18); the host module and EA-30.1
are by GPT-6.2 Sol medium. For a `C²` displacement `u` on `ℝⁿ` and a continuous body force `b`
the Lamé energy `E(w) = ∫ W(w) − b · w`, `W(w) = (λ (div w)² + 2μ ε(w) : ε(w)) / 2`, may be
infinite, so it is compared with `u`: `E(w) − E(u)` is the integral of
`W(w) − W(u) − b · (w − u)`, which is integrable for `w = u + t v`, `v` compactly supported.
EA-30.2: `u` is stationary in the sense of EA-18 (`IsStationary`, the weak form
`a(u, v) = ∫ b · v` for every smooth test field `v` supported in `U`) exactly when this relative
energy has derivative zero at `t = 0` along every such variation `u + t v`. The derivative is
EA-30.1 applied to the divergence and strain fields. EA-30.3 composes this with EA-18.1: for an
open set `U`, vanishing first variation is equivalent to the pointwise equilibrium
`−div σ(u) = b` on `U`.
-/

open scoped ContDiff

/-- Lamé strain energy density `(λ (div w)² + 2μ ε(w) : ε(w)) / 2` at `x`. -/
noncomputable def lameStrainEnergyDensity {n : ℕ} (lam μ : ℝ)
    (w : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  lameDensity lam μ (ContinuumMechanics.Korn.div w x) (ContinuumMechanics.Korn.div w x)
    (fun i j => ContinuumMechanics.Korn.strain w i j x)
    (fun i j => ContinuumMechanics.Korn.strain w i j x) / 2

/-- Lamé potential energy of `w` relative to `u` with body force `b`:
`∫ (W(w) − W(u) − b · (w − u))`. -/
noncomputable def relativeLameEnergy {n : ℕ} (lam μ : ℝ)
    (b u w : Fin n → (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, (lameStrainEnergyDensity lam μ w x - lameStrainEnergyDensity lam μ u x -
    ∑ i, b i x * (w i x - u i x))

/-- EA-30.2 · For a `C²` displacement `u` and a continuous body force `b`, `u` is stationary in
`U` in the weak sense of EA-18 exactly when the Lamé energy relative to `u` has derivative zero
at `t = 0` along `u + t v` for every smooth test field `v` compactly supported in `U`. -/
theorem isStationary_iff_hasDerivAt_relativeLameEnergy {n : ℕ} {lam μ : ℝ}
    {u b : Fin n → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hb : ∀ i, Continuous (b i)) :
    ContinuumMechanics.NavierLame.IsStationary lam μ u b U ↔
      ∀ v : Fin n → (Fin n → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) →
        (∀ i, HasCompactSupport (v i)) → (∀ i, tsupport (v i) ⊆ U) →
        HasDerivAt (fun t : ℝ => relativeLameEnergy lam μ b u (u + t • v)) 0 0 := by
  sorry

/-- EA-30.3 · Navier–Lamé equations as the stationarity condition of the isotropic linear
elastic energy: for a `C²` displacement `u`, a continuous body force `b` and an open set `U`, the
relative Lamé energy has vanishing derivative along every smooth compactly supported variation
in `U` exactly when `−div σ(u) = b` pointwise on `U` (with EA-18.2, for `C³` fields,
`μ Δu + (λ + μ) ∇ div u + b = 0`). -/
theorem hasDerivAt_relativeLameEnergy_iff_res_eq {n : ℕ} {lam μ : ℝ}
    {u b : Fin n → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hb : ∀ i, Continuous (b i)) (hU : IsOpen U) :
    (∀ v : Fin n → (Fin n → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) →
        (∀ i, HasCompactSupport (v i)) → (∀ i, tsupport (v i) ⊆ U) →
        HasDerivAt (fun t : ℝ => relativeLameEnergy lam μ b u (u + t • v)) 0 0) ↔
      ∀ i, ∀ x ∈ U, ContinuumMechanics.NavierLame.res lam μ u i x = b i x := by
  sorry

end Coelestis.Elasticity
