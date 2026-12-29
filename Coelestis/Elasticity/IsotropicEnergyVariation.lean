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
  let f₀ := fun x => lameDensity lam μ (du x) (du x) (S x) (S x) / 2 - workU x
  let f₁ := fun x => lameDensity lam μ (du x) (dv x) (S x) (T x) - workV x
  let f₂ := fun x => lameDensity lam μ (dv x) (dv x) (T x) (T x) / 2
  have hSplit (t : ℝ) (x : X) :
      lameDensity lam μ (du x + t * dv x) (du x + t * dv x)
        (fun i j => S x i j + t * T x i j) (fun i j => S x i j + t * T x i j) / 2 -
        (workU x + t * workV x) = f₀ x + t * f₁ x + t ^ 2 * f₂ x := by
    have hMatrix : (∑ i, ∑ j, (S x i j + t * T x i j) * (S x i j + t * T x i j)) =
        (∑ i, ∑ j, S x i j * S x i j) +
        (2 * t) * (∑ i, ∑ j, S x i j * T x i j) +
        t ^ 2 * (∑ i, ∑ j, T x i j * T x i j) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [f₀, f₁, f₂, lameDensity, hMatrix]
    ring
  have hInt (t : ℝ) :
      (∫ x, (f₀ x + t * f₁ x + t ^ 2 * f₂ x) ∂M) =
        (∫ x, f₀ x ∂M) + t * (∫ x, f₁ x ∂M) + t ^ 2 * (∫ x, f₂ x ∂M) := by
    have h01 : Integrable (fun x => f₀ x + t * f₁ x) M :=
      (show Integrable f₀ M from h0).add ((show Integrable f₁ M from h1).const_mul t)
    have h2' : Integrable (fun x => t ^ 2 * f₂ x) M :=
      (show Integrable f₂ M from h2).const_mul (t ^ 2)
    rw [integral_add h01 h2',
      integral_add (show Integrable f₀ M from h0) ((show Integrable f₁ M from h1).const_mul t)]
    simp only [integral_const_mul]
  simp_rw [hSplit, hInt]
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, f₁ x ∂M)).const_add
    (∫ x, f₀ x ∂M)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, f₂ x ∂M)))
  simpa [Pi.add_def] using h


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

private lemma pd_add_smul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (t : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    ContinuumMechanics.Korn.pd (f + t • g) j x =
      ContinuumMechanics.Korn.pd f j x + t * ContinuumMechanics.Korn.pd g j x := by
  simp only [ContinuumMechanics.Korn.pd]
  rw [fderiv_add (hf x) ((hg x).const_smul t), fderiv_const_smul (hg x)]
  simp

/-- The first variation of the relative Lamé energy along a compactly supported `C²` field `v`
is `a(u, v) − Σᵢ ∫ bᵢ vᵢ`. -/
private lemma hasDerivAt_relativeLameEnergy {n : ℕ} {lam μ : ℝ}
    {u v b : Fin n → (Fin n → ℝ) → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hv : ∀ i, ContDiff ℝ 2 (v i)) (hvc : ∀ i, HasCompactSupport (v i))
    (hb : ∀ i, Continuous (b i)) :
    HasDerivAt (fun t : ℝ => relativeLameEnergy lam μ b u (u + t • v))
      (ContinuumMechanics.NavierLame.form lam μ u v - ∑ i, ∫ x, b i x * v i x) 0 := by
  have hu1 : ∀ i, Differentiable ℝ (u i) := fun i => (hu i).differentiable (by norm_num)
  have hv1 : ∀ i, Differentiable ℝ (v i) := fun i => (hv i).differentiable (by norm_num)
  have hv1' : ∀ i, ContDiff ℝ 1 (v i) := fun i => (hv i).of_le (by norm_num)
  have hdiv (t : ℝ) (x : Fin n → ℝ) : ContinuumMechanics.Korn.div (u + t • v) x =
      ContinuumMechanics.Korn.div u x + t * ContinuumMechanics.Korn.div v x := by
    simp only [ContinuumMechanics.Korn.div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => pd_add_smul (hu1 i) (hv1 i) t i x
  have hstrain (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
      ContinuumMechanics.Korn.strain (u + t • v) i j x =
        ContinuumMechanics.Korn.strain u i j x + t * ContinuumMechanics.Korn.strain v i j x := by
    simp only [ContinuumMechanics.Korn.strain]
    rw [show (u + t • v) i = u i + t • v i from rfl, show (u + t • v) j = u j + t • v j from rfl,
      pd_add_smul (hu1 i) (hv1 i), pd_add_smul (hu1 j) (hv1 j)]
    ring
  let work : (Fin n → ℝ) → ℝ := fun x => ∑ i, b i x * v i x
  have hEq : (fun t : ℝ => relativeLameEnergy lam μ b u (u + t • v)) = fun t : ℝ => ∫ x,
      lameDensity lam μ (ContinuumMechanics.Korn.div u x + t * ContinuumMechanics.Korn.div v x)
        (ContinuumMechanics.Korn.div u x + t * ContinuumMechanics.Korn.div v x)
        (fun i j => ContinuumMechanics.Korn.strain u i j x +
          t * ContinuumMechanics.Korn.strain v i j x)
        (fun i j => ContinuumMechanics.Korn.strain u i j x +
          t * ContinuumMechanics.Korn.strain v i j x) / 2 -
        (lameStrainEnergyDensity lam μ u x + t * work x) := by
    funext t
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [lameStrainEnergyDensity, hdiv, hstrain, work, Finset.mul_sum]
    have hw : ∀ i, b i x * ((u + t • v) i x - u i x) = t * (b i x * v i x) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hw]
    ring
  rw [hEq]
  have hdd := ContinuumMechanics.Korn.integrable_div_mul_div (φ := u) hu hv1' hvc
  have hss := ContinuumMechanics.Korn.integrable_strain_mul_strain (φ := u) hu hv1' hvc
  have hwork : Integrable work :=
    integrable_finsetSum _ fun i _ =>
      ContinuumMechanics.Korn.integrable_mul_cs (hb i) (hv i).continuous (hvc i)
  have hA : Integrable (fun x => lameDensity lam μ (ContinuumMechanics.Korn.div u x)
      (ContinuumMechanics.Korn.div v x) (fun i j => ContinuumMechanics.Korn.strain u i j x)
      (fun i j => ContinuumMechanics.Korn.strain v i j x)) :=
    (hdd.const_mul lam).add (hss.const_mul (2 * μ))
  have h1 : Integrable (fun x => lameDensity lam μ (ContinuumMechanics.Korn.div u x)
      (ContinuumMechanics.Korn.div v x) (fun i j => ContinuumMechanics.Korn.strain u i j x)
      (fun i j => ContinuumMechanics.Korn.strain v i j x) - work x) :=
    hA.sub hwork
  have h2 : Integrable (fun x => lameDensity lam μ (ContinuumMechanics.Korn.div v x)
      (ContinuumMechanics.Korn.div v x) (fun i j => ContinuumMechanics.Korn.strain v i j x)
      (fun i j => ContinuumMechanics.Korn.strain v i j x) / 2) :=
    (((ContinuumMechanics.Korn.integrable_div_mul_div (φ := v) hv hv1' hvc).const_mul lam).add
      ((ContinuumMechanics.Korn.integrable_strain_mul_strain (φ := v) hv hv1' hvc).const_mul
        (2 * μ))).div_const 2
  have h0 : Integrable (fun x => lameDensity lam μ (ContinuumMechanics.Korn.div u x)
      (ContinuumMechanics.Korn.div u x) (fun i j => ContinuumMechanics.Korn.strain u i j x)
      (fun i j => ContinuumMechanics.Korn.strain u i j x) / 2 -
        lameStrainEnergyDensity lam μ u x) := by
    simp only [lameStrainEnergyDensity, sub_self]
    exact integrable_zero _ _ _
  refine (isotropic_energy_first_variation volume lam μ
    (fun x => ContinuumMechanics.Korn.div u x) (fun x => ContinuumMechanics.Korn.div v x)
    (lameStrainEnergyDensity lam μ u) work
    (fun x i j => ContinuumMechanics.Korn.strain u i j x)
    (fun x i j => ContinuumMechanics.Korn.strain v i j x) h0 h1 h2).congr_deriv ?_
  rw [integral_sub hA hwork,
    integral_finsetSum _ fun i _ =>
      ContinuumMechanics.Korn.integrable_mul_cs (hb i) (hv i).continuous (hvc i)]
  rfl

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
  have key : ∀ v : Fin n → (Fin n → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) →
      (∀ i, HasCompactSupport (v i)) →
      HasDerivAt (fun t : ℝ => relativeLameEnergy lam μ b u (u + t • v))
        (ContinuumMechanics.NavierLame.form lam μ u v - ∑ i, ∫ x, b i x * v i x) 0 :=
    fun v hv hvc => hasDerivAt_relativeLameEnergy hu (fun i => (hv i).of_le (by simp)) hvc hb
  constructor
  · intro h v hv hvc hvU
    have hd := key v hv hvc
    rwa [h v hv hvc hvU, sub_self] at hd
  · intro h v hv hvc hvU
    exact sub_eq_zero.mp ((key v hv hvc).unique (h v hv hvc hvU))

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
      ∀ i, ∀ x ∈ U, ContinuumMechanics.NavierLame.res lam μ u i x = b i x :=
  (isStationary_iff_hasDerivAt_relativeLameEnergy hu hb).symm.trans
    (ContinuumMechanics.NavierLame.isStationary_iff hu hb hU)

end Coelestis.Elasticity
