import Coelestis.Elasticity.EshelbyEllipsoidKelvinInteriorContinuation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# EA-14 · Actual interior Navier equilibrium of the Kelvin ellipsoid

The actual Kelvin volume displacement is smooth in the open ellipsoid
and its symmetric Cartesian gradient is constant. Differentiating the
three index permutations of that gradient identity and using equality
of mixed derivatives gives zero for every Cartesian second derivative.
This yields the homogeneous Lamé Navier equation in the interior,
where the constant eigenstress has zero divergence.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private noncomputable abbrev D := kelvinPartial

private theorem line_partial {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) : HasDerivAt (fun t => f (kelvinTranslate x j t))
      (fderiv ℝ f x (Pi.single j 1)) 0 := by
  have hEq : kelvinTranslate x j = fun t : ℝ => x + t • Pi.single j (1 : ℝ) := by
    funext t k
    simp [kelvinTranslate, Pi.single_apply, smul_eq_mul]
  have hP : HasDerivAt (kelvinTranslate x j) (Pi.single j (1 : ℝ)) 0 := by
    rw [hEq]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : X)).const_add x
  have h₀ : kelvinTranslate x j 0 = x := by rw [hEq]; simp
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP h₀.symm

private theorem mixed_partial {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : X) (j k : Fin 3) : D (D f j) k x = D (D f k) j x := by
  let b (l : Fin 3) : X := Pi.single l 1
  have hF : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  have hD (l : Fin 3) : D f l = fun y => fderiv ℝ f y (b l) :=
    funext fun y => (line_partial (hf.differentiable (by simp) y) l).deriv
  have hDD (l m : Fin 3) : D (D f l) m x = fderiv ℝ (fderiv ℝ f) x (b m) (b l) := by
    rw [hD l]
    calc
      D (fun y => fderiv ℝ f y (b l)) m x =
          fderiv ℝ (fun y => fderiv ℝ f y (b l)) x (b m) :=
        (line_partial (hF.clm_apply (differentiableAt_const (b l))) m).deriv
      _ = fderiv ℝ (fderiv ℝ f) x (b m) (b l) := by
        rw [fderiv_clm_apply hF (differentiableAt_const (b l))]
        simp
  rw [hDD, hDD]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (b k) (b j)

/-- Every interior Cartesian second derivative of the actual Kelvin displacement is zero. -/
theorem eshelby_ellipsoid_kelvin_actual_interior_second_zero (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (hLong : lam + 2 * μ ≠ 0)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : eshelbyConfocalLevel a x 0 < 1)
    (i j k : Fin 3) :
    kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j) k x = 0 := by
  let Ω : Set X := {y | eshelbyConfocalLevel a y 0 < 1}
  have hΩ : IsOpen Ω := by
    apply isOpen_lt _ continuous_const
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun l _ => ((continuous_apply l).pow 2).div_const _
  let u (r : Fin 3) (y : X) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) r
  obtain ⟨g, hg, hEq⟩ :=
    eshelby_ellipsoid_kelvin_interior_continuation a ha lam μ ν hμ hν hLam hLong E
  obtain ⟨S, _, hUniform⟩ :=
    eshelby_ellipsoid_kelvin_actual_uniform_strain a ha lam μ ν hμ hν hLam hLong E
  let v (r : Fin 3) (y : X) := g y r
  have hv (r : Fin 3) : ContDiff ℝ ∞ (v r) := contDiff_pi.mp hg r
  have hV (r : Fin 3) : EqOn (u r) (v r) Ω := fun y hy => (congrFun (hEq y hy) r).symm
  have hA (p q : Fin 3) : EqOn (D (u p) q) (D (v p) q) Ω :=
    eshelby_partial_eqOn hΩ (hV p) q
  have hStrain (p q : Fin 3) : EqOn (fun y => D (v p) q y + D (v q) p y)
      (fun _ => 2 * S p q) Ω := by
    intro y hy
    have h := hUniform y hy p q
    change (D (u p) q y + D (u q) p y) / 2 = S p q at h
    rw [hA p q hy, hA q p hy] at h
    change D (v p) q y + D (v q) p y = 2 * S p q
    linarith only [h]
  have hPartial (p q : Fin 3) : ContDiff ℝ ∞ (D (v p) q) :=
    contDiffOn_univ.mp (eshelby_kelvin_partial_contDiffOn isOpen_univ (hv p).contDiffOn q)
  have hSecond (p q r : Fin 3) : D (D (v p) q) r x + D (D (v q) p) r x = 0 := by
    have h := eshelby_partial_eqOn hΩ (hStrain p q) r hx
    have hLeft : D (fun y => D (v p) q y + D (v q) p y) r x =
        D (D (v p) q) r x + D (D (v q) p) r x := by
      let hp := line_partial ((hPartial p q).differentiable (by simp) x) r
      let hq := line_partial ((hPartial q p).differentiable (by simp) x) r
      change deriv (fun t => D (v p) q (kelvinTranslate x r t) + D (v q) p (kelvinTranslate x r t)) 0 = _
      exact (hp.add hq).deriv.trans (congrArg₂ (· + ·) hp.deriv.symm hq.deriv.symm)
    have hRight : D (fun _ : X => 2 * S p q) r x = 0 := by
      simp [kelvinPartial]
    exact hLeft.symm.trans (h.trans hRight)
  have hZero : D (D (v i) j) k x = 0 := by
    have h₁ := hSecond i j k
    have h₂ := hSecond j k i
    have h₃ := hSecond k i j
    have hj := mixed_partial (hv j) x k i
    have hk := mixed_partial (hv k) x j i
    have hi := mixed_partial (hv i) x k j
    linarith only [h₁, h₂, h₃, hj, hk, hi]
  change D (D (u i) j) k x = 0
  exact (eshelby_partial_eqOn hΩ (hA i j) k hx).trans hZero

/-- In the open interior, the actual Kelvin volume displacement solves the Lamé Navier equation. -/
theorem eshelby_ellipsoid_kelvin_volume_navier_interior (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (hLong : lam + 2 * μ ≠ 0)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : eshelbyConfocalLevel a x 0 < 1)
    (i : Fin 3) :
    μ * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j) j x) +
    (lam + μ) * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) j) j) i x) = 0 := by
  simp only [eshelby_ellipsoid_kelvin_actual_interior_second_zero a ha lam μ ν hμ hν hLam hLong
    E x hx, Finset.sum_const_zero, mul_zero, add_zero]

end Coelestis.Elasticity
