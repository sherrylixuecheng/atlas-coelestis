import Coelestis.Elasticity.RiceSmoothContourHomotopy

/-! # Degenerate zero-current flux and the horizontal flux convention. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example (x tangent : ℝ × ℝ) : riceNormalFluxDensity (fun _ => 0) (fun _ => 0) x tangent = 0 := by
  simp [riceNormalFluxDensity]

example (x : ℝ × ℝ) : riceNormalFluxDensity (fun _ => 1) (fun _ => 0) x (0, 1) = 1 := by
  norm_num [riceNormalFluxDensity]

/-- Known answer for a nonconstant current `(P, Q) = (x, -y)` at `(1, 2)` along `(3, 4)`. -/
example : riceNormalFluxDensity (fun x => x.1) (fun x => -x.2) (1, 2) (3, 4) = 10 := by
  norm_num [riceNormalFluxDensity]

/-- Non-vacuity of the homotopy hypotheses: the divergence-free current `(x, -y)`
with derivatives `fst` and `-snd`, and a strip frozen at the point `(1, 2)` (all
strip derivatives zero), satisfy every assumption of the theorem. The strip is
degenerate; a moving closed contour is not exercised here. -/
example :=
  rice_smooth_contour_homotopy_flux (fun x : ℝ × ℝ => x.1) (fun x => -x.2)
    (fun _ => ((1 : ℝ), (2 : ℝ))) (fun _ => 0) (fun _ => 0)
    (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ => -ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => hasFDerivAt_fst) (fun _ => hasFDerivAt_snd.neg)
    (fun _ => hasFDerivAt_const _ _) (fun _ => hasFDerivAt_const _ _)
    (fun _ => hasFDerivAt_const _ _)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ => ⟨rfl, rfl⟩)

/-! ### EA-52: a moving closed contour with nonzero flux

The current `(P, Q) = (x, y)(2 − x² − y²)` has divergence `4(1 − x² − y²)`, which vanishes on
the unit circle and is positive inside it. The strip `Γ(t, s) = (cos(t + 2πs), sin(t + 2πs))`
moves every point of the closed contour along the unit circle as `t` runs over `[0, 1]`
(`Γt ≠ 0`). Both end contours carry the flux `2π`. -/

open Real

private noncomputable def hAng (z : ℝ × ℝ) : ℝ := z.1 + 2 * π * z.2
private noncomputable def hΓ (z : ℝ × ℝ) : ℝ × ℝ := (cos (hAng z), sin (hAng z))
private noncomputable def hΓt (z : ℝ × ℝ) : ℝ × ℝ := (-sin (hAng z), cos (hAng z))
private noncomputable def hΓs (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(2 * π * sin (hAng z)), 2 * π * cos (hAng z))
private def hP (x : ℝ × ℝ) : ℝ := x.1 * (2 - x.1 * x.1 - x.2 * x.2)
private def hQ (x : ℝ × ℝ) : ℝ := x.2 * (2 - x.1 * x.1 - x.2 * x.2)

/-- A Fréchet derivative applied to `(1, 0)` is the derivative along the first coordinate. -/
private lemma fderiv_dir₁ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) {v : F}
    (h : HasDerivAt (fun t => f (t, z.2)) v z.1) : fderiv ℝ f z (1, 0) = v :=
  (hf.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, z.2)) z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).unique h

/-- A Fréchet derivative applied to `(0, 1)` is the derivative along the second coordinate. -/
private lemma fderiv_dir₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) {v : F}
    (h : HasDerivAt (fun s => f (z.1, s)) v z.2) : fderiv ℝ f z (0, 1) = v :=
  (hf.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (z.1, s)) z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).unique h

private lemma hAng_t (z : ℝ × ℝ) : HasDerivAt (fun t => hAng (t, z.2)) 1 z.1 :=
  (hasDerivAt_id' z.1).add_const (2 * π * z.2)

private lemma hAng_s (z : ℝ × ℝ) : HasDerivAt (fun s => hAng (z.1, s)) (2 * π) z.2 := by
  have h := ((hasDerivAt_id' z.2).const_mul (2 * π)).const_add z.1
  rw [mul_one] at h
  exact h

private lemma hΓ_diff (z : ℝ × ℝ) : DifferentiableAt ℝ hΓ z := by
  unfold hΓ hAng; fun_prop
private lemma hΓt_diff (z : ℝ × ℝ) : DifferentiableAt ℝ hΓt z := by
  unfold hΓt hAng; fun_prop
private lemma hΓs_diff (z : ℝ × ℝ) : DifferentiableAt ℝ hΓs z := by
  unfold hΓs hAng; fun_prop
private lemma hP_diff (x : ℝ × ℝ) : DifferentiableAt ℝ hP x := by
  unfold hP; fun_prop
private lemma hQ_diff (x : ℝ × ℝ) : DifferentiableAt ℝ hQ x := by
  unfold hQ; fun_prop

/-- Every hypothesis of the homotopy theorem holds, so the two end fluxes agree; the flux of
the initial contour is the nonzero value `2π`. -/
example :
    (∫ s in (0 : ℝ)..1, riceNormalFluxDensity hP hQ (hΓ (0, s)) (hΓs (0, s))) =
      ∫ s in (0 : ℝ)..1, riceNormalFluxDensity hP hQ (hΓ (1, s)) (hΓs (1, s)) ∧
    (∫ s in (0 : ℝ)..1, riceNormalFluxDensity hP hQ (hΓ (0, s)) (hΓs (0, s))) = 2 * π := by
  constructor
  · refine rice_smooth_contour_homotopy_flux hP hQ hΓ hΓt hΓs
      (fun x => fderiv ℝ hP x) (fun x => fderiv ℝ hQ x)
      (fun z => fderiv ℝ hΓ z) (fun z => fderiv ℝ hΓt z) (fun z => fderiv ℝ hΓs z)
      (fun x => (hP_diff x).hasFDerivAt) (fun x => (hQ_diff x).hasFDerivAt)
      (fun z => (hΓ_diff z).hasFDerivAt) (fun z => (hΓt_diff z).hasFDerivAt)
      (fun z => (hΓs_diff z).hasFDerivAt) ?_ ?_ ?_ ?_ ?_
    · intro z
      refine fderiv_dir₁ (hΓ_diff z) ?_
      show HasDerivAt (fun t => (cos (hAng (t, z.2)), sin (hAng (t, z.2)))) (hΓt z) z.1
      have h := ((hAng_t z).cos).prodMk ((hAng_t z).sin)
      convert h using 1
      simp [hΓt]
    · intro z
      refine fderiv_dir₂ (hΓ_diff z) ?_
      show HasDerivAt (fun s => (cos (hAng (z.1, s)), sin (hAng (z.1, s)))) (hΓs z) z.2
      have h := ((hAng_s z).cos).prodMk ((hAng_s z).sin)
      convert h using 1
      ext <;> simp [hΓs] <;> ring
    · intro z
      rw [fderiv_dir₁ (hΓs_diff z)
          ((((hAng_t z).sin).const_mul (2 * π)).neg.prodMk (((hAng_t z).cos).const_mul (2 * π))),
        fderiv_dir₂ (hΓt_diff z) (((hAng_s z).sin).neg.prodMk ((hAng_s z).cos))]
      ext <;> simp <;> ring
    · intro z
      set w := hΓ z with hw
      have hPx : HasDerivAt (fun t => hP (t, w.2))
          (1 * (2 - w.1 * w.1 - w.2 * w.2) + w.1 * (-(1 * w.1 + w.1 * 1))) w.1 :=
        (hasDerivAt_id' w.1).mul
          ((((hasDerivAt_id' w.1).mul (hasDerivAt_id' w.1)).const_sub 2).sub_const (w.2 * w.2))
      have hQy : HasDerivAt (fun s => hQ (w.1, s))
          (1 * (2 - w.1 * w.1 - w.2 * w.2) + w.2 * (-(1 * w.2 + w.2 * 1))) w.2 :=
        (hasDerivAt_id' w.2).mul
          (((hasDerivAt_id' w.2).mul (hasDerivAt_id' w.2)).const_sub (2 - w.1 * w.1))
      rw [fderiv_dir₁ (hP_diff w) hPx, fderiv_dir₂ (hQ_diff w) hQy, hw]
      simp only [hΓ]
      linear_combination (-4 : ℝ) * cos_sq_add_sin_sq (hAng z)
    · intro t
      simp [hΓ, hΓt, hAng]
  · have hConst : ∀ s : ℝ,
        riceNormalFluxDensity hP hQ (hΓ (0, s)) (hΓs (0, s)) = 2 * π := by
      intro s
      simp only [riceNormalFluxDensity, hP, hQ, hΓ, hΓs]
      linear_combination
        (-(2 * π) * (cos (hAng (0, s)) ^ 2 + sin (hAng (0, s)) ^ 2 - 1)) *
          cos_sq_add_sin_sq (hAng (0, s))
    simp_rw [hConst]
    simp

end Coelestis.Elasticity
