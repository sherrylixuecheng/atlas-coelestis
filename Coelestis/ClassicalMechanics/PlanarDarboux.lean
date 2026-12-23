import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CM-39 · Planar Darboux coordinates for a variable area form

For a smooth density `ρ` on the real plane and a point where `ρ ≠ 0`, the form
`ρ dy ∧ dx` has local canonical coordinates. Keep `q = x` and integrate `ρ`
in the second coordinate to obtain `p`. The fundamental theorem of calculus
gives the pullback identity, and the inverse function theorem gives a local
coordinate change. The density is globally smooth on the plane, but need
only be nonzero at the given point.

This is a two-dimensional coordinate result related to CM-25. The manifold
theorem in arbitrary even dimension requires additional arguments.
-/

namespace Coelestis.ClassicalMechanics

open Set MeasureTheory intervalIntegral
open scoped ContDiff


/-- The triangular coordinate change integrating the area density along vertical lines. -/
noncomputable def planarDarbouxCoordinates (ρ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, ∫ t in 0..z.2, ρ (z.1, t))

private theorem contDiff_planarDarbouxCoordinates
    (ρ : ℝ × ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (planarDarbouxCoordinates ρ) := by
  have integrand : ContDiff ℝ ∞
      (Function.uncurry fun (z : ℝ × ℝ) (t : ℝ) ↦ ρ (z.1, t * z.2)) :=
    hρ.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have smoothIntegral : ContDiff ℝ ∞
      (fun z : ℝ × ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, ρ (z.1, t * z.2)) :=
    integrand.parametric_integral isCompact_Icc Ioc_subset_Icc_self
      ((measure_mono Ioc_subset_Icc_self).trans_lt
        (isCompact_Icc.measure_lt_top : volume (Icc (0 : ℝ) 1) < ⊤)).ne
  convert contDiff_fst.prodMk (contDiff_snd.mul smoothIntegral) using 1
  funext z
  simp only [planarDarbouxCoordinates, Prod.mk.injEq, true_and]
  simpa [integral_of_le zero_le_one, smul_eq_mul] using
    (smul_integral_comp_mul_right (a := 0) (b := 1) (fun t ↦ ρ (z.1, t)) z.2).symm

private theorem fderiv_planarDarbouxCoordinates
    (ρ : ℝ × ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (z v : ℝ × ℝ) :
    fderiv ℝ (planarDarbouxCoordinates ρ) z v =
      (v.1, v.1 * (fderiv ℝ (planarDarbouxCoordinates ρ) z (1, 0)).2 + v.2 * ρ z) := by
  let F := planarDarbouxCoordinates ρ
  have hF : Differentiable ℝ F := (contDiff_planarDarbouxCoordinates ρ hρ).differentiable
    (by simp : ∞ ≠ (0 : WithTop ℕ∞))
  have hfst (u : ℝ × ℝ) : (fderiv ℝ F z u).1 = u.1 := by
    exact congrFun (congrArg DFunLike.coe
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := F z)).comp z
        (hF z).hasFDerivAt).unique (hasFDerivAt_fst (𝕜 := ℝ) (p := z)))) u
  have contSlice : Continuous (fun t : ℝ ↦ ρ (z.1, t)) :=
    hρ.continuous.comp (continuous_const.prodMk continuous_id)
  have hvertical : (fderiv ℝ F z (0, 1)).2 = ρ z := by
    have hline : HasDerivAt (fun t : ℝ ↦ (z.1, t)) (0, 1) z.2 :=
      HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2)
    have hd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := F z)).comp (z.1, z.2)
      (hF z).hasFDerivAt).comp_hasDerivAt z.2 hline
    have hi := integral_hasDerivAt_right (contSlice.intervalIntegrable 0 z.2)
      contSlice.stronglyMeasurable.stronglyMeasurableAtFilter contSlice.continuousAt
    exact hd.unique hi
  have split : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  refine Prod.ext (hfst v) ?_
  change (fderiv ℝ F z v).2 =
    v.1 * (fderiv ℝ F z (1, 0)).2 + v.2 * ρ z
  calc
    (fderiv ℝ F z v).2 =
        (fderiv ℝ F z (v.1 • (1, 0) + v.2 • (0, 1))).2 :=
      congrArg (fun u ↦ (fderiv ℝ F z u).2) split
    _ = _ := by
      simp only [map_add, map_smul, Prod.snd_add]
      change v.1 * (fderiv ℝ F z (1, 0)).2 + v.2 * (fderiv ℝ F z (0, 1)).2 = _
      rw [hvertical]

/-- In the chart `(q, p)`, the pullback of `dp ∧ dq` is `ρ dy ∧ dx`. -/
theorem planar_darboux (ρ : ℝ × ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (a : ℝ × ℝ) (ha : ρ a ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      a ∈ e.source ∧ (e : (ℝ × ℝ) → ℝ × ℝ) = planarDarbouxCoordinates ρ ∧
      ContDiff ℝ ∞ (e : (ℝ × ℝ) → ℝ × ℝ) ∧
      ContDiffOn ℝ ∞ (e.symm : (ℝ × ℝ) → ℝ × ℝ) e.target ∧
      ∀ z v w : ℝ × ℝ,
        (fderiv ℝ e z v).2 * (fderiv ℝ e z w).1 -
          (fderiv ℝ e z v).1 * (fderiv ℝ e z w).2 =
        ρ z * (v.2 * w.1 - v.1 * w.2) := by
  let F := planarDarbouxCoordinates ρ
  have hF : ContDiff ℝ ∞ F := contDiff_planarDarbouxCoordinates ρ hρ
  have hn : ∞ ≠ (0 : WithTop ℕ∞) := by simp
  have invertibleDerivative (z : ℝ × ℝ) (hz : ρ z ≠ 0) :
      ∃ E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt F (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) z := by
    let D := fderiv ℝ F z
    let k := (D (1, 0)).2
    have hD (v : ℝ × ℝ) : D v = (v.1, v.1 * k + v.2 * ρ z) :=
      fderiv_planarDarbouxCoordinates ρ hρ z v
    have hinj : Function.Injective D := by
      intro v w hvw
      rw [hD, hD, Prod.mk.injEq] at hvw
      refine Prod.ext hvw.1 (mul_right_cancel₀ hz ?_)
      exact add_left_cancel (hvw.1 ▸ hvw.2)
    have hsurj : Function.Surjective D := by
      intro w
      refine ⟨(w.1, (w.2 - w.1 * k) / ρ z), ?_⟩
      rw [hD, Prod.mk.injEq]
      simp [hz]
    let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
    have hderiv : HasFDerivAt F (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) z := by
      rw [show (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = D from
        ContinuousLinearEquiv.coe_ofBijective _ _ _]
      exact ((hF.differentiable hn) z).hasFDerivAt
    exact ⟨E, hderiv⟩
  obtain ⟨E, hderiv⟩ := invertibleDerivative a ha
  let chart := hF.contDiffAt.toOpenPartialHomeomorph F hderiv hn
  let s := {z | ρ z ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage hρ.continuous
  let e := chart.restr s
  have he : (e : (ℝ × ℝ) → ℝ × ℝ) = F := rfl
  have hsource : e.source = chart.source ∩ s := chart.restr_source' s hs
  have ha_mem : a ∈ e.source := by
    rw [hsource]
    exact ⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hderiv hn, ha⟩
  refine ⟨e, ha_mem, he, ?_, ?_, ?_⟩
  · rw [he]
    exact hF
  · intro y hy
    have hne : ρ (e.symm y) ≠ 0 :=
      (show e.symm y ∈ chart.source ∩ s from hsource ▸ e.map_target hy).2
    obtain ⟨E', hE'⟩ := invertibleDerivative (e.symm y) hne
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hy (f₀' := E')
    · rw [he]
      exact hE'
    · rw [he]
      exact hF.contDiffAt
  · rw [he]
    intro z v w
    simp only [F, fderiv_planarDarbouxCoordinates ρ hρ z v,
      fderiv_planarDarbouxCoordinates ρ hρ z w]
    ring

end Coelestis.ClassicalMechanics
