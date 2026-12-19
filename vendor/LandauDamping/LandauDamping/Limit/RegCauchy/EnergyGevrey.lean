import LandauDamping.Limit.GlobalData.EnergyDeriv
import LandauDamping.Limit.GlobalData.GevWindowRhs
import LandauDamping.Limit.CauchyRepair.EnergyLocal

/-!
# Fixed-scale Gevrey domination for Sobolev energy differentiation

The regularized construction supplies local Gevrey envelopes before the uniform bootstrap.
Their constants may depend on both scales and the time window: dominated differentiation
requires uniformity on that window, not uniformity in the regularization scale.

The polynomial Sobolev weight is absorbed using the existing same-exponent radius-gap
estimate at radius zero. This supplies the actual integrable majorant and both finiteness
premises of the energy differentiation theorem, rather than carrying them as new licences.
Source implementation; Lean validation is deferred.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal Topology

noncomputable section
variable {d : ℕ}

/-- A positive local Gevrey radius absorbs any fixed Sobolev energy weight. The constant
is selected before the two coefficient fields and time. -/
theorem exists_bound_energyDeriv_of_gevBound (P : LDParameters d) (q : ℝ)
    {lam0 G : ℝ} (hlam : 0 < lam0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : ℝ → MixedCoeffField d d) (F : MixedCoeffField d d)
      (s : ℝ), GevBound lam0 P.s G (h s) → GevBound lam0 P.s G F →
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
        |energyDeriv q h F s k eta| ≤
          K * Real.exp (-(lam0 / 2 * mixedBracket k eta ^ P.s)) := by
  obtain ⟨C, hC, hb⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P
      (r := q) (mu := 0) hlam G
  refine ⟨2 * (C * C), by positivity, ?_⟩
  intro h F s hh hF k eta
  let E : ℝ := Real.exp (-(lam0 / 4 * mixedBracket k eta ^ P.s))
  have hw : sobolevGevreyWeight q 0 P.s k eta = sobolevWeight q k eta := by
    simp [sobolevGevreyWeight, sobolevWeight]
  have hh' : sobolevWeight q k eta * ‖h s k eta‖ ≤ C * E := by
    simpa only [hw, sub_zero, E] using hb (h s) hh k eta
  have hF' : sobolevWeight q k eta * ‖F k eta‖ ≤ C * E := by
    simpa only [hw, sub_zero, E] using hb F hF k eta
  have hw0 : 0 ≤ sobolevWeight q k eta := (sobolevWeight_pos q k eta).le
  have hprod := mul_le_mul hh' hF' (mul_nonneg hw0 (norm_nonneg _))
    (mul_nonneg hC (Real.exp_pos _).le)
  have hre : |((starRingEnd ℂ) (h s k eta) * F k eta).re| ≤
      ‖h s k eta‖ * ‖F k eta‖ := by
    calc
      _ ≤ ‖(starRingEnd ℂ) (h s k eta) * F k eta‖ := Complex.abs_re_le_norm _
      _ = _ := by rw [norm_mul, Complex.norm_conj]
  have hEE : E * E = Real.exp (-(lam0 / 2 * mixedBracket k eta ^ P.s)) := by
    dsimp [E]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |energyDeriv q h F s k eta| =
        (2 * sobolevWeight q k eta ^ 2) *
          |((starRingEnd ℂ) (h s k eta) * F k eta).re| := by
      rw [energyDeriv, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 * sobolevWeight q k eta ^ 2) * (‖h s k eta‖ * ‖F k eta‖) :=
      mul_le_mul_of_nonneg_left hre (by positivity)
    _ = 2 * ((sobolevWeight q k eta * ‖h s k eta‖) *
        (sobolevWeight q k eta * ‖F k eta‖)) := by ring
    _ ≤ 2 * ((C * E) * (C * E)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = (2 * (C * C)) * Real.exp (-(lam0 / 2 * mixedBracket k eta ^ P.s)) := by
      rw [← hEE]
      ring

/-- Differentiate the squared Sobolev norm using only the local Gevrey envelopes of the
curve and its pointwise derivative. Measurability of the derivative, weighted finiteness,
and the integrable frequency dominator are all derived here. -/
theorem sq_sobolevNormQ_hasDerivAt_of_gevBound (P : LDParameters d) (q : ℝ)
    {h Fs : ℝ → MixedCoeffField d d} {t rad lam0 G : ℝ}
    (hrad : 0 < rad) (hlam : 0 < lam0)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable (mixedCoeffUncurry (h s)) (coeffMeasure d d))
    (hgev : ∀ s ∈ Set.Ioo (t - rad) (t + rad), GevBound lam0 P.s G (h s))
    (hgevF : ∀ s ∈ Set.Ioo (t - rad) (t + rad), GevBound lam0 P.s G (Fs s))
    (hderiv : ∀ s ∈ Set.Ioo (t - rad) (t + rad), ∀ (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun u => h u k eta) (Fs s k eta) s) :
    HasDerivAt (fun s => sobolevNormQ q (mixedCoeffUncurry (h s)) ^ 2)
      (2 * (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q (Fs t))).re) t := by
  have ht : t ∈ Set.Ioo (t - rad) (t + rad) := ⟨by linarith, by linarith⟩
  have hFm := aestronglyMeasurable_of_slope hmeas (hderiv t ht)
  -- The zero-radius Gevrey weight *is* the Sobolev weight, but it occurs unapplied as the
  -- weight argument of `weightedCoeffSq`, so the identification has to be made at the level
  -- of functions before it can be rewritten.
  have hwfun : sobolevGevreyWeight (d := d) (n := d) q 0 P.s = sobolevWeight q := by
    funext k eta
    rw [sobolevGevreyWeight_lam_zero, sobolevWeight_apply]
  have hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (h t)) ≠ ⊤ := by
    simpa only [hwfun] using
      weightedCoeffSq_ne_top_of_gevBound_sameExponent P (r := q) (mu := 0)
        hlam (hgev t ht)
  have hFfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Fs t)) ≠ ⊤ := by
    simpa only [hwfun] using
      weightedCoeffSq_ne_top_of_gevBound_sameExponent P (r := q) (mu := 0)
        hlam (hgevF t ht)
  obtain ⟨K, hK, hb⟩ := exists_bound_energyDeriv_of_gevBound P q (G := G) hlam
  exact sq_sobolevNormQ_hasDerivAt_local q h (Fs t) Fs hrad rfl
    (fun s _ => hmeas s) hFm hfin hFfin hderiv
    (fun p => K * Real.exp (-(lam0 / 2 * mixedBracket p.1 p.2 ^ P.s)))
    (integrable_const_mul_exp_neg_mixedBracket_rpow hK (by linarith) (s_pos P))
    (fun s hs p => hb h (Fs s) s (hgev s hs) (hgevF s hs) p.1 p.2)

/-- The two-scale difference energy has its expected derivative at positive time. The two
window-envelope premises are exactly the already constructed outputs of
`gevWindowRhs_of_solution`; they need not use the same radius or the same constant. -/
theorem regProfileDifference_energy_hasDerivAt (P : LDParameters d) (q : ℝ)
    {eps eps' : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W)
    (hgev : ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound l P.s G (S.a s alpha) ∧
          GevBound l P.s G (regProfileRhs eps W S.f0 s (S.a s) alpha))
    (hgev' : ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound l P.s G (S'.a s alpha) ∧
          GevBound l P.s G (regProfileRhs eps' W S'.f0 s (S'.a s) alpha))
    {t : ℝ} (ht : 0 < t) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    HasDerivAt (fun s => sobolevNormQ q
        (mixedCoeffUncurry (S.a s alpha - S'.a s alpha)) ^ 2)
      (2 * (coeffPairing (sobolevMulCoeff q (S.a t alpha - S'.a t alpha))
        (sobolevMulCoeff q (regProfileRhs eps W S.f0 t (S.a t) alpha -
          regProfileRhs eps' W S'.f0 t (S'.a t) alpha))).re) t := by
  obtain ⟨l, G, hl, hb⟩ := hgev (t + 1)
  obtain ⟨l', G', hl', hb'⟩ := hgev' (t + 1)
  let rad : ℝ := min t 1
  have hrad : 0 < rad := lt_min ht one_pos
  have hrt : rad ≤ t := min_le_left _ _
  have hr1 : rad ≤ 1 := min_le_right _ _
  have hwin : ∀ s ∈ Set.Ioo (t - rad) (t + rad), s ∈ Set.Icc (0 : ℝ) (t + 1) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmin : 0 < min l l' := lt_min
    (lt_trans (lam_pos P 0) hl) (lt_trans (lam_pos P 0) hl')
  apply sq_sobolevNormQ_hasDerivAt_of_gevBound P q
    (h := fun s => S.a s alpha - S'.a s alpha)
    (Fs := fun s => regProfileRhs eps W S.f0 s (S.a s) alpha -
      regProfileRhs eps' W S'.f0 s (S'.a s) alpha)
    (lam0 := min l l') (G := G + G') hrad hmin
  · intro s
    exact (S.hmeas s alpha).sub (S'.hmeas s alpha)
  · intro s hs
    exact (GevBound.mono_radius (min_le_left l l') (s_pos P).le
      (hb s (hwin s hs) alpha halpha).1).sub
      (GevBound.mono_radius (min_le_right l l') (s_pos P).le
        (hb' s (hwin s hs) alpha halpha).1)
  · intro s hs
    exact (GevBound.mono_radius (min_le_left l l') (s_pos P).le
      (hb s (hwin s hs) alpha halpha).2).sub
      (GevBound.mono_radius (min_le_right l l') (s_pos P).le
        (hb' s (hwin s hs) alpha halpha).2)
  · intro s hs k eta
    simpa only [Pi.sub_def, regProfileRhs_apply] using
      (S.heqn s (hwin s hs).1 alpha halpha k eta).sub
        (S'.heqn s (hwin s hs).1 alpha halpha k eta)

end
end Limit
end LandauDamping
