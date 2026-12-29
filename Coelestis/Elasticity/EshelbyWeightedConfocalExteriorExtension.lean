import Coelestis.Elasticity.EshelbyEllipsoidSignedConfocal
import Coelestis.Elasticity.EshelbyWeightedConfocalTail
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# EA-14 · Exterior weighted confocal potentials at the interface

For any fixed power, the lower-cutoff expression is a smooth polynomial
at zero cutoff minus a finite, smoothly parameterized integral. Composing
this continuation with the signed confocal coordinate yields a smooth
local extension of the actual exterior weighted confocal branch. The
weighted formula is from Bollimpalli (2022), §2, Eq. (6),
DOI 10.1093/mnras/stac2153.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ

private theorem fixed_zero_smooth (a : X) (ha : ∀ i, 0 < a i) (m : ℕ) :
    ContDiff ℝ ∞ (fun y : X => eshelbyFixedWeightedConfocalPotential a y m 0) := by
  have hEq (y : X) := (eshelby_fixed_weighted_confocal_polynomial a y ha m 0 le_rfl).2
  simp_rw [hEq]
  have hProd {k : ℕ} (j : Fin k → Fin 3) : ContDiff ℝ ∞ (fun y : X => ∏ i, y (j i) ^ 2) :=
    contDiff_prod fun i _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (j i)).pow 2
  exact contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul
    (ContDiff.sum fun j _ => (hProd j).mul contDiff_const))

private theorem variable_interval_smooth (a : X) (ha : ∀ i, 0 < a i) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun (q : X × ℝ) =>
      ∫ u in (0 : ℝ)..1, eshelbyConfocalWeight a (q.2 * u) *
        eshelbyConfocalDeficit a q.1 (q.2 * u) ^ (m + 1))
      {q : X × ℝ | ∀ i, 0 < a i ^ 2 + q.2} := by
  let U : Set (X × ℝ) := {q : X × ℝ | ∀ i, 0 < a i ^ 2 + q.2}
  have hU : IsOpen U := by
    rw [show U = ⋂ i : Fin 3, {q : X × ℝ | 0 < a i ^ 2 + q.2} by ext q; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_const.add continuous_snd)
  let V := U ×ˢ uIcc (0 : ℝ) 1
  have hDenPos (q : (X × ℝ) × ℝ) (hq : q ∈ V) (i : Fin 3) :
      0 < a i ^ 2 + q.1.2 * q.2 := by
    have ht : 0 ≤ q.2 ∧ q.2 ≤ 1 := by
      have hqU : q.2 ∈ uIcc (0 : ℝ) 1 := hq.2
      simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] using hqU
    have hu : 0 < a i ^ 2 + q.1.2 := hq.1 i
    rcases le_total 0 q.1.2 with hs | hs
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) (mul_nonneg hs ht.1)
    · have hMul : q.1.2 ≤ q.1.2 * q.2 := by
        simpa using mul_le_mul_of_nonpos_left ht.2 hs
      exact hu.trans_le (add_le_add le_rfl hMul)
  have hS : ContDiff ℝ ∞ (fun q : (X × ℝ) × ℝ => q.1.2 * q.2) :=
    (contDiff_snd.comp contDiff_fst).mul contDiff_snd
  have hDen (i : Fin 3) : ContDiffOn ℝ ∞
      (fun q : (X × ℝ) × ℝ => a i ^ 2 + q.1.2 * q.2) V :=
    contDiff_const.contDiffOn.add hS.contDiffOn
  have hWeight : ContDiffOn ℝ ∞
      (fun q : (X × ℝ) × ℝ => eshelbyConfocalWeight a (q.1.2 * q.2)) V := by
    unfold eshelbyConfocalWeight
    exact contDiffOn_prod fun i _ => contDiffOn_const.mul
      ((hDen i).rpow_const_of_ne fun q hq => (hDenPos q hq i).ne')
  have hLevel : ContDiffOn ℝ ∞
      (fun q : (X × ℝ) × ℝ => eshelbyConfocalLevel a q.1.1 (q.1.2 * q.2)) V := by
    unfold eshelbyConfocalLevel
    refine ContDiffOn.sum fun i _ => ?_
    have hc : ContDiff ℝ ∞ (fun q : (X × ℝ) × ℝ => q.1.1 i) :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp (contDiff_fst.comp contDiff_fst)
    exact ((hc.pow 2).contDiffOn).div (hDen i) fun q hq => (hDenPos q hq i).ne'
  rw [contDiffOn_infty]
  intro n
  have hF : ContDiffOn ℝ n (Function.uncurry fun (q : X × ℝ) (u : ℝ) =>
      eshelbyConfocalWeight a (q.2 * u) * eshelbyConfocalDeficit a q.1 (q.2 * u) ^ (m + 1)) V :=
    (hWeight.mul ((contDiffOn_const.sub hLevel).pow (m + 1))).of_le (by simp)
  exact hF.parametric_intervalIntegral hU

/-- The actual exterior weighted confocal potential has a smooth local continuation at the interface. -/
theorem eshelby_weighted_confocal_exterior_extension (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hx : eshelbyConfocalLevel a x 0 = 1) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 → g y = eshelbyWeightedConfocalPotential a y m) := by
  obtain ⟨ψ, hψ, h0, _, hNear⟩ := eshelby_ellipsoid_confocal_signed_extension a x ha hx
  let C : ℝ := (4 * ((m : ℝ) + 1))⁻¹
  let f (y : X) (s : ℝ) := eshelbyConfocalWeight a s * eshelbyConfocalDeficit a y s ^ (m + 1)
  let J (q : X × ℝ) := ∫ u in (0 : ℝ)..1, f q.1 (q.2 * u)
  let U : Set (X × ℝ) := {q : X × ℝ | ∀ i, 0 < a i ^ 2 + q.2}
  let g (y : X) := eshelbyFixedWeightedConfocalPotential a y m 0 - C * (ψ y * J (y, ψ y))
  have hU : IsOpen U := by
    rw [show U = ⋂ i : Fin 3, {q : X × ℝ | 0 < a i ^ 2 + q.2} by ext q; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_const.add continuous_snd)
  have hxU : (x, ψ x) ∈ U := fun i => by simpa only [h0, add_zero] using sq_pos_of_pos (ha i)
  have hJ : ContDiffAt ℝ ∞ J (x, ψ x) :=
    (variable_interval_smooth a ha m).contDiffAt (hU.mem_nhds hxU)
  have hGraph : ContDiffAt ℝ ∞ (fun y : X => (y, ψ y)) x := contDiffAt_id.prodMk hψ
  have hJGraph : ContDiffAt ℝ ∞ (fun y : X => J (y, ψ y)) x :=
    hJ.comp (g := J) (f := fun y : X => (y, ψ y)) x hGraph
  have hTerm : ContDiffAt ℝ ∞ (fun y : X => C * (ψ y * J (y, ψ y))) x :=
    contDiffAt_const.mul (hψ.mul hJGraph)
  refine ⟨g, (fixed_zero_smooth a ha m).contDiffAt.sub hTerm, ?_⟩
  filter_upwards [hNear] with y hy hyEx
  have hEq := hy hyEx
  obtain ⟨ht, _, _⟩ := eshelby_exterior_confocal_parameter_unique a y ha hyEx
  have hS (t : ℝ) :
      t * J (y, t) = ∫ s in (0 : ℝ)..t, f y s := by
    simpa only [J, smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (f := f y) (a := 0) (b := 1) t
  have hA : IntegrableOn (f y) (Ioi 0) :=
    (eshelby_fixed_weighted_confocal_polynomial a y ha m 0 le_rfl).1
  have hTail := intervalIntegral.integral_Ioi_sub_Ioi hA ht.le
  change eshelbyFixedWeightedConfocalPotential a y m 0 - C * (ψ y * J (y, ψ y)) = _
  rw [hEq, hS, ← hTail]
  unfold eshelbyWeightedConfocalPotential eshelbyFixedWeightedConfocalPotential
  simp only [C, f]
  ring

end Coelestis.Elasticity
