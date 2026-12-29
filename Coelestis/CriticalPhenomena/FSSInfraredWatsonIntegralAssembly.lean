import Coelestis.CriticalPhenomena.FSSInfraredReferenceGridAssembly
import Coelestis.CriticalPhenomena.FSSUniformLongRangeOrder

/-!
# CP-18 · The reciprocal dispersion on the FSS momentum torus

In dimension at least three the reciprocal lattice dispersion is integrable
under the actual FSS momentum reference measure. Continuous cutoffs that
vanish near zero allow each truncated integral to be compared with the
uniform finite-grid inverse-Laplacian bound. Monotone convergence then
controls the full reciprocal dispersion by the same constant.

The Lean dispersion is four times the sum of the coordinate
`1 - cos` terms in FSS (3.2). The reference is normalized cube volume
pushed through the angle map, so this reciprocal integral is one quarter
of the paper's integral after shifting the cube of integration by a
periodic change of coordinates.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology BoundedContinuousFunction
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The inverse oriented-bond dispersion is integrable, and its reference
integral is bounded by the uniform finite-grid constant. -/
theorem fss_ir_reference_inv_dispersion_integrable
    {d : ℕ} (hd : 3 ≤ d) [MeasurableSpace Real.Angle] [BorelSpace Real.Angle] :
    Integrable (fun q => (fssIRDispersion q)⁻¹) (fssIRReferenceMeasure d) ∧
      (∫ q, (fssIRDispersion q)⁻¹ ∂fssIRReferenceMeasure d) ≤ fssUniConstant d := by
  classical
  let X := Fin d → Real.Angle
  let D := fssIRDispersion (d := d)
  let ρ := fssIRReferenceMeasure d
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := by
    change CompactSpace (AddCircle (2 * Real.pi))
    infer_instance
  letI : IsProbabilityMeasure ρ := fss_infrared_reference_isProbabilityMeasure d
  have hD : Continuous D := by
    have hTerm (j : Fin d) : Continuous (fun q : X => 1 - Real.Angle.cos (q j)) :=
      continuous_const.sub (Real.Angle.continuous_cos.comp (continuous_apply j))
    unfold D fssIRDispersion
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ => hTerm j)
  have hD0 : D 0 = 0 := by simp [D, fssIRDispersion]
  have hNonneg (q : X) : 0 ≤ D q := by
    change 0 ≤ 4 * ∑ j, (1 - Real.Angle.cos (q j))
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_)
    induction (q j) using Real.Angle.induction_on with
    | _ x => simpa only [Real.Angle.cos_coe] using Real.cos_le_one x
  let cut (n : ℕ) (q : X) := min 1 (max 0 ((n : ℝ) * D q - 1))
  have hCut (n : ℕ) : Continuous (cut n) :=
    continuous_const.min (continuous_const.max ((continuous_const.mul hD).sub continuous_const))
  have hCutZero (n : ℕ) (q : X) (hq : (n : ℝ) * D q < 1) : cut n q = 0 := by
    simp [cut, max_eq_left (sub_nonpos.mpr hq.le)]
  have hCutNonneg (n : ℕ) (q : X) : 0 ≤ cut n q :=
    le_min zero_le_one (le_max_left _ _)
  have hCutLe (n : ℕ) (q : X) : cut n q ≤ 1 := min_le_left _ _
  let f (n : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨cut n, hCut n⟩
  let g (n : ℕ) (q : X) := cut n q * (D q)⁻¹
  have hg (n : ℕ) : Continuous (g n) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    by_cases hq : D q = 0
    · have hNear : {x : X | (n : ℝ) * D x < 1} ∈ 𝓝 q := by
        refine (isOpen_lt (continuous_const.mul hD) continuous_const).mem_nhds ?_
        change (n : ℝ) * D q < 1
        simp [hq]
      exact continuousAt_const.congr (by
        filter_upwards [hNear] with x hx
        change 0 = cut n x * (D x)⁻¹
        rw [hCutZero n x hx, zero_mul])
    · exact (hCut n).continuousAt.mul (hD.continuousAt.inv₀ hq)
  have hAway (n : ℕ) : (0 : X) ∉ tsupport (fun q => f n q) := by
    let K : Set X := {q | 1 ≤ (n : ℝ) * D q}
    have hK : IsClosed K := isClosed_le continuous_const (continuous_const.mul hD)
    have hSub : Function.support (fun q => f n q) ⊆ K := by
      intro q hq
      by_contra hn
      have hSmall : (n : ℝ) * D q < 1 := lt_of_not_ge hn
      exact hq (hCutZero n q hSmall)
    intro h0
    have hc := closure_minimal hSub hK h0
    change (1 : ℝ) ≤ (n : ℝ) * D 0 at hc
    norm_num [hD0] at hc
  have hGrid (n : ℕ) : (∫ q, g n q ∂ρ) ≤ fssUniConstant d := by
    have hLimit := fss_infrared_reference_grid_tendsto (2 : ℝ) id tendsto_id (f n) (hAway n)
    simp only [id_eq, show (2 : ℝ) / 2 = 1 by norm_num, one_div] at hLimit
    apply le_of_tendsto' hLimit
    intro l
    let L := fssIVSide l
    have hEven : Even L := ⟨l + 2, by dsimp [L, fssIVSide]; omega⟩
    have hSide : 2 < L := by dsimp [L, fssIVSide]; omega
    haveI : NeZero L := ⟨by omega⟩
    let v : ℝ := Fintype.card (Fin d → ZMod L)
    have hEigen (p : Fin d → ZMod L) : fssUniEigenvalue p = D (fssIRGridMomentum p) := by
      change fssFIEigenvalue p = _
      rw [fssFIEigenvalue_eq_of_two_lt hSide]
      simp only [D, fssIRDispersion, fssIRGridMomentum, Real.Angle.cos_coe, fssFIAngle]
    have hEigenZero : fssUniEigenvalue (0 : Fin d → ZMod L) = 0 := by
      have hz : fssIRGridMomentum (0 : Fin d → ZMod L) = 0 := by
        funext j
        simp [fssIRGridMomentum, fssFIAngle]
      rw [hEigen, hz, hD0]
    change (∑ p : Fin d → ZMod L, g n (fssIRGridMomentum p) / v) ≤ fssUniConstant d
    calc
      _ ≤ ∑ p : Fin d → ZMod L, (D (fssIRGridMomentum p))⁻¹ / v := by
        refine Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (by positivity)
        calc
          g n (fssIRGridMomentum p) ≤ 1 * (D (fssIRGridMomentum p))⁻¹ :=
            mul_le_mul_of_nonneg_right (hCutLe n _) (inv_nonneg.mpr (hNonneg _))
          _ = _ := one_mul _
      _ = 1 / v * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssUniEigenvalue p := by
        simp_rw [← hEigen, ← one_div]
        rw [← Finset.sum_div, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin d → ZMod L)),
          hEigenZero, div_zero, add_zero]
        ring
      _ ≤ _ := fssUni_infraredSum_le hd hEven hSide
  let G (n : ℕ) (q : X) := ENNReal.ofReal (g n q)
  have hG (n : ℕ) : Measurable (G n) := ENNReal.measurable_ofReal.comp (hg n).measurable
  have hG_nonneg (n : ℕ) (q : X) : 0 ≤ g n q :=
    mul_nonneg (hCutNonneg n q) (inv_nonneg.mpr (hNonneg q))
  have hMono : Monotone G := by
    intro m n hmn q
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hNonneg q))
    exact min_le_min_left _ (max_le_max_left _ (sub_le_sub_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (hNonneg q)) _))
  have hSup (q : X) : (⨆ n, G n q) = ENNReal.ofReal ((D q)⁻¹) := by
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
    · exact (mul_le_mul_of_nonneg_right (hCutLe n q) (inv_nonneg.mpr (hNonneg q))).trans_eq
        (one_mul _)
    · by_cases hq : D q = 0
      · simp [hq]
      · have hPos := lt_of_le_of_ne (hNonneg q) (Ne.symm hq)
        obtain ⟨n, hn⟩ := exists_nat_ge ((2 : ℝ) / D q)
        have hLarge : 2 ≤ (n : ℝ) * D q := (div_le_iff₀ hPos).mp hn
        have hOne : cut n q = 1 :=
          min_eq_left (le_trans (by linarith : (1 : ℝ) ≤ (n : ℝ) * D q - 1) (le_max_right _ _))
        exact le_iSup_of_le n (by simp [G, g, hOne])
  have hBound : (∫⁻ q, ENNReal.ofReal ((D q)⁻¹) ∂ρ) ≤ ENNReal.ofReal (fssUniConstant d) := by
    simp_rw [← hSup]
    rw [lintegral_iSup hG hMono]
    refine iSup_le fun n => ?_
    have hInt : Integrable (g n) ρ :=
      (hg n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫⁻ q, ENNReal.ofReal (g n q) ∂ρ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (hG_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hGrid n)
  have hInvNonneg : 0 ≤ᵐ[ρ] (fun q => (D q)⁻¹) :=
    ae_of_all _ fun q => inv_nonneg.mpr (hNonneg q)
  have hInvInt : Integrable (fun q => (D q)⁻¹) ρ :=
    (lintegral_ofReal_ne_top_iff_integrable hD.measurable.inv.aestronglyMeasurable
      hInvNonneg).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  refine ⟨hInvInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInvInt hInvNonneg] at hBound
  have hConst : 0 ≤ fssUniConstant d := by unfold fssUniConstant; positivity
  exact (ENNReal.ofReal_le_ofReal_iff hConst).mp hBound

end Coelestis.CriticalPhenomena
