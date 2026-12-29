import Coelestis.CriticalPhenomena.FSSInfraredSpectralLimitAssembly
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# CP-18 · Convergence of the infrared reference grid

The normalized reference measure is the image of Lebesgue measure on the half-open
unit cube under the coordinate map that multiplies by 2π and takes the angle
class. The finite grids are the momenta in `fssIRGridMomentum` on the even
periodic boxes. A continuous test with support away from zero cancels the
singularity of the reciprocal dispersion. The uniform grid averages of the
weighted test converge to its integral against this reference measure.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bornology Filter MeasureTheory Set Submodule Topology BoundedContinuousFunction
open scoped Pointwise

namespace Coelestis.CriticalPhenomena

/-- The angular image of the cube that supplies one period in each coordinate. -/
noncomputable def fssIRUnitMomentum {d : ℕ} (x : Fin d → ℝ) : Fin d → Real.Angle :=
  fun j => ((2 * Real.pi * x j : ℝ) : Real.Angle)

/-- Reference measure on the momentum torus, defined by pushforward of unit-cube volume. -/
noncomputable def fssIRReferenceMeasure (d : ℕ) [MeasurableSpace Real.Angle] :
    Measure (Fin d → Real.Angle) :=
  Measure.map fssIRUnitMomentum
    (volume.restrict (Set.pi Set.univ fun _ : Fin d => Ico (0 : ℝ) 1))

private theorem fssIRUnitMomentum_continuous {d : ℕ} :
    Continuous (fssIRUnitMomentum (d := d)) := by
  refine continuous_pi fun j => Real.Angle.continuous_coe.comp ?_
  exact continuous_const.mul (continuous_apply j)

private theorem fssIRAngle_secondCountable : SecondCountableTopology Real.Angle := by
  change SecondCountableTopology (AddCircle (2 * Real.pi))
  unfold AddCircle
  infer_instance

/-- The pushforward reference measure has total mass one. -/
theorem fss_infrared_reference_isProbabilityMeasure
    (d : ℕ) [MeasurableSpace Real.Angle] [BorelSpace Real.Angle] :
    IsProbabilityMeasure (fssIRReferenceMeasure d) := by
  letI := fssIRAngle_secondCountable
  constructor
  rw [fssIRReferenceMeasure,
    Measure.map_apply fssIRUnitMomentum_continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, volume_pi_pi]
  simp [Real.volume_Ico]

private theorem fssIRWeightedTest_continuous {d : ℕ} (β : ℝ)
    (f : (Fin d → Real.Angle) →ᵇ ℝ) (hAway : 0 ∉ tsupport (fun q => f q)) :
    Continuous (fun q => f q * (2 / β / fssIRDispersion q)) := by
  have hDisp : Continuous (fssIRDispersion (d := d)) := by
    have hTerm (j : Fin d) : Continuous (fun q : Fin d → Real.Angle => 1 - Real.Angle.cos (q j)) :=
      continuous_const.sub (Real.Angle.continuous_cos.comp (continuous_apply j))
    unfold fssIRDispersion
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ => hTerm j)
  have hCos (θ : Real.Angle) : Real.Angle.cos θ ≤ 1 := by
    induction θ using Real.Angle.induction_on with
    | _ x => simpa only [Real.Angle.cos_coe] using Real.cos_le_one x
  refine continuous_iff_continuousAt.mpr fun q => ?_
  by_cases hq : q = 0
  · subst q
    have hNear : (tsupport (fun q => f q))ᶜ ∈ 𝓝 (0 : Fin d → Real.Angle) :=
      (isClosed_tsupport (fun q => f q)).isOpen_compl.mem_nhds hAway
    refine Filter.EventuallyEq.continuousAt (y := (0 : ℝ)) ?_
    filter_upwards [hNear] with q hq
    have hfq : f q = 0 := by
      by_contra h
      exact hq (subset_closure (show q ∈ Function.support (fun q => f q) from h))
    rw [hfq, zero_mul]
  · have hNonzero : fssIRDispersion q ≠ 0 := by
      intro hZero
      apply hq
      have hSum : (∑ j : Fin d, (1 - Real.Angle.cos (q j))) = 0 := by
        unfold fssIRDispersion at hZero
        linarith only [hZero]
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (hCos (q i)))).mp hSum j (Finset.mem_univ j)
      have hEq : Real.Angle.cos (q j) = Real.Angle.cos 0 := by
        rw [Real.Angle.cos_zero]
        linarith only [hj]
      simpa only [neg_zero, or_self, Pi.zero_apply] using
        Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hEq
    exact f.continuous.continuousAt.mul (continuousAt_const.div hDisp.continuousAt hNonzero)

private theorem fssIRGrid_sum_eq_lattice_sum {d n : ℕ} [NeZero n]
    (g : (Fin d → Real.Angle) → ℝ) :
    (∑ p : Fin d → ZMod n, g (fssIRGridMomentum p) / (Fintype.card (Fin d → ZMod n) : ℝ)) =
      (∑' x : ↑((Set.pi Set.univ fun _ : Fin d => Ico (0 : ℝ) 1) ∩
        (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))), g (fssIRUnitMomentum x)) /
        (n : ℝ) ^ Fintype.card (Fin d) := by
  let s := Set.pi Set.univ fun _ : Fin d => Ico (0 : ℝ) 1
  let lattice := span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))
  let grid := s ∩ (n : ℝ)⁻¹ • lattice
  have hN : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_neZero n
  let point (p : Fin d → ZMod n) : Fin d → ℝ := fun j => (p j).val / (n : ℝ)
  let embed (p : Fin d → ZMod n) : grid := ⟨point p, by
    change point p ∈ s ∧ point p ∈ (n : ℝ)⁻¹ • lattice
    constructor
    · intro j _
      change 0 ≤ (p j).val / (n : ℝ) ∧ (p j).val / (n : ℝ) < 1
      exact ⟨by positivity, (div_lt_one hN).2 (by exact_mod_cast ZMod.val_lt (p j))⟩
    · apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
      intro j
      refine ⟨(p j).val, ?_⟩
      change ((p j).val : ℝ) = (n : ℝ) * ((p j).val / (n : ℝ))
      rw [mul_comm, div_mul_cancel₀ _ hN.ne']
    ⟩
  have hInjective : Function.Injective embed := by
    intro p r he
    funext j
    have hj : (p j).val / (n : ℝ) = (r j).val / (n : ℝ) :=
      congrArg (fun x : grid => (x : Fin d → ℝ) j) he
    have hVal : (p j).val = (r j).val := by
      exact_mod_cast (div_left_inj₀ hN.ne').mp hj
    rw [← ZMod.natCast_zmod_val (p j), ← ZMod.natCast_zmod_val (r j), hVal]
  have hSurjective : Function.Surjective embed := by
    intro x
    have hx : ∀ j, 0 ≤ (x : Fin d → ℝ) j ∧ (x : Fin d → ℝ) j < 1 :=
      fun j => x.property.1 j (Set.mem_univ j)
    let a : Fin d → ℤ := fun j =>
      ((BoxIntegral.unitPartition.mem_smul_span_iff.mp x.property.2) j).choose
    have ha (j : Fin d) : ((a j) : ℝ) = (n : ℝ) * (x : Fin d → ℝ) j :=
      ((BoxIntegral.unitPartition.mem_smul_span_iff.mp x.property.2) j).choose_spec
    have ha₀ (j : Fin d) : 0 ≤ a j := by
      exact_mod_cast (show 0 ≤ (a j : ℝ) by rw [ha]; exact mul_nonneg hN.le (hx j).1)
    have haₙ (j : Fin d) : (a j).toNat < n := by
      have hlt : (a j : ℝ) < (n : ℝ) := by
        rw [ha]
        simpa only [mul_one] using mul_lt_mul_of_pos_left (hx j).2 hN
      have hi : a j < (n : ℤ) := by exact_mod_cast hlt
      exact_mod_cast (show ((a j).toNat : ℤ) < (n : ℤ) by rwa [Int.toNat_of_nonneg (ha₀ j)])
    refine ⟨fun j => ((a j).toNat : ZMod n), Subtype.ext (funext fun j => ?_)⟩
    change (((a j).toNat : ZMod n).val : ℝ) / (n : ℝ) = (x : Fin d → ℝ) j
    rw [ZMod.val_natCast_of_lt (haₙ j)]
    have hCast : ((a j).toNat : ℝ) = (a j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (ha₀ j)
    rw [hCast, ha, mul_comm]
    exact mul_div_cancel_right₀ _ hN.ne'
  let e := Equiv.ofBijective embed ⟨hInjective, hSurjective⟩
  have hPoint (p : Fin d → ZMod n) : fssIRUnitMomentum (e p : Fin d → ℝ) = fssIRGridMomentum p := by
    funext j
    change ((2 * Real.pi * ((p j).val / (n : ℝ)) : ℝ) : Real.Angle) =
      (fssFIAngle (p j) : Real.Angle)
    rw [fssFIAngle, ← mul_div_assoc]
  rw [← Finset.sum_div, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  change (∑ p, g (fssIRGridMomentum p)) / (n : ℝ) ^ Fintype.card (Fin d) =
    (∑' x : grid, g (fssIRUnitMomentum x)) / (n : ℝ) ^ Fintype.card (Fin d)
  rw [← e.tsum_eq (fun x : grid => g (fssIRUnitMomentum x))]
  simp only [hPoint, tsum_fintype]

/-- The reference integral in the infrared spectral limit is the limit of the
actual finite momentum-grid averages. -/
theorem fss_infrared_reference_grid_tendsto
    {d : ℕ} [MeasurableSpace Real.Angle] [BorelSpace Real.Angle]
    (β : ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (f : (Fin d → Real.Angle) →ᵇ ℝ) (hAway : 0 ∉ tsupport (fun q => f q)) :
    Tendsto (fun n => ∑ p : Fin d → ZMod (fssIVSide (φ n)),
      (f (fssIRGridMomentum p) * (2 / β / fssIRDispersion (fssIRGridMomentum p))) /
        (Fintype.card (Fin d → ZMod (fssIVSide (φ n))) : ℝ))
      atTop (𝓝 (∫ q, f q * (2 / β / fssIRDispersion q) ∂(fssIRReferenceMeasure d))) := by
  letI := fssIRAngle_secondCountable
  let g (q : Fin d → Real.Angle) : ℝ := f q * (2 / β / fssIRDispersion q)
  have hg : Continuous g := fssIRWeightedTest_continuous β f hAway
  let s := Set.pi Set.univ fun _ : Fin d => Ico (0 : ℝ) 1
  have hsBounded : IsBounded s :=
    Bornology.IsBounded.pi fun _ => (Metric.isBounded_Icc (0 : ℝ) 1).subset Ico_subset_Icc_self
  have hsMeas : MeasurableSet s := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hsOrd : s.OrdConnected := Set.ordConnected_pi fun _ _ => inferInstance
  have hGridLimit := tendsto_tsum_div_pow_atTop_integral s (g ∘ fssIRUnitMomentum)
    (hg.comp fssIRUnitMomentum_continuous) hsBounded hsMeas hsOrd.null_frontier
  have hSide : Tendsto (fun n => fssIVSide (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => show φ n ≤ fssIVSide (φ n) from by unfold fssIVSide; omega) hφ
  have hMeasure : (∫ x in s, g (fssIRUnitMomentum x)) = ∫ q, g q ∂(fssIRReferenceMeasure d) := by
    exact (integral_map fssIRUnitMomentum_continuous.measurable.aemeasurable
      hg.measurable.aestronglyMeasurable).symm
  rw [← hMeasure]
  exact (hGridLimit.comp hSide).congr' (Eventually.of_forall fun n =>
    (fssIRGrid_sum_eq_lattice_sum (n := fssIVSide (φ n)) g).symm)

end Coelestis.CriticalPhenomena
