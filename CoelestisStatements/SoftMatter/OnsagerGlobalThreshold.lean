import CoelestisStatements.SoftMatter.OnsagerDiluteGlobalMinimum

/-!
# PS-13 · Global isotropic threshold for the centered Onsager functional

The free energy relative to isotropy is entropy minus coupling times the
interaction gain. The infimum of entropy divided by positive gain gives
the exact interval of couplings on which isotropy is globally minimizing.
The dilute bound gives a positive lower endpoint for the threshold, and
any strict ordered trial gives a strict upper bound. The infimum argument
requires neither a restriction to quadrupole trials nor a compactness
assumption. Attainment by a distinct density at the threshold requires
additional analysis.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- One threshold controls all competitors in an entropy-minus-interaction model. -/
theorem onsager_global_threshold_from_gain {A : Type*} (entropy gain : A → ℝ)
    (low trial : ℝ) (hTrial : 0 < trial)
    (hEntropy : ∀ x, 0 ≤ entropy x) (hDilute : ∀ x, low * gain x ≤ entropy x)
    (hBetter : ∃ x, entropy x < trial * gain x) :
    ∃ threshold : ℝ, low ≤ threshold ∧ threshold < trial ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ x, 0 ≤ entropy x - c * gain x) ↔ c ≤ threshold) := by
  let R : Set ℝ := {r | ∃ x, 0 < gain x ∧ r = entropy x / gain x}
  obtain ⟨x, hx⟩ := hBetter
  have hG : 0 < gain x := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hTrial.le h).trans (hEntropy x))) hx
  have hR : R.Nonempty := ⟨_, x, hG, rfl⟩
  have hLower : ∀ r ∈ R, low ≤ r := by
    rintro r ⟨y, hy, rfl⟩
    exact (le_div_iff₀ hy).mpr (hDilute y)
  have hBdd : BddBelow R := ⟨low, hLower⟩
  refine ⟨sInf R, le_csInf hR hLower, ?_, ?_⟩
  · exact (csInf_le hBdd ⟨x, hG, rfl⟩).trans_lt ((div_lt_iff₀ hG).mpr hx)
  · intro c hc
    constructor
    · intro h
      apply le_csInf hR
      rintro r ⟨y, hy, rfl⟩
      exact (le_div_iff₀ hy).mpr (sub_nonneg.mp (h y))
    · intro ht y
      apply sub_nonneg.mpr
      by_cases hy : 0 < gain y
      · apply (le_div_iff₀ hy).mp
        exact ht.trans (csInf_le hBdd ⟨y, hy, rfl⟩)
      · exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hy)).trans (hEntropy y)

/-- Normalized nonnegative densities for which the relative entropy is finite. -/
def OnsagerFiniteEntropyDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  {f : X → ℝ // (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = 1 ∧
    Integrable (fun x => f x * Real.log (f x) - f x + 1) μ}

/-- The isotropic threshold for all finite-entropy densities of a bounded centered model. -/
theorem onsager_density_global_threshold {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (K : X × X → ℝ) (B trial : ℝ)
    (hB : 0 < B) (hTrial : 0 < trial)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBound : ∀ z, |K z| ≤ B) :
    let E := fun f : OnsagerFiniteEntropyDensity μ =>
      ∫ x, f.val x * Real.log (f.val x) - f.val x + 1 ∂μ
    let G := fun f : OnsagerFiniteEntropyDensity μ =>
      -(∫ z, K z * ((f.val z.1 - 1) * (f.val z.2 - 1)) ∂(μ.prod μ))
    (∃ f, E f < trial * G f) →
    ∃ threshold : ℝ, 1 / (4 * B) ≤ threshold ∧ threshold < trial ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ f, 0 ≤ E f - c * G f) ↔ c ≤ threshold) := by
  dsimp only
  intro hBetter
  refine onsager_global_threshold_from_gain _ _ _ _ hTrial ?_ ?_ hBetter
  · intro f
    apply integral_nonneg
    intro x
    exact (sq_nonneg _).trans (onsager_entropy_hellinger_le (f.val x) (f.property.1 x))
  · intro f
    have h := onsager_dilute_global_minimum μ f.val K (1 / (4 * B)) B
      (by positivity) hB.le f.property.1 f.property.2.1 f.property.2.2.1
      f.property.2.2.2 hK hBound
    have hCancel : 1 - 4 * (1 / (4 * B)) * B = 0 := by
      field_simp [hB.ne']
      <;> ring
    rw [hCancel, zero_mul] at h
    linarith only [h]

/-- Compactness away from isotropy and a local ratio bound suffice for coexistence. -/
theorem onsager_coexistence_of_compact_gain {A : Type*} [TopologicalSpace A]
    (entropy gain : A → ℝ) (S : Set A) (trial : ℝ)
    (hEntropy : ∀ x, 0 ≤ entropy x) (hCompact : IsCompact S)
    (hGain : ∀ x ∈ S, 0 < gain x)
    (hRatio : LowerSemicontinuousOn (fun x => entropy x / gain x) S)
    (hOutside : ∀ x ∉ S, trial * gain x ≤ entropy x)
    (hBetter : ∃ x, entropy x < trial * gain x) :
    ∃ (threshold : ℝ) (y : A), y ∈ S ∧ 0 ≤ threshold ∧ threshold < trial ∧
      entropy y - threshold * gain y = 0 ∧
      (∀ x, 0 ≤ entropy x - threshold * gain x) ∧
      (∀ x ∉ S, 0 < gain x → 0 < entropy x - threshold * gain x) := by
  obtain ⟨x, hx⟩ := hBetter
  have hxS : x ∈ S := by
    by_contra h
    exact (not_lt_of_ge (hOutside x h)) hx
  obtain ⟨y, hy, hMin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨x, hxS⟩ hCompact hRatio
  let c := entropy y / gain y
  have hyG := hGain y hy
  have hc0 : 0 ≤ c := div_nonneg (hEntropy y) hyG.le
  have hcT : c < trial := (hMin hxS).trans_lt ((div_lt_iff₀ (hGain x hxS)).mpr hx)
  have hyEq : entropy y - c * gain y = 0 := by
    dsimp only [c]
    rw [div_mul_cancel₀ _ hyG.ne', sub_self]
  refine ⟨c, y, hy, hc0, hcT, hyEq, ?_, ?_⟩
  · intro z
    apply sub_nonneg.mpr
    by_cases hzS : z ∈ S
    · exact (le_div_iff₀ (hGain z hzS)).mp (hMin hzS)
    · by_cases hzG : 0 < gain z
      · exact (mul_le_mul_of_nonneg_right hcT.le hzG.le).trans (hOutside z hzS)
      · exact (mul_nonpos_of_nonneg_of_nonpos hc0 (le_of_not_gt hzG)).trans (hEntropy z)
  · intro z hzS hzG
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hcT hzG).trans_le (hOutside z hzS))

end Coelestis.SoftMatter
