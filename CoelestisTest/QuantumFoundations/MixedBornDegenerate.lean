import Coelestis.QuantumFoundations.MixedBornDegenerate

/-!
# Degenerate measurement of a maximally mixed three-level system

The observable projects onto the first two coordinates. Its distinct outcomes are 1 and 0,
with probabilities 2/3 and 1/3 for the maximally mixed state.
-/

set_option autoImplicit false

open scoped BigOperators Classical InnerProductSpace
open AxQM InnerProductSpace Coelestis.QuantumFoundations

noncomputable section

private def system : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin 3))

private def basis : OrthonormalBasis (Fin 3) ℂ system := EuclideanSpace.basisFun (Fin 3) ℂ

private def block : Finset (Fin 3) := {0, 1}

private def labels (i : Fin 3) : ℝ := if i ∈ block then 1 else 0

private def observable : Observable system where
  op := orthonormalProjector ℂ (⇑basis) block
  selfAdjoint := isSelfAdjoint_orthonormalProjector (⇑basis) block

private def mixed : State system where
  op := (3 : ℂ)⁻¹ • (1 : system →L[ℂ] system)
  isDensity := by
    have hDim : Module.finrank ℂ system = 3 := finrank_euclideanSpace_fin
    letI : Nontrivial system := inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Fin 3)))
    simpa only [hDim, Nat.cast_ofNat] using
      (ContinuousLinearMap.isDensityOp_finrank_inv_smul_one (F := system))

/-- The two distinct coordinate axes with label 1 belong to the same eigenspace. -/
example : (∀ i, observable.op (basis i) = (labels i : ℂ) • basis i) ∧
    (0 : Fin 3) ≠ 1 ∧ labels 0 = labels 1 ∧ labels 0 ≠ labels 2 := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro i
    change orthonormalProjector ℂ (⇑basis) block (basis i) = (labels i : ℂ) • basis i
    rw [orthonormalProjector_apply_eq_ite basis.orthonormal]
    by_cases h : i ∈ block <;> simp [labels, h]
  · norm_num [labels, block]
  · norm_num [labels, block]

private theorem coordinate_probability (i : Fin 3) :
    (Measurement.ofOrthonormalBasis basis).bornProb mixed i = 1 / 3 := by
  rw [Measurement.bornProb_ofOrthonormalBasis]
  change (⟪basis i, ((3 : ℂ)⁻¹ • (1 : system →L[ℂ] system)) (basis i)⟫_ℂ).re = _
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right,
    basis.inner_eq_one, mul_one]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

private theorem label_zero_eq_one : spectralOutcome labels 0 = spectralOutcome labels 1 := by
  apply Subtype.ext
  norm_num [spectralOutcome, labels, block]

private theorem label_zero_ne_two : spectralOutcome labels 0 ≠ spectralOutcome labels 2 := by
  intro h
  have hVal := congrArg Subtype.val h
  norm_num [spectralOutcome, labels, block] at hVal

example : (groupedBornMeasurement basis labels).bornProb mixed (spectralOutcome labels 0) =
    2 / 3 := by
  rw [groupedBornProbability_eq_sum_basis, Finset.sum_filter]
  simp [Fin.sum_univ_three, coordinate_probability, label_zero_eq_one.symm,
    label_zero_ne_two.symm]
  norm_num

example : (groupedBornMeasurement basis labels).bornProb mixed (spectralOutcome labels 2) =
    1 / 3 := by
  rw [groupedBornProbability_eq_sum_basis, Finset.sum_filter]
  have hOneNeTwo := label_zero_eq_one ▸ label_zero_ne_two
  simp [Fin.sum_univ_three, coordinate_probability, label_zero_ne_two, hOneNeTwo]
