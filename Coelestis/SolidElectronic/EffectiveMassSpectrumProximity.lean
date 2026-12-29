import Coelestis.SolidElectronic.EffectiveMassTimePropagation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# BS-09 · Spectral proximity of a continuum effective-mass quasimode

A nonzero quasimode for a bounded self-adjoint operator locates a point in
its real operator spectrum within its norm-normalized residual. The
argument uses the extremal spectrum of the self-adjoint inverse of the
shifted operator whenever the trial energy is in the resolvent set.

On the compact continuum momentum window, the BS-41 pointwise residual
bound gives an L² bound with the square root of the window length. A
supplied bounded symmetric L² realization of the envelope operator then
gives a quantitative distance and a true spectral point. A point in the
operator spectrum need not have an eigenvector. Construction of the L²
realization and spectral estimates for an unbounded full Hamiltonian are
separate.

Catalogue parent: BS-09. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero Hilbert-space quasimode bounds the distance to the real spectrum
of a bounded self-adjoint operator and yields a spectral witness. -/
theorem effective_mass_quasimode_spectrum_distance
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (f : H) (hf : f ≠ 0) (E : ℝ) :
    let r := ‖T f - (E : ℂ) • f‖ / ‖f‖
    Metric.infDist E (spectrum ℝ T) ≤ r ∧
      ∃ nearby ∈ spectrum ℝ T, dist E nearby ≤ r := by
  dsimp only
  suffices h : ∃ nearby ∈ spectrum ℝ T, dist E nearby ≤ ‖T f - (E : ℂ) • f‖ / ‖f‖ by
    obtain ⟨nearby, hnearby, hdist⟩ := h
    exact ⟨(Metric.infDist_le_dist_of_mem hnearby).trans hdist, nearby, hnearby, hdist⟩
  by_cases hE : E ∈ spectrum ℝ T
  · exact ⟨E, hE, by rw [dist_self]; positivity⟩
  let O := H →L[ℂ] H
  let S : O := T - algebraMap ℝ O E
  have hUnit : IsUnit S := by
    have h : IsUnit (algebraMap ℝ O E - T) :=
      Classical.not_not.mp (fun h => hE (spectrum.mem_iff.mpr h))
    simpa only [S, neg_sub] using h.neg
  obtain ⟨U, hU⟩ := hUnit
  let R : O := ↑U⁻¹
  have hS : IsSelfAdjoint (U : O) := by
    rw [hU]
    exact hT.sub (IsSelfAdjoint.algebraMap O (.all E))
  have hUnitSelf : IsSelfAdjoint U := Units.ext hS.star_eq
  have hR : IsSelfAdjoint R :=
    congrArg (fun u : Oˣ => (u : O)) hUnitSelf.inv.star_eq
  have hShift : (U : O) f = T f - (E : ℂ) • f := by
    rw [hU]
    simp only [S, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hRecover : R ((U : O) f) = f := DFunLike.congr_fun U.inv_val f
  have hRes : ‖f‖ ≤ ‖R‖ * ‖T f - (E : ℂ) • f‖ := calc
    ‖f‖ = ‖R ((U : O) f)‖ := congrArg norm hRecover.symm
    _ ≤ ‖R‖ * ‖(U : O) f‖ := R.le_opNorm _
    _ = _ := by rw [hShift]
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hRpos : 0 < ‖R‖ := by
    by_contra! h
    have hz : ‖R‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz, zero_mul] at hRes
    exact hfpos.not_ge hRes
  let : Nontrivial O := ⟨⟨1, 0, fun h => hf (DFunLike.congr_fun h f)⟩⟩
  obtain ⟨μ, hμ, hμabs⟩ : ∃ μ ∈ spectrum ℝ R, |μ| = ‖R‖ := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum R (ha := hR) with hp | hn
    · exact ⟨‖R‖, hp, abs_of_nonneg (norm_nonneg R)⟩
    · exact ⟨-‖R‖, hn, by rw [abs_neg, abs_of_nonneg (norm_nonneg R)]⟩
  have hμinv : μ⁻¹ ∈ spectrum ℝ (U : O) := spectrum.inv₀_mem_iff.mpr hμ
  refine ⟨μ⁻¹ + E, ?_, ?_⟩
  · rw [spectrum.add_mem_iff]
    simpa only [hU, S, sub_eq_add_neg, add_comm] using hμinv
  · rw [Real.dist_eq, show E - (μ⁻¹ + E) = -μ⁻¹ by ring, abs_neg, abs_inv, hμabs]
    apply (le_div_iff₀ hfpos).mpr
    calc
      ‖R‖⁻¹ * ‖f‖ ≤ ‖R‖⁻¹ * (‖R‖ * ‖T f - (E : ℂ) • f‖) :=
        mul_le_mul_of_nonneg_left hRes (inv_nonneg.mpr hRpos.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]

/-- The BS-41 shrinking-window residual places the trial energy near the
real spectrum of the supplied bounded L² envelope realization. -/
theorem effective_mass_continuum_spectrum_distance
    (ε : ℝ → ℝ) (V : ℝ → ℝ → ℂ) (u : ℝ → H) (ψ : ℝ → ℝ → H)
    (energy : ℝ → ℝ) (A : ℝ → H →ₗ[ℂ] H)
    (g M K C : ℝ) (hg : 0 < g) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hV : ∀ δ, Continuous (V δ)) (hψ : ∀ δ, Continuous (ψ δ))
    (hu : ∀ q, ‖u q‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 ε t| ≤ M)
    (hAsymmetric : ∀ p, (A p).IsSymmetric)
    (hband : ∀ p, A p (u p) = (ε p : ℂ) • u p)
    (hgap : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ, ∀ v : H,
      ⟪u p, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A p v - (energy δ : ℂ) • v‖)
    (hkernel : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ k ∈ Icc (-(2 * δ)) (2 * δ), ‖V δ k‖ ≤ K * δ)
    (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Icc (-δ) δ, ‖ψ δ q‖ ≤ C)
    (hEq : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ,
      A p (ψ δ p) + (∫ q in Icc (-δ) δ, V δ (p - q) • ψ δ q) = (energy δ : ℂ) • ψ δ p)
    (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (B : EffectiveMassWindowL2 δ →L[ℂ] EffectiveMassWindowL2 δ)
    (hB : (B : EffectiveMassWindowL2 δ →ₗ[ℂ] EffectiveMassWindowL2 δ).IsSymmetric)
    (f : EffectiveMassWindowL2 δ) (hf₀ : f ≠ 0)
    (hf : ⇑f =ᵐ[volume.restrict (Icc (-δ) δ)] fun q => ⟪u q, ψ δ q⟫_ℂ)
    (hAction : ⇑(B f) =ᵐ[volume.restrict (Icc (-δ) δ)]
      continuumEnvelopeAction (-δ) δ (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0))
        (V δ) (fun q => ⟪u q, ψ δ q⟫_ℂ)) :
    let r := Real.sqrt (2 * δ) *
      ((M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g) * δ ^ 3) / ‖f‖
    Metric.infDist (energy δ) (spectrum ℝ B) ≤ r ∧
      ∃ nearby ∈ spectrum ℝ B, dist (energy δ) nearby ≤ r := by
  dsimp only
  let m : Measure ℝ := volume.restrict (Icc (-δ) δ)
  let φ := fun q => ⟪u q, ψ δ q⟫_ℂ
  let D := envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)
  let R := M * C / 6 + 4 * K * (L : ℝ) * C + 4 * K ^ 2 * C / g
  have hPoint := (effective_mass_continuum_scaled_residual ε V u ψ energy A g M K C
    hg hM hK hC hV hψ hu hLip hsmooth hstationary hthird hAsymmetric hband hgap hkernel hbound
    hEq).1 δ hδ
  have hPoint' (p : ℝ) (hp : p ∈ Icc (-δ) δ) :
      ‖continuumEnvelopeAction (-δ) δ D (V δ) φ p - (energy δ : ℂ) * φ p‖ ≤ R * δ ^ 3 := by
    have h := hPoint p hp
    change ‖continuumEnvelopeAction (-δ) δ D (V δ) φ p - (energy δ : ℂ) * φ p‖ / δ ^ 2 ≤
      R * δ at h
    rw [div_le_iff₀ (sq_pos_of_pos hδ.1)] at h
    convert h using 1
    ring
  have hAe : ∀ᵐ p ∂m, ‖(B f - (energy δ : ℂ) • f) p‖ ≤ R * δ ^ 3 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (-δ) δ) measurableSet_Icc,
      Lp.coeFn_sub (B f) ((energy δ : ℂ) • f), Lp.coeFn_smul (energy δ : ℂ) f, hAction, hf]
      with p hp hSub hSmul hpBF hfp
    simpa only [hSub, Pi.sub_apply, hSmul, Pi.smul_apply, hpBF, hfp, smul_eq_mul] using hPoint' p hp
  have hRate : 0 ≤ R := by dsimp [R]; positivity
  have hR : 0 ≤ R * δ ^ 3 := mul_nonneg hRate (pow_nonneg hδ.1.le _)
  have hL2 := Lp.norm_le_of_ae_bound hR hAe
  have hVolume : (measureUnivNNReal m : ℝ) = 2 * δ := by
    change m.real univ = _
    dsimp [m]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith [hδ.1])]
    ring
  have hResidual : ‖B f - (energy δ : ℂ) • f‖ ≤ Real.sqrt (2 * δ) * (R * δ ^ 3) := by
    rw [Real.sqrt_eq_rpow]
    simpa [← hVolume] using hL2
  have h := effective_mass_quasimode_spectrum_distance B hB.isSelfAdjoint f hf₀ (energy δ)
  have hRatio := div_le_div_of_nonneg_right hResidual (norm_nonneg f)
  obtain ⟨hInf, nearby, hnearby, hdist⟩ := h
  exact ⟨hInf.trans hRatio, nearby, hnearby, hdist.trans hRatio⟩

end Coelestis.SolidElectronic
