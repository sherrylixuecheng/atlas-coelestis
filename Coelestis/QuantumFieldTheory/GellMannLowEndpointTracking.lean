import Mathlib

/-!
# Endpoint tracking and overlap normalization (QF-31)

The physical evolution runs from the endpoint back along the incoming horizon.
An inverse comparison evolution transports the supplied spectral projections
back to the endpoint. An operator-norm bound on the limit of the relative
evolution gives a bound on the component of the endpoint state outside the
endpoint projection, provided the evolved state approaches the incoming
spectral subspace. If this leakage vanishes with the switching rate, the
states have unit norm, and the endpoint eigenline has nonzero reference
overlap, overlap normalization converges to its unit-overlap eigenvector.

These are results about supplied comparison paths and endpoint data.
Constructing the paths and proving the comparison bound for a general
gapped Hamiltonian are separate steps. Catalogue parent QF-31.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A relative evolution error bounds the leakage from the endpoint projection. -/
theorem gellMannLow_endpoint_leakage
    (U Y P : ℝ → E →L[ℂ] E) (L : E →L[ℂ] E) (ψ : E) (η : ℝ)
    (hY : ∀ᶠ t in atTop, ‖Y t‖ ≤ 1)
    (hComplement : ∀ x, ‖x - P 0 x‖ ≤ ‖x‖)
    (hTransport : ∀ᶠ t in atTop, Y t * P t = P 0 * Y t)
    (hIncoming : Tendsto (fun t => U t ψ - P t (U t ψ)) atTop (𝓝 0))
    (hComparison : Tendsto (fun t => Y t * U t) atTop (𝓝 L))
    (hError : ‖L - 1‖ ≤ η) :
    ‖ψ - P 0 ψ‖ ≤ η * ‖ψ‖ := by
  let Q : E →L[ℂ] E := 1 - P 0
  have hQ (x : E) : Q x = x - P 0 x := rfl
  have hSmall : Tendsto (fun t => Q ((Y t * U t) ψ)) atTop (𝓝 0) := by
    have hBound : ∀ᶠ t in atTop, ‖Q ((Y t * U t) ψ)‖ ≤ ‖U t ψ - P t (U t ψ)‖ := by
      filter_upwards [hTransport, hY] with t ht htY
      have hComm := congrArg (fun A : E →L[ℂ] E => A (U t ψ)) ht
      change Y t (P t (U t ψ)) = P 0 (Y t (U t ψ)) at hComm
      rw [hQ]
      change ‖Y t (U t ψ) - P 0 (Y t (U t ψ))‖ ≤ _
      rw [← hComm, ← map_sub]
      calc
        _ ≤ ‖Y t‖ * ‖U t ψ - P t (U t ψ)‖ := (Y t).le_opNorm _
        _ ≤ _ := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right htY (norm_nonneg (U t ψ - P t (U t ψ))))
    exact squeeze_zero_norm' hBound (by simpa using hIncoming.norm)
  have hEval : Tendsto (fun t => (Y t * U t) ψ) atTop (𝓝 (L ψ)) :=
    ((ContinuousLinearMap.apply ℂ E ψ).continuous.tendsto L).comp hComparison
  have hQL : Q (L ψ) = 0 :=
    tendsto_nhds_unique ((Q.continuous.tendsto (L ψ)).comp hEval) hSmall
  have hDiff : Q ((1 - L) ψ) = Q ψ := by
    change Q (ψ - L ψ) = Q ψ
    rw [map_sub, hQL, sub_zero]
  rw [← hQ, ← hDiff]
  calc
    ‖Q ((1 - L) ψ)‖ ≤ ‖(1 - L) ψ‖ := by rw [hQ]; exact hComplement _
    _ ≤ ‖1 - L‖ * ‖ψ‖ := (1 - L).le_opNorm ψ
    _ ≤ η * ‖ψ‖ := mul_le_mul_of_nonneg_right (by rwa [norm_sub_rev]) (norm_nonneg ψ)

/-- Vanishing leakage into the complement of an eigenline yields eventual
nonzero overlap and convergence to the intermediate-normalized eigenvector. -/
theorem gellMannLow_normalized_eigenline_limit {ι : Type*}
    (l : Filter ι) (ψ : ι → E) (P H : E →L[ℂ] E) (ref : E →L[ℂ] ℂ)
    (v : E) (energy : ℂ)
    (hEigen : H v = energy • v) (hRef : ref v ≠ 0)
    (hLine : ∀ x, ∃ c : ℂ, P x = c • v)
    (hNorm : ∀ᶠ ε in l, ‖ψ ε‖ = 1)
    (hLeakage : Tendsto (fun ε => ψ ε - P (ψ ε)) l (𝓝 0)) :
    let w := (ref v)⁻¹ • v
    (∀ᶠ ε in l, ref (ψ ε) ≠ 0) ∧
      Tendsto (fun ε => (ref (ψ ε))⁻¹ • ψ ε) l (𝓝 w) ∧
      ref w = 1 ∧ H w = energy • w := by
  intro w
  have hw : ref w = 1 := by
    dsimp [w]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hRef]
  have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro hz
    rw [hz, map_zero] at hw
    exact zero_ne_one hw)
  let Q : E →L[ℂ] E := 1 - ref.smulRight w
  have hQ (x : E) : Q x = x - ref x • w := rfl
  have hQv : Q v = 0 := by rw [hQ]; dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hRef, one_smul, sub_self]
  have hResidual : Tendsto (fun ε => ψ ε - ref (ψ ε) • w) l (𝓝 0) := by
    have ht := (Q.continuous.tendsto 0).comp hLeakage
    rw [map_zero] at ht
    apply ht.congr'
    filter_upwards with ε
    obtain ⟨c, hc⟩ := hLine (ψ ε)
    change Q (ψ ε - P (ψ ε)) = _
    rw [map_sub, hc, map_smul, hQv, smul_zero, sub_zero, hQ]
  have hUnit : Tendsto (fun ε => ‖ψ ε‖) l (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (hNorm.mono fun _ h => h.symm)
  have hOverlap : Tendsto (fun ε => ‖ref (ψ ε) • w‖) l (𝓝 (1 : ℝ)) := by
    apply hUnit.congr_dist
    have hh := hResidual.norm
    simp only [norm_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
    exact Eventually.of_forall fun _ => by
      rw [Real.dist_eq]
      exact abs_norm_sub_norm_le _ _
  have hRefNorm : Tendsto (fun ε => ‖ref (ψ ε)‖) l (𝓝 (‖w‖⁻¹)) := by
    have h := hOverlap.div_const ‖w‖
    simpa only [norm_smul, mul_div_cancel_right₀ _ hwNorm.ne', one_div] using h
  have hNe : ∀ᶠ ε in l, ref (ψ ε) ≠ 0 := by
    filter_upwards [hRefNorm.eventually (eventually_gt_nhds (inv_pos.mpr hwNorm))] with ε hε
    exact norm_pos_iff.mp hε
  refine ⟨hNe, ?_, hw, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hInvNorm : Tendsto (fun ε => ‖(ref (ψ ε))⁻¹‖) l (𝓝 ‖w‖) := by
      simpa only [norm_inv, inv_inv] using hRefNorm.inv₀ (inv_ne_zero hwNorm.ne')
    have hProduct := hInvNorm.mul hResidual.norm
    simp only [norm_zero, mul_zero] at hProduct
    apply hProduct.congr'
    filter_upwards [hNe] with ε hε
    rw [← norm_smul, smul_sub, smul_smul, inv_mul_cancel₀ hε, one_smul]
  · dsimp [w]
    rw [map_smul, hEigen, smul_smul, smul_smul, mul_comm]

end Coelestis.QuantumFieldTheory
