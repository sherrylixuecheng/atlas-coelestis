import Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential
import Mathlib.Tactic

/-!
# PP-15 · A corrected sufficient condition for two-Higgs-doublet stability

The reduced quartic and mass functions `J₄(k)`, `J₂(k)` live on the unit ball `‖k‖ ≤ 1`. Physlib
shows that `J₄ ≥ 0` together with `J₂ ≥ 0` on the zeros of `J₄` does not imply stability. This
module proves that the strict condition `J₂ > 0` on the zeros of `J₄` does, and that adding
`m₁₁² = m₂₂² = m` to Physlib's counterexample gives a stable potential exactly for `m > 0`.

Setting: the general renormalizable two-doublet potential of Physlib; "stable" means bounded below.
Not covered: metastability, loop corrections.

Proof sketch: on the compact set where `J₂ ≤ 0` the quartic is positive, so `J₂²/(4 J₄)` attains a
maximum there. For `m ≤ 0` the points `k = ((1−s²)/(1+s²), −2s/(1+s²), 0)` violate the exact
criterion for small `s`.

Catalogue id: PP-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open TwoHiggsDoublet

/-- Nonnegative quartic part and strictly positive mass part on its zeros imply stability. -/
theorem twoHiggs_stable_of_mass_pos_on_flat (P : PotentialParameters)
    (hQuartic : ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ^ 2 ≤ 1 → 0 ≤ quarticTermReduced P k)
    (hFlat : ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ^ 2 ≤ 1 → quarticTermReduced P k = 0 →
      0 < massTermReduced P k) : PotentialIsStable P := by
  rw [potentialIsStable_iff_massTermReduced_sq_le_quarticTermReduced]
  have hMassCont : Continuous (massTermReduced P) := by
    unfold massTermReduced
    fun_prop
  have hQuarticCont : Continuous (quarticTermReduced P) := by
    unfold quarticTermReduced
    fun_prop
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.closedBall 0 1 ∩ {k | massTermReduced P k ≤ 0}
  have hBall : ∀ k : EuclideanSpace ℝ (Fin 3), k ∈ Metric.closedBall 0 1 ↔ ‖k‖ ^ 2 ≤ 1 := by
    intro k
    rw [mem_closedBall_zero_iff]
    constructor
    · intro h
      nlinarith [norm_nonneg k]
    · intro h
      nlinarith [norm_nonneg k]
  have hCompact : IsCompact S :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le hMassCont continuous_const)
  have hPos : ∀ k ∈ S, 0 < quarticTermReduced P k := by
    rintro k ⟨hk, hMass⟩
    have hUnit := (hBall k).mp hk
    refine lt_of_le_of_ne (hQuartic k hUnit) fun hZero => ?_
    exact absurd (hFlat k hUnit hZero.symm) (not_lt.mpr hMass)
  by_cases hNonempty : S.Nonempty
  · obtain ⟨kmax, hkmax, hIsMax⟩ := hCompact.exists_isMaxOn hNonempty
      (f := fun k => massTermReduced P k ^ 2 / (4 * quarticTermReduced P k))
      ((hMassCont.pow 2).continuousOn.div₀ (continuous_const.mul hQuarticCont).continuousOn
        (fun k hk => (mul_pos (by norm_num) (hPos k hk)).ne'))
    refine ⟨massTermReduced P kmax ^ 2 / (4 * quarticTermReduced P kmax),
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hPos kmax hkmax).le),
      fun k hk => ⟨hQuartic k hk, fun hNeg => ?_⟩⟩
    have hkS : k ∈ S := ⟨(hBall k).mpr hk, le_of_lt hNeg⟩
    exact (div_le_iff₀' (mul_pos (by norm_num) (hPos k hkS))).mp (isMaxOn_iff.mp hIsMax k hkS)
  · refine ⟨0, le_rfl, fun k hk => ⟨hQuartic k hk, fun hNeg => ?_⟩⟩
    exact absurd ⟨k, (hBall k).mpr hk, le_of_lt hNeg⟩ hNonempty

/-- Physlib's counterexample with equal diagonal masses `m₁₁² = m₂₂² = m` added. -/
noncomputable def shiftedStabilityCounterExample (m : ℝ) : PotentialParameters :=
  { PotentialParameters.stabilityCounterExample with m₁₁2 := m, m₂₂2 := m }

private theorem shifted_mass (m : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    massTermReduced (shiftedStabilityCounterExample m) k = m + k 1 := by
  simp [massTermReduced, PotentialParameters.ξ, shiftedStabilityCounterExample,
    PotentialParameters.stabilityCounterExample, Fin.sum_univ_three]

private theorem shifted_quartic (m : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    quarticTermReduced (shiftedStabilityCounterExample m) k = (1 - k 0) ^ 2 := by
  rw [← quarticTermReduced_stabilityCounterExample k]
  rfl

private theorem norm_sq_three (k : EuclideanSpace ℝ (Fin 3)) :
    ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

/-- The shifted potential is bounded below exactly when `m > 0`. -/
theorem shifted_twoHiggs_stable_iff (m : ℝ) :
    PotentialIsStable (shiftedStabilityCounterExample m) ↔ 0 < m := by
  constructor
  · intro hStable
    by_contra hNonpos
    have hm : m ≤ 0 := not_lt.mp hNonpos
    rw [potentialIsStable_iff_massTermReduced_sq_le_quarticTermReduced] at hStable
    obtain ⟨c, hc, hBound⟩ := hStable
    let s : ℝ := (2 * (c + 1))⁻¹
    have hs : 0 < s := by positivity
    have hsc : s * (2 * (c + 1)) = 1 := inv_mul_cancel₀ (by positivity)
    let q : ℝ := (1 + s ^ 2)⁻¹
    have hq : 0 < q := by positivity
    have hqs : q * (1 + s ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    let k : EuclideanSpace ℝ (Fin 3) := !₂[1 - 2 * s ^ 2 * q, -(2 * s * q), 0]
    have hkZero : k 0 = 1 - 2 * s ^ 2 * q := by simp [k]
    have hkOne : k 1 = -(2 * s * q) := by simp [k]
    have hkTwo : k 2 = 0 := by simp [k]
    have hkNorm : ‖k‖ ^ 2 ≤ 1 := by
      rw [norm_sq_three, hkZero, hkOne, hkTwo]
      refine le_of_eq ?_
      linear_combination (4 * s ^ 2 * q) * hqs
    have hAt := (hBound k hkNorm).2
    rw [shifted_mass, shifted_quartic, hkZero, hkOne] at hAt
    have hsq : 0 < 2 * s * q := by positivity
    have hLe := hAt (by linarith)
    have hSquare : (2 * s * q) ^ 2 ≤ (m + -(2 * s * q)) ^ 2 := by nlinarith
    have hFactor : 0 < (2 * s * q) ^ 2 := pow_pos hsq 2
    have hReduced : (2 * s * q) ^ 2 * 1 ≤ (2 * s * q) ^ 2 * (4 * s ^ 2 * c) := by
      calc
        _ = (2 * s * q) ^ 2 := mul_one _
        _ ≤ _ := hSquare
        _ ≤ _ := hLe
        _ = _ := by ring
    have hOne : 1 ≤ 4 * s ^ 2 * c := le_of_mul_le_mul_left hReduced hFactor
    have hUnit : 4 * s ^ 2 * (c + 1) ^ 2 = 1 := by
      calc
        _ = (s * (2 * (c + 1))) ^ 2 := by ring
        _ = 1 := by rw [hsc, one_pow]
    nlinarith [pow_pos hs 2, mul_nonneg (sq_nonneg s) hc, mul_nonneg (sq_nonneg s) (sq_nonneg c)]
  · intro hm
    refine twoHiggs_stable_of_mass_pos_on_flat _ (fun k _ => ?_) (fun k hk hZero => ?_)
    · rw [shifted_quartic]
      exact sq_nonneg _
    · rw [shifted_quartic] at hZero
      have hkZero : k 0 = 1 := by
        have h := eq_zero_of_pow_eq_zero hZero
        linarith
      rw [norm_sq_three, hkZero] at hk
      have hkOne : k 1 = 0 := by
        have h : k 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (k 2)]) (sq_nonneg _)
        exact eq_zero_of_pow_eq_zero h
      rw [shifted_mass, hkOne, add_zero]
      exact hm

end Coelestis.ParticlePhysics
