import Mathlib

/-!
# PL-12 · Attainment of the Woltjer bound on a Hilbert space

On the admissible real magnetic-field space assume inverse curl K is
compact and symmetric. L is the sharp positive Rayleigh upper bound,
specified only through approximating unit vectors. If L−K had a bounded
inverse, testing its quadratic form on x−c(L−K)⁻¹x would contradict
sharpness. The Fredholm alternative produces an actual eigenfield.
Scale it to the prescribed nonnegative helicity. Construction of the
inverse curl with physical boundary conditions is a separate problem.
-/

section

set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Coelestis.Plasma
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An approximate upper edge is attained even in infinite dimension. -/
theorem woltjer_compact_top (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) {L : ℝ} (hp : 0 < L)
    (hub : ∀ x, ⟪K x, x⟫ ≤ L * ‖x‖ ^ 2)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ = 1 ∧ L - ε < ⟪K x, x⟫) :
    ∃ v : H, v ≠ 0 ∧ K v = L • v := by
  have hspec : L ∈ spectrum ℝ K := by
    rw [spectrum.mem_iff]
    intro hunit
    let B := algebraMap ℝ (H →L[ℝ] H) L - K
    obtain ⟨R, hR⟩ := (show IsUnit B from hunit).exists_right_inv
    have eq (x : H) : B x = L • x - K x := by simp [B, Algebra.algebraMap_eq_smul_one]
    have pos (x : H) : 0 ≤ ⟪B x, x⟫ := by
      rw [eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact sub_nonneg.mpr (hub x)
    have sym (x y : H) : ⟪B x, y⟫ = ⟪x, B y⟫ := by
      rw [eq, eq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs]
    let c := 1 / (‖R‖ + 1)
    have cp : 0 < c := by dsimp [c]; positivity
    have small : c * ‖R‖ ≤ 1 := by
      dsimp [c]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    obtain ⟨x, hx, hl⟩ := hsharp c cp
    have hRx : B (R x) = x := by
      change (B * R) x = x
      rw [hR]; rfl
    have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hbx : ⟪B x, x⟫ < c := by
      rw [eq, inner_sub_left, real_inner_smul_left, hxx]
      linarith
    have hxr : ⟪x, R x⟫ ≤ ‖R‖ := by
      apply (real_inner_le_norm _ _).trans
      rw [hx, one_mul]
      simpa [hx] using R.le_opNorm x
    have htest := pos (x - c • R x)
    simp only [map_sub, map_smul, hRx, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, sym x (R x), hxx] at htest
    have hb := (mul_le_mul_of_nonneg_left hxr cp.le).trans small
    nlinarith only [htest, hbx, mul_le_mul_of_nonneg_left hb cp.le]
  obtain ⟨v, hv, hn⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hp.ne').mpr hspec).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  exact ⟨v, hn, hv⟩

/-- A force-free field realizes the global minimum of twice the magnetic
energy under a prescribed helicity constraint. -/
theorem woltjer_compact_minimizer (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) {L : ℝ} (hp : 0 < L)
    (hub : ∀ x, ⟪K x, x⟫ ≤ L * ‖x‖ ^ 2)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ = 1 ∧ L - ε < ⟪K x, x⟫)
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ x : H, K x = L • x ∧ ⟪K x, x⟫ = h ∧ ‖x‖ ^ 2 = h / L ∧
      ∀ y : H, ⟪K y, y⟫ = h → ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  obtain ⟨v, hv, he⟩ := woltjer_compact_top K hc hs hp hub hsharp
  let x := (Real.sqrt (h / L) / ‖v‖) • v
  have hnorm : ‖x‖ ^ 2 = h / L := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv), Real.sq_sqrt (div_nonneg hh hp.le)]
  have hx : K x = L • x := by dsimp [x]; rw [map_smul, he, smul_comm]
  refine ⟨x, hx, ?_, hnorm, ?_⟩
  · rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, mul_comm L, div_mul_cancel₀ _ hp.ne']
  · intro y hy
    rw [hnorm, div_le_iff₀ hp, mul_comm, ← hy]
    exact hub y

end Coelestis.Plasma

end

/-!
# PL-12 · Rigidity of the Woltjer minimum in a Hilbert space

If inverse curl is bounded and symmetric, a field attains the sharp
Rayleigh bound precisely in the top eigenspace. Apply the discriminant
bound to the nonnegative quadratic form of L−K along every affine line.
With compactness and a positive sharp upper edge, this characterizes
every energy minimizer at fixed nonnegative helicity.
The construction of inverse curl on a physical domain is separate.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Coelestis.Plasma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equality in the Rayleigh upper bound forces the force-free equation. -/
theorem woltjer_rayleigh_eq_iff (K : H →L[ℝ] H)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (L : ℝ)
    (hub : ∀ z, ⟪K z, z⟫ ≤ L * ‖z‖ ^ 2) (x : H) :
    ⟪K x, x⟫ = L * ‖x‖ ^ 2 ↔ K x = L • x := by
  let B := L • ContinuousLinearMap.id ℝ H - K
  have hb (z : H) : B z = L • z - K z := rfl
  have hq (z : H) : ⟪B z, z⟫ = L * ‖z‖ ^ 2 - ⟪K z, z⟫ := by
    rw [hb, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsym (z y : H) : ⟪B z, y⟫ = ⟪z, B y⟫ := by
    rw [hb, hb, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs]
  constructor
  · intro he
    have hzero : ⟪B x, x⟫ = 0 := by rw [hq, he, sub_self]
    have hcross (y : H) : ⟪B x, y⟫ = 0 := by
      have hpoly (t : ℝ) : 0 ≤ ⟪B y, y⟫ * (t * t) + (2 * ⟪B x, y⟫) * t + 0 := by
        have hnon := sub_nonneg.mpr (hub (x + t • y))
        rw [← hq] at hnon
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hzero] at hnon
        have hswap : ⟪B y, x⟫ = ⟪B x, y⟫ := by rw [hsym y x, real_inner_comm]
        rw [hswap] at hnon
        convert hnon using 1 <;> ring
      have hd := discrim_le_zero hpoly
      simp only [discrim, mul_zero, sub_zero] at hd
      have : (2 * ⟪B x, y⟫) ^ 2 = 0 := le_antisymm hd (sq_nonneg _)
      rcases mul_eq_zero.mp (eq_zero_of_pow_eq_zero this) with hh | hh
      · norm_num at hh
      · exact hh
    have hz : B x = 0 := inner_self_eq_zero.mp (hcross (B x))
    rw [hb] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro hx
    rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Every minimizer is a top eigenfield and conversely. -/
theorem woltjer_minimizer_iff_eigenfield [CompleteSpace H]
    (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) {L : ℝ} (hp : 0 < L)
    (hub : ∀ x, ⟪K x, x⟫ ≤ L * ‖x‖ ^ 2)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ = 1 ∧ L - ε < ⟪K x, x⟫)
    (x : H) {h : ℝ} (hh : 0 ≤ h) (hx : ⟪K x, x⟫ = h) :
    (∀ y : H, ⟪K y, y⟫ = h → ‖x‖ ^ 2 ≤ ‖y‖ ^ 2) ↔ K x = L • x := by
  constructor
  · intro hmin
    obtain ⟨y, _, hy, hyNorm, _⟩ := woltjer_compact_minimizer K hc hs hp hub hsharp hh
    have hxUpper : ‖x‖ ^ 2 ≤ h / L := by simpa only [hyNorm] using hmin y hy
    have hxLower := hub x
    rw [hx] at hxLower
    have hUpper := (le_div_iff₀ hp).1 hxUpper
    apply (woltjer_rayleigh_eq_iff K hs L hub x).mp
    rw [hx, mul_comm L]
    exact le_antisymm (by simpa [mul_comm] using hxLower) hUpper
  · intro he y hy
    have heq := (woltjer_rayleigh_eq_iff K hs L hub x).mpr he
    have hyBound := hub y
    rw [hy, ← hx, heq] at hyBound
    exact le_of_mul_le_mul_left hyBound hp

end Coelestis.Plasma
