import Mathlib.Tactic

/-!
# Fixed-helicity energy minimization for finite curl modes (PL-30)

The supplied orthonormal curl modes have inverse eigenvalues wᵢ. In these
coordinates helicity is ∑wᵢxᵢ², and twice the energy in unit permeability
is ∑xᵢ². A positive maximum inverse eigenvalue L gives a lower bound for
energy at positive helicity. Equality requires support on the maximizing
modes, which all have curl eigenvalue 1/L. A single such mode achieves the
bound. Construction of the continuum mode expansion and ideal helicity
conservation remain outside this finite-dimensional argument.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Plasma

/-- The spectral energy gap at fixed helicity and its equality case. -/
theorem woltjer_finite_energy_bound {ι : Type*} [Fintype ι]
    (weight amplitude : ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hMax : ∀ i, weight i ≤ L) :
    (∑ i, weight i * amplitude i ^ 2) / L ≤ ∑ i, amplitude i ^ 2 ∧
    ((∑ i, weight i * amplitude i ^ 2) / L = ∑ i, amplitude i ^ 2 ↔
      ∀ i, weight i < L → amplitude i = 0) := by
  have hGap :
      (∑ i, (L - weight i) * amplitude i ^ 2) =
        L * (∑ i, amplitude i ^ 2) - ∑ i, weight i * amplitude i ^ 2 := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hNonneg (i : ι) : 0 ≤ (L - weight i) * amplitude i ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hMax i)) (sq_nonneg _)
  constructor
  · apply (div_le_iff₀ hL).mpr
    have hSum := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hNonneg i
    rw [hGap] at hSum
    linarith [mul_comm L (∑ i, amplitude i ^ 2)]
  · rw [div_eq_iff hL.ne']
    have hZero : (∑ i, (L - weight i) * amplitude i ^ 2) = 0 ↔
        ∀ i, weight i < L → amplitude i = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hNonneg i)]
      constructor
      · intro h i hi
        have hTerm := h i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hTerm).resolve_left (sub_pos.mpr hi).ne')
      · intro h i _
        by_cases hi : weight i < L
        · simp [h i hi]
        · rw [le_antisymm (hMax i) (le_of_not_gt hi), sub_self, zero_mul]
    rw [hGap] at hZero
    rw [← hZero]
    constructor <;> intro h <;> linarith [mul_comm L (∑ i, amplitude i ^ 2)]

/-- Occupying one maximizing mode realizes any prescribed nonnegative helicity. -/
theorem woltjer_finite_attains {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weight : ι → ℝ) (L H : ℝ) (hL : 0 < L) (hH : 0 ≤ H)
    (mode : ι) (hMode : weight mode = L) :
    ∃ amplitude : ι → ℝ,
      (∑ i, weight i * amplitude i ^ 2) = H ∧
      (∑ i, amplitude i ^ 2) = H / L := by
  have hs : Real.sqrt (H / L) ^ 2 = H / L := Real.sq_sqrt (div_nonneg hH hL.le)
  refine ⟨fun i ↦ if i = mode then Real.sqrt (H / L) else 0, ?_, ?_⟩
  · simp only [ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ mode), hMode, hs]
    field_simp [hL.ne']
  · simp only [ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ mode), hs]

end Coelestis.Plasma
