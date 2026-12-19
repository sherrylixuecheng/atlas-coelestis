import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# CP-05 · Onsager integral from the finite-width Ising transfer spectrum

For the isotropic, nearest-neighbour square-lattice Ising model at zero field, let
`K = β J > 0`. Its even-sector transfer dispersion is
`γ(q) = arcosh (s + 1 / s - cos q)` with `s = sinh(2K)`.
At periodic width `N`, the largest row-transfer eigenvalue obeys the
Onsager–Kaufman formula
`log Λ₀(N) = (N/2) log(2s) + (1/2) ∑ⱼ γ(2π(j + 1/2)/N)`.

We assume this finite-width spectral identity. We prove its per-site logarithm converges
to the Onsager integral using uniform continuity and midpoint quadrature. The argument
also applies at the critical coupling `s = 1`, where the dispersion is continuous even
though its arcosh argument reaches one. The limit is the reduced pressure `−β f` when
the normalized log largest eigenvalue is identified with the infinite-length strip
pressure. The identification with a spin partition sum and the transfer-matrix
diagonalization are outside this formalization.

See Onsager, Phys. Rev. 65, 117 (1944), and Izmailian and Hu, Phys. Rev. Lett. 86,
5160 (2001), Eqs. (5)–(8), https://arxiv.org/abs/cond-mat/0009102.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The isotropic square-lattice dispersion with momentum written as a fraction of a turn. -/
noncomputable def onsagerDispersion (K t : ℝ) : ℝ :=
  Real.arcosh (Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - Real.cos (2 * Real.pi * t))

private theorem two_le_sinh_add_inv (K : ℝ) (hK : 0 < K) :
    2 ≤ Real.sinh (2 * K) + 1 / Real.sinh (2 * K) := by
  have hS := Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * K)
  have hSq := sq_nonneg (Real.sinh (2 * K) - 1)
  have hDiv := div_nonneg hSq hS.le
  have hId : (Real.sinh (2 * K) - 1) ^ 2 / Real.sinh (2 * K) =
      Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - 2 := by
    field_simp
    ring
  rw [hId] at hDiv
  linarith

private theorem one_le_onsagerArgument (K t : ℝ) (hK : 0 < K) :
    1 ≤ Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - Real.cos (2 * Real.pi * t) := by
  linarith [two_le_sinh_add_inv K hK, Real.cos_le_one (2 * Real.pi * t)]

private theorem continuous_onsagerDispersion (K : ℝ) (hK : 0 < K) :
    Continuous (onsagerDispersion K) := by
  unfold onsagerDispersion
  exact Real.continuousOn_arcosh.comp_continuous (by fun_prop)
    (fun t => one_le_onsagerArgument K t hK)

private theorem midpointAverage_tendsto (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n + 1),
      f (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) / ((n : ℝ) + 1)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (by positivity)
  have hMesh := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hMesh δ hδ
  refine ⟨n₀, fun n hn => ?_⟩
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hSmall : 1 / N < δ := by
    have h := hn₀ n hn
    change dist (1 / N) 0 < δ at h
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hN)] using h
  let a (j : ℕ) : ℝ := (j : ℝ) / N
  let m (j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / N
  have ha (j : ℕ) : a j ≤ a (j + 1) := by
    apply (div_le_div_iff_of_pos_right hN).mpr
    exact_mod_cast Nat.le_succ j
  have hWidth (j : ℕ) : a (j + 1) - a j = 1 / N := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hCell (j : ℕ) (hj : j < n + 1) (x : ℝ) (hx : x ∈ Icc (a j) (a (j + 1))) :
      |f (m j) - f x| < ε / 2 := by
    have hRange : Icc (a j) (a (j + 1)) ⊆ Icc (0 : ℝ) 1 := by
      apply Icc_subset_Icc
      · dsimp [a]; positivity
      · apply (div_le_iff₀ hN).mpr
        simpa [N] using (Nat.cast_le.mpr (Nat.succ_le_of_lt hj) :
          ((j + 1 : ℕ) : ℝ) ≤ ↑(n + 1))
    have hm : m j ∈ Icc (a j) (a (j + 1)) := by
      constructor
      · apply (div_le_div_iff_of_pos_right hN).mpr
        linarith
      · apply (div_le_div_iff_of_pos_right hN).mpr
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
    have hDist : dist (m j) x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hm.1, hm.2, hx.1, hx.2, hWidth j]
    simpa only [Real.dist_eq] using hUniform (m j) (hRange hm) x (hRange hx) hDist
  have hSplit : (∫ t in (0 : ℝ)..1, f t) =
      ∑ j ∈ Finset.range (n + 1), ∫ t in a j..a (j + 1), f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (n := n + 1)
      (fun j _ => hf.intervalIntegrable (a j) (a (j + 1)))
    simpa [a, N, ne_of_gt hN] using h.symm
  have hLower (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (1 / N) * (f (m j) - ε / 2) ≤ ∫ t in a j..a (j + 1), f t := by
    rw [← hWidth j, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on (ha j) (by simp) (hf.intervalIntegrable _ _)
    intro x hx
    linarith [(abs_lt.mp (hCell j (Finset.mem_range.mp hj) x hx)).2]
  have hUpper (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (∫ t in a j..a (j + 1), f t) ≤ (1 / N) * (f (m j) + ε / 2) := by
    rw [← hWidth j, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on (ha j) (hf.intervalIntegrable _ _) (by simp)
    intro x hx
    linarith [(abs_lt.mp (hCell j (Finset.mem_range.mp hj) x hx)).1]
  have hL := Finset.sum_le_sum hLower
  have hU := Finset.sum_le_sum hUpper
  rw [← hSplit, ← Finset.mul_sum, Finset.sum_sub_distrib] at hL
  rw [← hSplit, ← Finset.mul_sum, Finset.sum_add_distrib] at hU
  have hCount : (∑ _j ∈ Finset.range (n + 1), ε / 2) = N * (ε / 2) := by
    simp [N]
  rw [hCount, mul_sub, ← mul_assoc, one_div_mul_cancel (ne_of_gt hN), one_mul] at hL
  rw [hCount, mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hN), one_mul] at hU
  change dist ((∑ j ∈ Finset.range (n + 1), f (m j)) / N) _ < ε
  rw [Real.dist_eq, abs_lt, div_eq_inv_mul, ← one_div]
  constructor <;> linarith

/-- The transfer dispersion closes at zero momentum precisely at the self-dual coupling. -/
theorem onsagerDispersion_zeroMomentum_eq_zero_iff (K : ℝ) (hK : 0 < K) :
    onsagerDispersion K 0 = 0 ↔ Real.sinh (2 * K) = 1 := by
  rw [onsagerDispersion, mul_zero, Real.cos_zero,
    Real.arcosh_eq_zero_iff (by simpa using one_le_onsagerArgument K 0 hK)]
  have hS := Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * K)
  constructor
  · intro h
    field_simp at h
    have hSq : (Real.sinh (2 * K) - 1) ^ 2 = 0 := by nlinarith
    nlinarith
  · intro h
    simp [h]

/-- The conditional bulk limit of the per-site logarithm of the leading transfer eigenvalue.
The index `n` corresponds to circumference `n + 1`. -/
theorem onsagerPressure_tendsto_of_transferSpectrum (K : ℝ) (hK : 0 < K)
    (leading : ℕ → ℝ)
    (hSpectrum : ∀ n : ℕ,
      Real.log (leading n) =
        ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) :
    Tendsto (fun n : ℕ => Real.log (leading n) / ((n : ℝ) + 1)) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  have hMidpoint := midpointAverage_tendsto (onsagerDispersion K)
    (continuous_onsagerDispersion K hK)
  have hLimit : Tendsto (fun n : ℕ =>
      Real.log (2 * Real.sinh (2 * K)) / 2 + (1 / 2 : ℝ) *
        ((∑ j ∈ Finset.range (n + 1),
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) :=
    tendsto_const_nhds.add (hMidpoint.const_mul _)
  apply hLimit.congr'
  filter_upwards with n
  rw [hSpectrum n]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end Coelestis.CriticalPhenomena
