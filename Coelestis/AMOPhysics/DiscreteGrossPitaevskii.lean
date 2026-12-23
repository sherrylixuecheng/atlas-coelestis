import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A discrete Gross–Pitaevskii ground-state identity (AM-42)

The real lattice amplitudes have fixed squared mass. The site potential is arbitrary, the
hopping matrix is symmetric and nonnegative, and the on-site quartic interaction is repulsive.
A supplied strictly positive stationary state is a ground state: subtract its stationary equation
from the energy to write the excess as a weighted square of amplitude-ratio differences and
a square of the density differences. For strictly positive hopping between every pair of distinct
sites, the only real minimizers are the stationary state and its negative.

This finite lattice model leaves the continuum harmonic-trap problem AM-27 open.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Discrete Gross–Pitaevskii energy with real amplitudes. The hopping sum runs over ordered pairs. -/
noncomputable def discreteGPEnergy (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (u : ι → ℝ) : ℝ :=
  (∑ i, (V i * u i ^ 2 + g / 2 * u i ^ 4)) - ∑ i, ∑ j, w i j * u i * u j

/-- Exact energy excess relative to a positive stationary state at the same squared mass. -/
theorem discrete_gp_energy_gap (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ)
    (u v : ι → ℝ) (hsymm : ∀ i j, w i j = w j i) (hu : ∀ i, 0 < u i)
    (hMass : ∑ i, v i ^ 2 = ∑ i, u i ^ 2)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    discreteGPEnergy V w g v - discreteGPEnergy V w g u =
      (∑ i, ∑ j, w i j * (u i * u j) / 2 * (v i / u i - v j / u j) ^ 2) +
        ∑ i, g / 2 * (v i ^ 2 - u i ^ 2) ^ 2 := by
  have hPair (x : ι → ℝ) :
      (∑ i, (∑ j, w i j * u j) * (x i ^ 2 / u i)) -
        (∑ i, ∑ j, w i j * x i * x j) =
      ∑ i, ∑ j, w i j * (u i * u j) / 2 * (x i / u i - x j / u j) ^ 2 := by
    have hSwap :
        (∑ i, ∑ j, w i j * u i * (x j ^ 2 / u j) / 2) =
          ∑ i, ∑ j, w i j * u j * (x i ^ 2 / u i) / 2 := by
      rw [Finset.sum_comm]
      simp only [hsymm]
    simp_rw [Finset.sum_mul]
    calc
      _ = (∑ i, ∑ j, w i j * u j * (x i ^ 2 / u i) / 2) +
            (∑ i, ∑ j, w i j * u i * (x j ^ 2 / u j) / 2) -
            (∑ i, ∑ j, w i j * x i * x j) := by
        rw [hSwap]
        simp_rw [← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        field_simp [ne_of_gt (hu i), ne_of_gt (hu j)]
        ring
  have hSite (x : ι → ℝ) :
      discreteGPEnergy V w g x =
        μ * (∑ i, x i ^ 2) +
        (∑ i, ∑ j, w i j * (u i * u j) / 2 * (x i / u i - x j / u j) ^ 2) +
        (∑ i, (g / 2 * x i ^ 4 - g * u i ^ 2 * x i ^ 2)) := by
    rw [discreteGPEnergy, ← hPair, Finset.mul_sum]
    symm
    calc
      _ = (∑ i, (μ * x i ^ 2 + (∑ j, w i j * u j) * (x i ^ 2 / u i) +
            (g / 2 * x i ^ 4 - g * u i ^ 2 * x i ^ 2))) -
          (∑ i, ∑ j, w i j * x i * x j) := by
        simp_rw [Finset.sum_add_distrib]
        ring
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have hV : V i = μ + (∑ j, w i j * u j) / u i - g * u i ^ 2 := by
          field_simp [ne_of_gt (hu i)]
          linarith [hStationary i]
        rw [hV]
        ring
  rw [hSite u, hSite v, hMass]
  simp only [div_self (ne_of_gt (hu _))]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero,
    add_zero]
  calc
    _ = (∑ i, ∑ j, w i j * (u i * u j) / 2 * (v i / u i - v j / u j) ^ 2) +
          ((∑ i, (g / 2 * v i ^ 4 - g * u i ^ 2 * v i ^ 2)) -
            ∑ i, (g / 2 * u i ^ 4 - g * u i ^ 2 * u i ^ 2)) := by ring
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A positive stationary state minimizes the energy, with equality only up to overall sign. -/
theorem discrete_gp_minimizer (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ)
    (u v : ι → ℝ) (hsymm : ∀ i j, w i j = w j i)
    (hw : ∀ i j, 0 ≤ w i j) (hHop : ∀ i j, i ≠ j → 0 < w i j)
    (hg : 0 < g) (hu : ∀ i, 0 < u i) (hMass : ∑ i, v i ^ 2 = ∑ i, u i ^ 2)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
      (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  let A (i j : ι) := w i j * (u i * u j) / 2 * (v i / u i - v j / u j) ^ 2
  let B (i : ι) := g / 2 * (v i ^ 2 - u i ^ 2) ^ 2
  have hA (i j : ι) : 0 ≤ A i j := by
    exact mul_nonneg (div_nonneg (mul_nonneg (hw i j)
      (mul_nonneg (hu i).le (hu j).le)) (by norm_num)) (sq_nonneg _)
  have hB (i : ι) : 0 ≤ B i := by
    dsimp [B]
    positivity
  have hAsum (i : ι) : 0 ≤ ∑ j, A i j := Finset.sum_nonneg fun j _ => hA i j
  have hAA : 0 ≤ ∑ i, ∑ j, A i j := Finset.sum_nonneg fun i _ => hAsum i
  have hBB : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
  have hgap : discreteGPEnergy V w g v - discreteGPEnergy V w g u =
      (∑ i, ∑ j, A i j) + ∑ i, B i :=
    discrete_gp_energy_gap V w g μ u v hsymm hu hMass hStationary
  refine ⟨sub_nonneg.mp (hgap.symm ▸ add_nonneg hAA hBB), ?_⟩
  constructor
  · intro hEq
    have hAzero : (∑ i, ∑ j, A i j) = 0 := by linarith
    have hBzero : (∑ i, B i) = 0 := by linarith
    have hRatio (i j : ι) : v i / u i = v j / u j := by
      by_cases hij : i = j
      · rw [hij]
      have hRow : (∑ k, A i k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hAsum k)).mp hAzero i
          (Finset.mem_univ i)
      have hTerm : A i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hA i k)).mp hRow j
          (Finset.mem_univ j)
      have hCoeff : 0 < w i j * (u i * u j) / 2 := by
        exact div_pos (mul_pos (hHop i j hij) (mul_pos (hu i) (hu j))) (by norm_num)
      dsimp [A] at hTerm
      have hDiff : v i / u i - v j / u j = 0 := by
        rcases mul_eq_zero.mp hTerm with h | h
        · exact (ne_of_gt hCoeff h).elim
        · nlinarith
      exact sub_eq_zero.mp hDiff
    classical
    by_cases hI : Nonempty ι
    · let i₀ := Classical.choice hI
      have hTerm : B i₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hB k)).mp hBzero i₀
          (Finset.mem_univ i₀)
      have hDensity : v i₀ ^ 2 = u i₀ ^ 2 := by
        dsimp [B] at hTerm
        rcases mul_eq_zero.mp hTerm with h | h
        · linarith
        · have hDensityZero : v i₀ ^ 2 - u i₀ ^ 2 = 0 := by nlinarith
          linarith
      have hSign : v i₀ = u i₀ ∨ v i₀ = -u i₀ := by
        have hProduct : (v i₀ - u i₀) * (v i₀ + u i₀) = 0 := by nlinarith
        exact (mul_eq_zero.mp hProduct).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      rcases hSign with h | h
      · left
        funext i
        apply (div_eq_one_iff_eq (ne_of_gt (hu i))).mp
        rw [hRatio i i₀, h, div_self (ne_of_gt (hu i₀))]
      · right
        funext i
        have hi := hRatio i i₀
        rw [h, neg_div, div_self (ne_of_gt (hu i₀))] at hi
        simpa using (div_eq_iff (ne_of_gt (hu i))).mp hi
    · exact Or.inl (funext fun i => False.elim (hI ⟨i⟩))
  · rintro (rfl | rfl)
    · rfl
    · simp [discreteGPEnergy, show Even (4 : ℕ) from ⟨2, rfl⟩]

end Coelestis.AMOPhysics
