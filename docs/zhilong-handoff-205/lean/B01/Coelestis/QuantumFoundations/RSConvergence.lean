import Coelestis.QuantumFoundations.WignerTwoNPlusOne
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# QM-06 · Convergence of the Rayleigh–Schrödinger series for a nondegenerate level

Finite basis, `H(z) = diag(e) + z V` with real `e` and any complex `V`. Let `d > 0` bound the gaps
`|e g − e i|` from below and let `v` bound the action of `V` in the supremum norm,
`‖V x‖ ≤ v ‖x‖` (for instance the largest absolute row sum). The recursive corrections of QM-08
satisfy `‖ψ⁽ᵏ⁾‖ ≤ C_k (v/d)ᵏ` with the Catalan numbers `C_k`, because the recursion reproduces
the Catalan convolution. Since `C_k ≤ 4ᵏ`, both series converge absolutely for `4 |z| v < d`, and a
Cauchy product shows that their sums satisfy the exact eigenvalue equation.

`rsEquations_degenerate_unsolvable`: without nondegeneracy the coefficient equations can have no
solution at all, already for two levels and a Hermitian `V`.

The optimal radius `d / (2 ‖V‖)` in operator norm, and series for a degenerate level, are not
covered. Catalogue: QM-06 (extends QM-08.1). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem catalan_le_four_pow (k : ℕ) : (catalan k : ℝ) ≤ 4 ^ k := by
  have h1 : catalan k ≤ Nat.centralBinom k := by
    have h := succ_mul_catalan_eq_centralBinom k
    nlinarith [Nat.zero_le (k * catalan k)]
  have h2 : Nat.centralBinom k ≤ 4 ^ k := by
    rw [Nat.centralBinom_eq_two_mul_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
      ← Nat.sum_range_choose (2 * k)]
    exact Finset.single_le_sum (f := fun m => (2 * k).choose m) (fun m _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  exact_mod_cast h1.trans h2

/-- **Catalan majorant of the Rayleigh–Schrödinger state corrections.** -/
theorem rsState_norm_le (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hGap : ∀ i, i ≠ g → d ≤ |e g - e i|)
    (hV : ∀ x : ι → ℂ, ‖V *ᵥ x‖ ≤ v * ‖x‖) (k : ℕ) :
    ‖rsState e V g k‖ ≤ catalan k * (v / d) ^ k := by
  have hr : 0 ≤ v / d := div_nonneg hv hd.le
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [rsState, catalan_zero, pow_zero, Nat.cast_one, mul_one]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      by_cases hi : i = g
      · subst hi
        simp
      · simp [Pi.single_eq_of_ne hi]
    · have hNonneg : 0 ≤ (catalan (k + 1) : ℝ) * (v / d) ^ (k + 1) := by positivity
      refine (pi_norm_le_iff_of_nonneg hNonneg).2 fun i => ?_
      rw [rsState]
      by_cases hi : i = g
      · simpa [hi] using hNonneg
      · simp only [hi, ↓reduceIte]
        have hAbs : ‖((e g - e i : ℝ) : ℂ)‖ = |e g - e i| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        have hAbsPos : 0 < |e g - e i| := hd.trans_le (hGap i hi)
        rw [norm_div, hAbs, div_le_iff₀ hAbsPos]
        have hFirst : ‖(V *ᵥ rsState e V g k) i‖ ≤ v * (catalan k * (v / d) ^ k) :=
          (norm_le_pi_norm _ i).trans ((hV _).trans
            (mul_le_mul_of_nonneg_left (ih k (by omega)) hv))
        have hTerm : ∀ j : Fin k,
            ‖(V *ᵥ rsState e V g j) g * rsState e V g (k - j) i‖ ≤
              v * (v / d) ^ k * ((catalan j : ℝ) * catalan (k - j)) := by
          intro j
          have hj : (j : ℕ) + (k - j) = k := by omega
          have hA : ‖(V *ᵥ rsState e V g j) g‖ ≤ v * (catalan j * (v / d) ^ (j : ℕ)) :=
            (norm_le_pi_norm _ g).trans ((hV _).trans
              (mul_le_mul_of_nonneg_left (ih j (by omega)) hv))
          have hB : ‖rsState e V g (k - j) i‖ ≤ catalan (k - j) * (v / d) ^ (k - (j : ℕ)) :=
            (norm_le_pi_norm _ i).trans (ih (k - j) (by omega))
          calc ‖(V *ᵥ rsState e V g j) g * rsState e V g (k - j) i‖
              = ‖(V *ᵥ rsState e V g j) g‖ * ‖rsState e V g (k - j) i‖ := norm_mul _ _
            _ ≤ (v * (catalan j * (v / d) ^ (j : ℕ))) *
                  (catalan (k - j) * (v / d) ^ (k - (j : ℕ))) :=
                mul_le_mul hA hB (norm_nonneg _) (by positivity)
            _ = v * ((v / d) ^ (j : ℕ) * (v / d) ^ (k - (j : ℕ))) *
                  ((catalan j : ℝ) * catalan (k - j)) := by ring
            _ = v * (v / d) ^ k * ((catalan j : ℝ) * catalan (k - j)) := by
                rw [← pow_add, hj]
        have hCatalan : (catalan k : ℝ) + ∑ j : Fin k, (catalan j : ℝ) * catalan (k - j) =
            catalan (k + 1) := by
          rw [catalan_succ, Fin.sum_univ_castSucc]
          push_cast
          simp [add_comm]
        have hNum : ‖(V *ᵥ rsState e V g k) i -
            ∑ j : Fin k, (V *ᵥ rsState e V g j) g * rsState e V g (k - j) i‖ ≤
              v * (v / d) ^ k * catalan (k + 1) := by
          calc _ ≤ ‖(V *ᵥ rsState e V g k) i‖ +
                ‖∑ j : Fin k, (V *ᵥ rsState e V g j) g * rsState e V g (k - j) i‖ :=
                norm_sub_le _ _
            _ ≤ v * (catalan k * (v / d) ^ k) +
                ∑ j : Fin k, v * (v / d) ^ k * ((catalan j : ℝ) * catalan (k - j)) :=
                add_le_add hFirst ((norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun j _ => hTerm j))
            _ = v * (v / d) ^ k * catalan (k + 1) := by
                rw [← Finset.mul_sum, ← hCatalan]
                ring
        refine hNum.trans ?_
        have hStep : (catalan (k + 1) : ℝ) * (v / d) ^ (k + 1) * d =
            v * (v / d) ^ k * catalan (k + 1) := by
          rw [pow_succ]
          field_simp
        rw [← hStep]
        exact mul_le_mul_of_nonneg_left (hGap i hi) hNonneg

private theorem state_term_le (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hGap : ∀ i, i ≠ g → d ≤ |e g - e i|)
    (hV : ∀ x : ι → ℂ, ‖V *ᵥ x‖ ≤ v * ‖x‖) (z : ℂ) (k : ℕ) (i : ι) :
    ‖z ^ k * rsState e V g k i‖ ≤ (4 * (‖z‖ * v / d)) ^ k := by
  have hr : 0 ≤ v / d := div_nonneg hv hd.le
  calc ‖z ^ k * rsState e V g k i‖ = ‖z‖ ^ k * ‖rsState e V g k i‖ := by
        rw [norm_mul, norm_pow]
    _ ≤ ‖z‖ ^ k * (4 ^ k * (v / d) ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_le_pi_norm _ i).trans
          ((rsState_norm_le e V g hd hv hGap hV k).trans ?_)
        exact mul_le_mul_of_nonneg_right (catalan_le_four_pow k) (by positivity)
    _ = (4 * (‖z‖ * v / d)) ^ k := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

/-- **The convergent Rayleigh–Schrödinger series give an exact eigenpair.** For `4 |z| v < d` the
state and energy series converge absolutely, the state has reference component one, and the sums
solve the eigenvalue equation of `diag(e) + z V`. -/
theorem rs_series_eigenpair (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hGap : ∀ i, i ≠ g → d ≤ |e g - e i|)
    (hV : ∀ x : ι → ℂ, ‖V *ᵥ x‖ ≤ v * ‖x‖) {z : ℂ} (hz : 4 * (‖z‖ * v) < d) :
    (∀ i, Summable fun k => ‖z ^ k * rsState e V g k i‖) ∧
      (Summable fun k => ‖z ^ k * rsEnergy e V g k‖) ∧
      (∑' k, z ^ k * rsState e V g k g) = 1 ∧
      (Matrix.diagonal (fun i => (e i : ℂ)) + z • V) *ᵥ
          (fun i => ∑' k, z ^ k * rsState e V g k i) =
        (∑' k, z ^ k * rsEnergy e V g k) • fun i => ∑' k, z ^ k * rsState e V g k i := by
  have hNondeg : Nondegenerate e g := fun i hi heq => by
    have h := hGap i hi
    rw [heq, sub_self, abs_zero] at h
    linarith
  have hRS := rsEquations_rsState e V g hNondeg
  have hq0 : 0 ≤ 4 * (‖z‖ * v / d) := by positivity
  have hq1 : 4 * (‖z‖ * v / d) < 1 := by
    rw [← mul_div_assoc, div_lt_one hd]
    exact hz
  have hGeom := summable_geometric_of_lt_one hq0 hq1
  have hState : ∀ i, Summable fun k => ‖z ^ k * rsState e V g k i‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => state_term_le e V g hd hv hGap hV z k i) hGeom
  have hStateC : ∀ i, Summable fun k => z ^ k * rsState e V g k i := fun i => (hState i).of_norm
  have hVstate : ∀ i, Summable fun k => z ^ k * (V *ᵥ rsState e V g k) i := by
    intro i
    have h : Summable fun k => ∑ j, V i j * (z ^ k * rsState e V g k j) :=
      summable_sum fun j _ => (hStateC j).mul_left (V i j)
    refine h.congr fun k => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hEnergy : Summable fun k => ‖z ^ k * rsEnergy e V g k‖ := by
    apply (summable_nat_add_iff 1).1
    have h : Summable fun k => ‖z‖ * ‖z ^ k * (V *ᵥ rsState e V g k) g‖ :=
      ((hVstate g).norm).mul_left ‖z‖
    refine h.congr fun k => ?_
    change ‖z‖ * ‖z ^ k * (V *ᵥ rsState e V g k) g‖ =
      ‖z ^ (k + 1) * (V *ᵥ rsState e V g k) g‖
    rw [← norm_mul]
    congr 1
    ring
  have hNorm : (∑' k, z ^ k * rsState e V g k g) = 1 := by
    rw [(hStateC g).tsum_eq_zero_add]
    have h0 : z ^ 0 * rsState e V g 0 g = 1 := by simp [hRS.reference]
    have h1 : ∀ k, z ^ (k + 1) * rsState e V g (k + 1) g = 0 := fun k => by
      rw [hRS.normalization k, mul_zero]
    rw [h0]
    simp only [h1, tsum_zero, add_zero]
  refine ⟨hState, hEnergy, hNorm, ?_⟩
  funext i
  -- the interaction term as a series
  have hInteraction : (V *ᵥ fun j => ∑' k, z ^ k * rsState e V g k j) i =
      ∑' k, z ^ k * (V *ᵥ rsState e V g k) i := by
    calc (V *ᵥ fun j => ∑' k, z ^ k * rsState e V g k j) i
        = ∑ j, ∑' k, V i j * (z ^ k * rsState e V g k j) := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => (tsum_mul_left).symm
      _ = ∑' k, ∑ j, V i j * (z ^ k * rsState e V g k j) :=
          (Summable.tsum_finsetSum fun j _ => (hStateC j).mul_left (V i j)).symm
      _ = ∑' k, z ^ k * (V *ᵥ rsState e V g k) i := by
          refine tsum_congr fun k => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- coefficients of the Cauchy product
  have hZero : ∑ j ∈ Finset.range (0 + 1),
      z ^ j * rsEnergy e V g j * (z ^ (0 - j) * rsState e V g (0 - j) i) =
        e i * (z ^ 0 * rsState e V g 0 i) := by
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_self, hRS.reference,
      hRS.zeroth]
    by_cases hi : i = g
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  have hSucc : ∀ k, ∑ j ∈ Finset.range (k + 1 + 1),
      z ^ j * rsEnergy e V g j * (z ^ (k + 1 - j) * rsState e V g (k + 1 - j) i) =
        e i * (z ^ (k + 1) * rsState e V g (k + 1) i) +
          z * (z ^ k * (V *ᵥ rsState e V g k) i) := by
    intro k
    calc _ = ∑ j ∈ Finset.range (k + 2),
          z ^ (k + 1) * (rsEnergy e V g j * rsState e V g (k + 1 - j) i) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j + (k + 1 - j) = k + 1 := by
            have := Finset.mem_range.mp hj
            omega
          have hPow : z ^ j * z ^ (k + 1 - j) = z ^ (k + 1) := by rw [← pow_add, hj']
          rw [← hPow]
          ring
      _ = z ^ (k + 1) * ((e i : ℂ) * rsState e V g (k + 1) i + (V *ᵥ rsState e V g k) i) := by
          rw [← Finset.mul_sum, ← hRS.order k i]
      _ = _ := by ring
  have hShift : Summable fun k => (e i : ℂ) * (z ^ (k + 1) * rsState e V g (k + 1) i) :=
    ((summable_nat_add_iff 1).2 (hStateC i)).mul_left _
  have hProdSummable : Summable fun n => ∑ j ∈ Finset.range (n + 1),
      z ^ j * rsEnergy e V g j * (z ^ (n - j) * rsState e V g (n - j) i) :=
    (summable_norm_sum_mul_range_of_summable_norm hEnergy (hState i)).of_norm
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]
  rw [hInteraction,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hEnergy (hState i),
    hProdSummable.tsum_eq_zero_add, hZero]
  simp only [hSucc]
  rw [hShift.tsum_add ((hVstate i).mul_left z), tsum_mul_left, tsum_mul_left,
    (hStateC i).tsum_eq_zero_add]
  ring

/-- **Nondegeneracy cannot be dropped.** For two equal levels and the Hermitian swap, the
Rayleigh–Schrödinger coefficient equations have no solution. -/
theorem rsEquations_degenerate_unsolvable :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧
      ¬ ∃ (ψ : ℕ → Fin 2 → ℂ) (E : ℕ → ℂ),
        RSEquations (fun _ : Fin 2 => (0 : ℝ)) !![0, 1; 1, 0] 0 ψ E := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · rintro ⟨ψ, E, h⟩
    have h1 := h.order 0 1
    have hE : E 0 = 0 := by simpa using h.zeroth
    simp [h.reference, hE, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Finset.sum_range_succ] at h1

end Coelestis.QuantumFoundations
