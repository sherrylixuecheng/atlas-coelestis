import Coelestis.QuantumFoundations.WignerTwoNPlusOne
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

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
covered. Catalogue: QM-06 (extends QM-08.1). Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Catalan majorant of the Rayleigh–Schrödinger state corrections.** -/
theorem rsState_norm_le (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hGap : ∀ i, i ≠ g → d ≤ |e g - e i|)
    (hV : ∀ x : ι → ℂ, ‖V *ᵥ x‖ ≤ v * ‖x‖) (k : ℕ) :
    ‖rsState e V g k‖ ≤ catalan k * (v / d) ^ k := by
  let r := v / d
  have hr : 0 ≤ r := div_nonneg hv hd.le
  let ψ := rsState e V g
  have majorant : ∀ k, ‖ψ k‖ ≤ (catalan k : ℝ) * r ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        simp only [catalan_zero, Nat.cast_one, pow_zero, mul_one]
        apply (pi_norm_le_iff_of_nonneg zero_le_one).2
        intro i
        by_cases hi : i = g
        · subst i
          simp [ψ, rsState]
        · simp [ψ, rsState, Pi.single_eq_of_ne hi]
      | succ k =>
        have hBoundNonneg : 0 ≤ (catalan (k + 1) : ℝ) * r ^ (k + 1) := by positivity
        apply (pi_norm_le_iff_of_nonneg hBoundNonneg).2
        intro i
        by_cases hi : i = g
        · subst i
          simp [ψ, rsState]
          positivity
        · have castGap : d ≤ ‖((e g - e i : ℝ) : ℂ)‖ := by
            simpa only [Complex.norm_real, Real.norm_eq_abs] using hGap i hi
          have hVBound (j : ℕ) (hj : j ≤ k) (a : ι) :
              ‖(V *ᵥ ψ j) a‖ ≤ v * ((catalan j : ℝ) * r ^ j) :=
            (norm_le_pi_norm (V *ᵥ ψ j) a).trans ((hV _).trans
              (mul_le_mul_of_nonneg_left (ih j (Nat.lt_succ_of_le hj)) hv))
          have hTerm (j : Fin k) :
              ‖(V *ᵥ ψ j) g * ψ (k - j) i‖ ≤
                v * ((catalan j : ℝ) * (catalan (k - j) : ℝ) * r ^ k) := by
            have hj : (j : ℕ) ≤ k := Nat.le_of_lt j.isLt
            have hn : ‖ψ (k - j) i‖ ≤ (catalan (k - j) : ℝ) * r ^ (k - j) :=
              (norm_le_pi_norm _ _).trans (ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _)))
            calc
              _ ≤ (v * ((catalan j : ℝ) * r ^ (j : ℕ))) *
                  ((catalan (k - j) : ℝ) * r ^ (k - j)) := by
                rw [norm_mul]
                exact mul_le_mul (hVBound j hj g) hn (norm_nonneg _) (by positivity)
              _ = v * ((catalan j : ℝ) * (catalan (k - j) : ℝ) * (r ^ (j : ℕ) * r ^ (k - j))) := by ring
              _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj]
          have hCatalan : (catalan (k + 1) : ℝ) =
              (∑ j : Fin k, (catalan j : ℝ) * (catalan (k - j) : ℝ)) + catalan k := by
            rw [catalan_succ, Nat.cast_sum, Fin.sum_univ_castSucc]
            simp only [Nat.cast_mul, Fin.val_castSucc, Fin.val_last, Nat.sub_self, catalan_zero,
              Nat.cast_one, mul_one]
          have hNum :
              ‖(V *ᵥ ψ k) i - ∑ j : Fin k, (V *ᵥ ψ j) g * ψ (k - j) i‖ ≤
                v * ((catalan (k + 1) : ℝ) * r ^ k) := by
            calc
              _ ≤ ‖(V *ᵥ ψ k) i‖ + ‖∑ j : Fin k, (V *ᵥ ψ j) g * ψ (k - j) i‖ := norm_sub_le _ _
              _ ≤ v * ((catalan k : ℝ) * r ^ k) +
                  ∑ j : Fin k, v * ((catalan j : ℝ) * (catalan (k - j) : ℝ) * r ^ k) :=
                add_le_add (hVBound k le_rfl i) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hTerm j))
              _ = _ := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, hCatalan]
                ring
          have hFormula : ψ (k + 1) i =
              ((V *ᵥ ψ k) i - ∑ j : Fin k, (V *ᵥ ψ j) g * ψ (k - j) i) / ((e g - e i : ℝ) : ℂ) := by
            simp [ψ, rsState, hi]
          rw [hFormula, norm_div]
          calc
            _ ≤ (v * ((catalan (k + 1) : ℝ) * r ^ k)) / d :=
              div_le_div₀ (by positivity) hNum hd castGap
            _ = _ := by rw [pow_succ]; dsimp [r]; ring
  exact majorant k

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
  let ψ := rsState e V g
  let E := rsEnergy e V g
  let q := 4 * (‖z‖ * v) / d
  have hq : 0 ≤ q := by positivity
  have hqLt : q < 1 := (div_lt_one hd).mpr hz
  have hGeo : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq hqLt
  have hCatalan (k : ℕ) : (catalan k : ℝ) ≤ 4 ^ k := by
    exact_mod_cast (show catalan k ≤ 4 ^ k from
      (by rw [catalan_eq_centralBinom_div]; exact Nat.div_le_self _ _ : catalan k ≤ Nat.centralBinom k).trans
        (Nat.centralBinom_le_four_pow k))
  have hBound (k : ℕ) : ‖z‖ ^ k * ‖ψ k‖ ≤ q ^ k := by
    calc
      _ ≤ ‖z‖ ^ k * ((catalan k : ℝ) * (v / d) ^ k) :=
        mul_le_mul_of_nonneg_left (rsState_norm_le e V g hd hv hGap hV k) (by positivity)
      _ ≤ ‖z‖ ^ k * ((4 : ℝ) ^ k * (v / d) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCatalan k) (by positivity)) (by positivity)
      _ = _ := by dsimp [q]; rw [← mul_pow, ← mul_pow]; congr 1; ring
  let state (i : ι) (k : ℕ) := z ^ k * ψ k i
  let energy (k : ℕ) := z ^ k * E k
  let pert (i : ι) (k : ℕ) := z ^ k * (V *ᵥ ψ k) i
  have hState (i : ι) : Summable (fun k => ‖state i k‖) :=
    hGeo.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by
      dsimp [state]
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity)).trans (hBound k))
  have hPert (i : ι) : Summable (fun k => ‖pert i k‖) := by
    apply (hGeo.mul_left v).of_nonneg_of_le (fun k => norm_nonneg _)
    intro k
    dsimp [pert]
    rw [norm_mul, norm_pow]
    have h := (norm_le_pi_norm (V *ᵥ ψ k) i).trans (hV (ψ k))
    calc
      _ ≤ ‖z‖ ^ k * (v * ‖ψ k‖) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = v * (‖z‖ ^ k * ‖ψ k‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBound k) hv
  have hEnergy : Summable (fun k => ‖energy k‖) := by
    apply (summable_nat_add_iff 1).mp
    convert (hPert g).mul_left ‖z‖ using 1
    funext k
    simp only [energy, E, rsEnergy, pert, pow_succ, norm_mul]
    ring
  have hNondegenerate : Nondegenerate e g := by
    intro i hi hEqual
    have h := hGap i hi
    have hZero : e g - e i = 0 := by linarith
    simp only [hZero, abs_zero] at h
    linarith
  have hEq : RSEquations e V g ψ E := rsEquations_rsState e V g hNondegenerate
  refine ⟨hState, hEnergy, ?_, ?_⟩
  · have hOnly (k : ℕ) : state g k = if k = 0 then 1 else 0 := by
      cases k with
      | zero => simp [state, hEq.reference]
      | succ k => simp [state, hEq.normalization]
    change (∑' k, state g k) = 1
    simp only [hOnly, tsum_ite_eq]
  · let ψTotal (i : ι) := ∑' k, state i k
    let shifted (i : ι) : ℕ → ℂ
      | 0 => 0
      | k + 1 => z * pert i k
    have hShift (i : ι) : Summable (shifted i) := by
      apply (summable_nat_add_iff 1).mp
      exact (hPert i).of_norm.mul_left z
    have hShiftSum (i : ι) : (∑' k, shifted i k) = z * ∑' k, pert i k := by
      rw [(hShift i).tsum_eq_zero_add]
      change 0 + (∑' k, z * pert i k) = _
      rw [zero_add, tsum_mul_left]
    have hMulVec (i : ι) : (V *ᵥ ψTotal) i = ∑' k, pert i k := by
      simp only [Matrix.mulVec, dotProduct, ψTotal]
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun j _ => (hState j).of_norm.mul_left (V i j))]
      congr 1
      funext k
      simp only [pert, Matrix.mulVec, dotProduct, state, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    funext i
    change ((Matrix.diagonal (fun j => (e j : ℂ)) + z • V) *ᵥ ψTotal) i =
      (∑' k, energy k) * ψTotal i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, hMulVec, ← hShiftSum]
    change (e i : ℂ) * (∑' k, state i k) + (∑' k, shifted i k) =
      (∑' k, energy k) * ∑' k, state i k
    rw [← tsum_mul_left, ← ((hState i).of_norm.mul_left (e i : ℂ)).tsum_add (hShift i),
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hEnergy (hState i)]
    congr 1
    funext k
    cases k with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, state, energy, shifted, pow_zero, one_mul,
        Nat.sub_zero, hEq.reference, hEq.zeroth, add_zero]
      by_cases hi : i = g
      · subst i
        rfl
      · simp [Pi.single_eq_of_ne hi]
    | succ k =>
      calc
        _ = z ^ (k + 1) * ((e i : ℂ) * ψ (k + 1) i + (V *ᵥ ψ k) i) := by
          simp [state, shifted, pert, pow_succ]
          ring
        _ = _ := by
          rw [hEq.order, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          simp only [energy, state]
          have hPow : z ^ j * z ^ (k + 1 - j) = z ^ (k + 1) := by
            rw [← pow_add, Nat.add_sub_of_le hj']
          rw [← hPow]
          ring

/-- **Nondegeneracy cannot be dropped.** For two equal levels and the Hermitian swap, the
Rayleigh–Schrödinger coefficient equations have no solution. -/
theorem rsEquations_degenerate_unsolvable :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧
      ¬ ∃ (ψ : ℕ → Fin 2 → ℂ) (E : ℕ → ℂ),
        RSEquations (fun _ : Fin 2 => (0 : ℝ)) !![0, 1; 1, 0] 0 ψ E := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨ψ, E, h⟩
    have h₁ := h.order 0 1
    simp [h.reference, h.zeroth, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Finset.sum_range_succ] at h₁

end Coelestis.QuantumFoundations
