import CoelestisStatements.CriticalPhenomena.IsingPositiveEigenpair

/-!
# CP-05 · A uniform finite-height error for the Ising torus

A change of the target row changes only the vertical bonds. Hence the
columns of every positive power are comparable by the same factor,
independent of height. Averaging the comparison with a Perron vector
bounds the trace in both directions without a dimension prefactor.
-/

set_option autoImplicit false
open Matrix
open CondensedMatter (IsingModel)
namespace Coelestis.CriticalPhenomena

theorem ising_trace_column_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (v : ι → ℝ) (r D : ℝ)
    (ht : ∀ i j, 0 ≤ T i j) (hv : ∀ i, 0 < v i) (he : T *ᵥ v = r • v)
    (hc : ∀ i j k, T i j ≤ D * T i k) (h : ℕ) :
    r^(h+1) ≤ D * trace (T^(h+1)) ∧ trace (T^(h+1)) ≤ D * r^(h+1) := by
  have nonnegative (n : ℕ) (i j : ι) : 0 ≤ (T ^ n) i j := by
    induction n generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (ht k j)
  have eigen_pow (n : ℕ) : T ^ n *ᵥ v = r ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, he, smul_smul, pow_succ]
  let M := T ^ (h + 1)
  let S := ∑ j, v j
  let R := r ^ (h + 1)
  have hs : 0 < S := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have comparison (i j k : ι) : M i j ≤ D * M i k := by
    change (T ^ (h + 1)) i j ≤ D * (T ^ (h + 1)) i k
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => calc
      _ ≤ (T ^ h) i l * (D * T l k) :=
        mul_le_mul_of_nonneg_left (hc l j k) (nonnegative h i l)
      _ = _ := mul_left_comm _ _ _
  have eigen_row (i : ι) : ∑ j, M i j * v j = R * v i := congrFun (eigen_pow _) i
  have row_lower (i : ι) : R * v i ≤ (D * M i i) * S := by
    rw [← eigen_row i]
    change _ ≤ (D * M i i) * (∑ j, v j)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (comparison i j i) (hv j).le
  have row_upper (i : ι) : M i i * S ≤ D * (R * v i) := by
    rw [← eigen_row i]
    change M i i * (∑ j, v j) ≤ _
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => calc
      _ ≤ (D * M i j) * v j := mul_le_mul_of_nonneg_right (comparison i i j) (hv j).le
      _ = _ := mul_assoc _ _ _
  change R ≤ D * trace M ∧ trace M ≤ D * R
  constructor
  · apply le_of_mul_le_mul_right _ hs
    simpa only [trace, diag, ← Finset.mul_sum, ← Finset.sum_mul] using
      (Finset.sum_le_sum fun i _ => row_lower i)
  · apply le_of_mul_le_mul_right _ hs
    simpa only [trace, diag, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc] using
      (Finset.sum_le_sum fun i _ => row_upper i)

theorem ising_target_row_ratio (w : ℕ) (K : ℝ) (a b c : Fin (w+1) → Bool) :
    isingTorusTransfer w K a b ≤
      Real.exp (2 * |K| * ((w:ℝ)+1)) * isingTorusTransfer w K a c := by
  have pair_bound (x y : ℝ) (hx : |x| = 1) (hy : |y| = 1) : K * (x - y) ≤ 2 * |K| := by
    calc
      _ ≤ |K * (x - y)| := le_abs_self _
      _ = |K| * |x - y| := abs_mul _ _
      _ ≤ |K| * (|x| + |y|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ = _ := by rw [hx, hy]; ring
  have bond (i : Fin (w + 1)) :
      K * (IsingModel.spin (a i) * IsingModel.spin (b i)) -
        K * (IsingModel.spin (a i) * IsingModel.spin (c i)) ≤ 2 * |K| := by
    rw [← mul_sub]
    apply pair_bound <;> simp only [abs_mul, IsingModel.abs_spin, mul_one]
  unfold isingTorusTransfer
  rw [← Real.exp_add, Real.exp_le_exp]
  apply sub_le_iff_le_add.mp
  simp only [← mul_sub, ← Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
  rw [Finset.mul_sum]
  have estimate := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bond i)
  simpa only [← mul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm ((w : ℝ) + 1)] using estimate

noncomputable def isingPeriodicPressure (w h : ℕ) (K : ℝ) : ℝ :=
  Real.log (isingTorusPartition w h K) / ((h:ℝ)+1) / ((w:ℝ)+1)

theorem ising_uniform_strip_error (w : ℕ) (K : ℝ) :
    ∃ p : ℝ, ∀ h : ℕ,
      |isingPeriodicPressure w h K - p| ≤ 2 * |K| / ((h:ℝ)+1) := by
  obtain ⟨r, hr, v, hv, eigen⟩ := ising_transfer_positive_eigenpair w K
  refine ⟨Real.log r / ((w : ℝ) + 1), fun h => ?_⟩
  let Z := isingTorusPartition w h K
  let C := 2 * |K| * ((w : ℝ) + 1)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have comparison := ising_trace_column_bound (isingTorusTransfer w K) v r (Real.exp C)
    (fun _ _ => (Real.exp_pos _).le) hv eigen (ising_target_row_ratio w K) h
  rw [← isingTorusPartition_eq_trace] at comparison
  have lo := Real.log_le_log (pow_pos hr (h + 1)) comparison.1
  have hi := Real.log_le_log hZ comparison.2
  have logscale : Real.log (r ^ (h + 1)) = ((h : ℝ) + 1) * Real.log r := by
    rw [Real.log_pow]; push_cast; rfl
  rw [logscale, Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at lo
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hr (h + 1)).ne', Real.log_exp, logscale] at hi
  have hheight : (0 : ℝ) < h + 1 := by positivity
  have hwidth : (0 : ℝ) < w + 1 := by positivity
  have scaled : |Real.log Z - ((h : ℝ) + 1) * Real.log r| ≤ C :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |Real.log Z - ((h : ℝ) + 1) * Real.log r| / (((h : ℝ) + 1) * ((w : ℝ) + 1)) := by
      unfold isingPeriodicPressure
      change |Real.log Z / ((h : ℝ) + 1) / ((w : ℝ) + 1) - Real.log r / ((w : ℝ) + 1)| = _
      have rearrange : Real.log Z / ((h : ℝ) + 1) / ((w : ℝ) + 1) - Real.log r / ((w : ℝ) + 1) =
          (Real.log Z - ((h : ℝ) + 1) * Real.log r) / (((h : ℝ) + 1) * ((w : ℝ) + 1)) := by
        field_simp
      rw [rearrange, abs_div, abs_of_pos (mul_pos hheight hwidth)]
    _ ≤ C / (((h : ℝ) + 1) * ((w : ℝ) + 1)) :=
      div_le_div_of_nonneg_right scaled (mul_nonneg hheight.le hwidth.le)
    _ = _ := by dsimp [C]; field_simp

end CoelestisStatements.CriticalPhenomena
