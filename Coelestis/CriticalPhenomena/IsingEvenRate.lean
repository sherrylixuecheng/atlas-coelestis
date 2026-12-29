import Coelestis.CriticalPhenomena.IsingParitySector
import Coelestis.CriticalPhenomena.IsingUniformStripError
import Coelestis.CriticalPhenomena.OnsagerIsingLimit

/-!
# CP-05 · Even-sector growth and the positive transfer rate

For a periodic row of width `w + 1` at zero field, compare the projected
trace with the full trace by positivity and a uniform column ratio. For
positive isotropic coupling, the all-plus sign choice maximizes the even
sign sum of Kastening (2002), equations (37), (46) and (48). The identity
of that sum with the projected trace is a separate spectral hypothesis.
-/

set_option autoImplicit false
open Matrix Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- Trace of the transfer power composed with the even spin-flip projector. -/
noncomputable def isingEvenTrace (w : ℕ) (K : ℝ) (n : ℕ) : ℝ :=
  ∑ a, ((isingTorusTransfer w K ^ n) *ᵥ
    (isingEvenProjector (fun b => if b = a then 1 else 0))) a

/-- The all-plus log rate at the half-integer momenta. -/
noncomputable def isingEvenLogRate (w : ℕ) (K : ℝ) : ℝ :=
  ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
      onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))

/-- Each subset records the negative signs. The transfer normalization
is included once per row, and the empty subset gives the all-plus term. -/
noncomputable def isingEvenSignSum (w : ℕ) (K : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ (Finset.range (w + 1)).powerset.filter (fun s => Even s.card),
    Real.exp (((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        (if j ∈ s then -1 else 1) *
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) ^ n

theorem ising_even_trace_comparison (w : ℕ) (K : ℝ) (h : ℕ) :
    Matrix.trace (isingTorusTransfer w K ^ (h + 1)) ≤ 2 * isingEvenTrace w K (h + 1) ∧
    isingEvenTrace w K (h + 1) ≤ (1 + Real.exp (2 * |K| * ((w : ℝ) + 1))) *
      Matrix.trace (isingTorusTransfer w K ^ (h + 1)) := by
  let T := isingTorusTransfer w K
  let D := Real.exp (2 * |K| * ((w : ℝ) + 1))
  have nonneg (n : ℕ) (i j : Fin (w + 1) → Bool) : 0 ≤ (T ^ n) i j := by
    induction n generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (Real.exp_pos _).le
  have entry (a : Fin (w + 1) → Bool) :
      ((T ^ (h + 1)) *ᵥ (isingEvenProjector (fun b => if b = a then 1 else 0))) a =
        ((T ^ (h + 1)) a a + (T ^ (h + 1)) a (isingRowFlip a)) / 2 := by
    have flip (b : Fin (w + 1) → Bool) : isingRowFlip b = a ↔ b = isingRowFlip a := by
      constructor
      · intro e
        rw [← e, isingRowFlip_involutive]
      · intro e
        rw [e, isingRowFlip_involutive]
    simp only [Matrix.mulVec, dotProduct, isingEvenProjector, flip, ← mul_div_assoc,
      ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    simp
  unfold isingEvenTrace Matrix.trace
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    rw [Matrix.diag_apply, entry]
    linarith [nonneg (h + 1) a (isingRowFlip a)]
  · apply Finset.sum_le_sum
    intro a _
    rw [Matrix.diag_apply, entry]
    have cmp : (T ^ (h + 1)) a (isingRowFlip a) ≤ D * (T ^ (h + 1)) a a := by
      simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => calc
        _ ≤ (T ^ h) a k * (D * T k a) :=
          mul_le_mul_of_nonneg_left (ising_target_row_ratio w K k _ _) (nonneg h a k)
        _ = _ := by ring
    change _ ≤ (1 + D) * (T ^ (h + 1)) a a
    linarith [nonneg (h + 1) a a, nonneg (h + 1) a (isingRowFlip a)]

theorem ising_even_sign_sum_bounds (K : ℝ) (hK : 0 < K) (w h : ℕ) :
    Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenSignSum w K (h + 1) ∧
    isingEvenSignSum w K (h + 1) ≤ (2 : ℝ) ^ (w + 1) * Real.exp (isingEvenLogRate w K) ^ (h + 1) := by
  let S := (Finset.range (w + 1)).powerset.filter (fun s => Even s.card)
  have empty : ∅ ∈ S := by simp [S]
  have disp (t : ℝ) : 0 ≤ onsagerDispersion K t := by
    have hp := Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * K)
    have hd := div_nonneg (sq_nonneg (Real.sinh (2 * K) - 1)) hp.le
    have eq : (Real.sinh (2 * K) - 1) ^ 2 / Real.sinh (2 * K) =
        Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - 2 := by
      field_simp
      ring
    rw [eq] at hd
    exact Real.arcosh_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * t)])
  unfold isingEvenSignSum
  constructor
  · apply le_trans _ (Finset.single_le_sum (f := fun s => Real.exp
      (((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
          (if j ∈ s then -1 else 1) *
            onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) ^ (h + 1))
      (fun _ _ => by positivity) empty)
    simp [isingEvenLogRate]
  · have card : (S.card : ℝ) ≤ 2 ^ (w + 1) := by
      have le := Finset.card_filter_le (s := (Finset.range (w + 1)).powerset)
        (p := fun s => Even s.card)
      rw [Finset.card_powerset, Finset.card_range] at le
      exact_mod_cast le
    apply le_trans _ (mul_le_mul_of_nonneg_right card (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s _
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_le_exp]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro j _
    split
    · linarith [disp (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))]
    · exact le_of_eq (one_mul _)

theorem ising_even_bounds_of_sign_sum (K : ℝ) (hK : 0 < K) (w : ℕ)
    (hs : ∀ h : ℕ, isingEvenTrace w K (h + 1) = isingEvenSignSum w K (h + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenTrace w K (h + 1) ∧
      isingEvenTrace w K (h + 1) ≤ C * Real.exp (isingEvenLogRate w K) ^ (h + 1) := by
  refine ⟨2 ^ (w + 1), by positivity, fun h => ?_⟩
  rw [hs]
  exact ising_even_sign_sum_bounds K hK w h

theorem ising_log_perron_of_even_bounds (K : ℝ) (w : ℕ) (r : ℝ)
    (v : (Fin (w + 1) → Bool) → ℝ) (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTorusTransfer w K *ᵥ v = r • v)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenTrace w K (h + 1) ∧
      isingEvenTrace w K (h + 1) ≤ C * Real.exp (isingEvenLogRate w K) ^ (h + 1)) :
    Real.log r = isingEvenLogRate w K := by
  obtain ⟨C, hc, bounds⟩ := hb
  let D := Real.exp (2 * |K| * ((w : ℝ) + 1))
  have hd : 0 < D := Real.exp_pos _
  let L := isingEvenLogRate w K
  have lim (a : ℝ) : Tendsto (fun h : ℕ => a / ((h : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := a)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have low : L - Real.log r ≤ 0 := by
    apply ge_of_tendsto (lim (Real.log ((1 + D) * D)))
    filter_upwards with h
    have full := ising_trace_column_bound (isingTorusTransfer w K) v r D
      (fun _ _ => (Real.exp_pos _).le) hv he (ising_target_row_ratio w K) h
    have even := ising_even_trace_comparison w K h
    have estimate : Real.exp L ^ (h + 1) ≤ ((1 + D) * D) * r ^ (h + 1) := by
      rw [mul_assoc]
      exact (bounds h).1.trans (even.2.trans (mul_le_mul_of_nonneg_left full.2 (by positivity)))
    have logs := Real.log_le_log (pow_pos (Real.exp_pos L) (h + 1)) estimate
    rw [Real.log_mul (by positivity) (pow_pos hr _).ne', Real.log_pow,
      Real.log_exp, Real.log_pow] at logs
    push_cast at logs
    rw [le_div_iff₀ (by positivity)]
    linarith
  have high : Real.log r - L ≤ 0 := by
    apply ge_of_tendsto (lim (Real.log (D * (2 * C))))
    filter_upwards with h
    have full := ising_trace_column_bound (isingTorusTransfer w K) v r D
      (fun _ _ => (Real.exp_pos _).le) hv he (ising_target_row_ratio w K) h
    have even := ising_even_trace_comparison w K h
    have estimate : r ^ (h + 1) ≤ D * (2 * C) * Real.exp L ^ (h + 1) := by
      rw [mul_assoc, mul_assoc]
      exact full.1.trans (mul_le_mul_of_nonneg_left
        (even.1.trans (mul_le_mul_of_nonneg_left (bounds h).2 (by norm_num))) hd.le)
    have logs := Real.log_le_log (pow_pos hr (h + 1)) estimate
    rw [Real.log_mul (by positivity) (pow_pos (Real.exp_pos L) _).ne',
      Real.log_pow, Real.log_pow, Real.log_exp] at logs
    push_cast at logs
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact le_antisymm (sub_nonpos.mp high) (sub_nonpos.mp low)

theorem ising_even_rate (K : ℝ) (w : ℕ)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      Real.exp (isingEvenLogRate w K) ^ (h + 1) ≤ isingEvenTrace w K (h + 1) ∧
      isingEvenTrace w K (h + 1) ≤ C * Real.exp (isingEvenLogRate w K) ^ (h + 1)) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Real.log r = isingEvenLogRate w K := by
  obtain ⟨r, hr, v, hv, he⟩ := ising_transfer_positive_eigenpair w K
  exact ⟨r, hr, v, hv, he, ising_log_perron_of_even_bounds K w r v hr hv he hb⟩

theorem ising_even_rate_of_sign_sum (K : ℝ) (hK : 0 < K) (w : ℕ)
    (hs : ∀ h : ℕ, isingEvenTrace w K (h + 1) = isingEvenSignSum w K (h + 1)) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Real.log r = isingEvenLogRate w K := by
  exact ising_even_rate K w (ising_even_bounds_of_sign_sum K hK w hs)

end Coelestis.CriticalPhenomena
