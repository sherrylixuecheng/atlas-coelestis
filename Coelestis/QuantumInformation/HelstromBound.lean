import Coelestis.QuantumInformation.FuchsVanDeGraaf

/-!
# Helstrom bound for binary quantum state discrimination (proofs)

Finite-dimensional density matrices `ρ₀ ρ₁ : QIT.State a` over a finite index type `a`, prior
weights `p₀ p₁ : ℝ` with `p₀ + p₁ = 1`, and a two-outcome measurement `(M₀, 1 − M₀)` with
`0 ≤ M₀ ≤ 1` (both `M₀` and `1 − M₀` positive semidefinite). The success probability is
`P(M₀) = p₀ Re tr(M₀ ρ₀) + p₁ Re tr((1 − M₀) ρ₁)` and `Δ = p₀ ρ₀ − p₁ ρ₁`. The trace norm is
Lean-QIT's `‖M‖₁ = tr √(Mᴴ M)` (`QIT.traceNorm`), the same one QI-30 uses.

Proved here:

* `helstrom_upper`: `P(M₀) ≤ ½ (1 + ‖Δ‖₁)` for every such `M₀`;
* `helstrom_attained`: if `Δ = V diag(r) Vᴴ` with `Vᴴ V = 1` and `r` real, the projector
  `P₊ = V diag(1_{rᵢ > 0}) Vᴴ` onto the positive spectral subspace of `Δ` satisfies
  `0 ≤ P₊ ≤ 1`, `P₊² = P₊` and `P(P₊) = ½ (1 + ‖Δ‖₁)`;
* `helstrom_max`: `½ (1 + ‖Δ‖₁)` is the greatest success probability over all two-outcome
  measurements (the spectral decomposition is taken from Mathlib's spectral theorem);
* `helstrom_equal_priors`: for `p₀ = p₁ = ½` the maximum is `½ (1 + D(ρ₀, ρ₁))`, with the
  trace distance `D = ½ ‖ρ₀ − ρ₁‖₁` of QI-30 (`fvdgTraceDistance`).

The priors are not assumed nonnegative: the bound and its attainment hold for any real weights
with `p₀ + p₁ = 1`, which includes every probability vector.

Proof sketch. `P(M₀) = p₁ + Re tr(M₀ Δ)` because `tr ρ₁ = 1`. Write `Δ = Δ₊ − Δ₋` with the
spectral positive and negative parts. Then `Re tr(M₀ Δ₋) ≥ 0` and `Re tr((1 − M₀) Δ₊) ≥ 0`, so
`Re tr(M₀ Δ) ≤ tr Δ₊ = Σ max(rᵢ, 0) = ½ (Σ |rᵢ| + Σ rᵢ) = ½ (‖Δ‖₁ + p₀ − p₁)`, using
`‖V diag(r) Vᴴ‖₁ = Σ |rᵢ|` and `tr Δ = p₀ − p₁`. The projector `P₊` gives `tr(P₊ Δ) = tr Δ₊`.

Not covered: infinite-dimensional states, more than two hypotheses (the finite-ensemble dual
certificate is the imported QI-94), and uniqueness of the optimal measurement.

Catalogue id: QI-139 (extension of QI-94).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Success probability `p₀ Re tr(M₀ ρ₀) + p₁ Re tr((1 − M₀) ρ₁)` of the two-outcome
measurement `(M₀, 1 − M₀)` guessing `ρ₀` on outcome 0 and `ρ₁` on outcome 1. -/
def helstromScore (p0 p1 : ℝ) (ρ0 ρ1 : State a) (M0 : CMatrix a) : ℝ :=
  p0 * (M0 * ρ0.matrix).trace.re + p1 * ((1 - M0) * ρ1.matrix).trace.re

/-- The Helstrom operator `Δ = p₀ ρ₀ − p₁ ρ₁`. -/
def helstromDelta (p0 p1 : ℝ) (ρ0 ρ1 : State a) : CMatrix a :=
  (p0 : ℂ) • ρ0.matrix - (p1 : ℂ) • ρ1.matrix

/-- The projector `V diag(1_{rᵢ > 0}) Vᴴ` onto the positive spectral subspace of
`V diag(r) Vᴴ`. -/
def helstromProjector (V : CMatrix a) (r : a → ℝ) : CMatrix a :=
  V * diagonal (fun i => ((if 0 < r i then 1 else 0 : ℝ) : ℂ)) * Vᴴ

/-! ### Helpers -/

private theorem helstrom_score_eq (p0 p1 : ℝ) (ρ0 ρ1 : State a) (M0 : CMatrix a) :
    helstromScore p0 p1 ρ0 ρ1 M0 = p1 + (M0 * helstromDelta p0 p1 ρ0 ρ1).trace.re := by
  simp only [helstromScore, helstromDelta, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, ρ1.trace_eq_one, smul_eq_mul,
    Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
  ring

private theorem helstrom_trace_delta (p0 p1 : ℝ) (ρ0 ρ1 : State a) :
    (helstromDelta p0 p1 ρ0 ρ1).trace.re = p0 - p1 := by
  simp only [helstromDelta, Matrix.trace_sub, Matrix.trace_smul, ρ0.trace_eq_one,
    ρ1.trace_eq_one, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]

private theorem helstrom_delta_isHermitian (p0 p1 : ℝ) (ρ0 ρ1 : State a) :
    (helstromDelta p0 p1 ρ0 ρ1).IsHermitian := by
  unfold helstromDelta
  exact (ρ0.pos.isHermitian.smul
    ((Complex.im_eq_zero_iff_isSelfAdjoint _).mp (Complex.ofReal_im p0))).sub
    (ρ1.pos.isHermitian.smul
      ((Complex.im_eq_zero_iff_isSelfAdjoint _).mp (Complex.ofReal_im p1)))

private theorem helstrom_exists_conjDiag {D : CMatrix a} (hD : D.IsHermitian) :
    ∃ V : CMatrix a, Vᴴ * V = 1 ∧
      ∃ r : a → ℝ, D = V * diagonal (fun i => (r i : ℂ)) * Vᴴ := by
  let V : CMatrix a := hD.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ))
  have hspec0 : D = V * Λ * star V := by
    simpa [V, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply] using hD.spectral_theorem
  have hV0 : star V * V = 1 := by
    simp [V, Unitary.coe_star_mul_self hD.eigenvectorUnitary]
  exact ⟨V, hV0, hD.eigenvalues, hspec0⟩

private theorem helstrom_max_eq (x : ℝ) : max x 0 = 1 / 2 * (|x| + x) := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

private theorem helstrom_sum_posPart (r : a → ℝ) :
    ∑ i, max (r i) 0 = 1 / 2 * (∑ i, |r i| + ∑ i, r i) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => helstrom_max_eq (r i))

private theorem helstrom_ind_mul (x : ℝ) : (if 0 < x then (1 : ℝ) else 0) * x = max x 0 := by
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.mp h)]

private theorem helstrom_ind_sq (x : ℝ) :
    (if 0 < x then (1 : ℝ) else 0) * (if 0 < x then (1 : ℝ) else 0) =
      (if 0 < x then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

/-- `Re tr(M Δ) ≤ Σ max(rᵢ, 0)` for `0 ≤ M ≤ 1` and `Δ = V diag(r) Vᴴ`. -/
private theorem helstrom_re_trace_le_posPart (M V : CMatrix a) (hM : M.PosSemidef)
    (hMI : (1 - M).PosSemidef) (hV : Vᴴ * V = 1) (r : a → ℝ) :
    (M * (V * diagonal (fun i => (r i : ℂ)) * Vᴴ)).trace.re ≤ ∑ i, max (r i) 0 := by
  obtain ⟨Dp, hDp⟩ : ∃ Dp : CMatrix a,
      Dp = V * diagonal (fun i => ((max (r i) 0 : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ Dm : CMatrix a,
      Dm = V * diagonal (fun i => ((max (-r i) 0 : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  have hfun : (fun i => (r i : ℂ)) =
      fun i => ((max (r i) 0 : ℝ) : ℂ) - ((max (-r i) 0 : ℝ) : ℂ) := by
    funext i
    rw [← Complex.ofReal_sub, fvdg_max_sub]
  have hdec : V * diagonal (fun i => (r i : ℂ)) * Vᴴ = Dp - Dm := by
    rw [hDp, hDm, fvdg_conjDiag_sub, hfun]
  have hDppos : Dp.PosSemidef := by
    rw [hDp]
    exact (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (le_max_right _ _))).mul_mul_conjTranspose_same V
  have hDmpos : Dm.PosSemidef := by
    rw [hDm]
    exact (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (le_max_right _ _))).mul_mul_conjTranspose_same V
  have h1 : 0 ≤ (M * Dm).trace.re := fvdg_re_trace_mul_nonneg hM hDmpos
  have h2 : 0 ≤ ((1 - M) * Dp).trace.re := fvdg_re_trace_mul_nonneg hMI hDppos
  have h3 : ((1 - M) * Dp).trace.re = Dp.trace.re - (M * Dp).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  have h4 : Dp.trace.re = ∑ i, max (r i) 0 := by
    rw [hDp, fvdg_conjDiag_trace V hV, Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [hdec, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-! ### Trace norm of a unitarily diagonalised Hermitian matrix -/

/-- `‖V diag(r) Vᴴ‖₁ = Σ |rᵢ|` for unitary `V` and real `r`. -/
theorem helstrom_traceNorm_conjDiag (V : CMatrix a) (hV : Vᴴ * V = 1) (r : a → ℝ) :
    traceNorm (V * diagonal (fun i => (r i : ℂ)) * Vᴴ) = ∑ i, |r i| := by
  show (psdSqrt ((V * diagonal (fun i => (r i : ℂ)) * Vᴴ)ᴴ *
    (V * diagonal (fun i => (r i : ℂ)) * Vᴴ))).trace.re = _
  rw [fvdg_conjDiag_conjTranspose V r, fvdg_conjDiag_mul V hV]
  have hfun : (fun i => (r i : ℂ) * (r i : ℂ)) = fun i => ((r i * r i : ℝ) : ℂ) := by
    funext i
    rw [Complex.ofReal_mul]
  rw [hfun, fvdg_psdSqrt_conjDiag V hV _ (fun i => mul_self_nonneg (r i)),
    fvdg_conjDiag_trace V hV, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.sqrt_mul_self_eq_abs]

/-! ### The Helstrom bound -/

/-- Helstrom upper bound: every two-outcome measurement `(M₀, 1 − M₀)` with `0 ≤ M₀ ≤ 1`
has success probability at most `½ (1 + ‖p₀ ρ₀ − p₁ ρ₁‖₁)`. -/
theorem helstrom_upper (p0 p1 : ℝ) (ρ0 ρ1 : State a) (hsum : p0 + p1 = 1) (M0 : CMatrix a)
    (hM0 : M0.PosSemidef) (hM0I : (1 - M0).PosSemidef) :
    helstromScore p0 p1 ρ0 ρ1 M0 ≤ 1 / 2 * (1 + traceNorm (helstromDelta p0 p1 ρ0 ρ1)) := by
  obtain ⟨V, hV, r, hspec⟩ := helstrom_exists_conjDiag (helstrom_delta_isHermitian p0 p1 ρ0 ρ1)
  have hle := helstrom_re_trace_le_posPart M0 V hM0 hM0I hV r
  rw [← hspec] at hle
  have hnorm : traceNorm (helstromDelta p0 p1 ρ0 ρ1) = ∑ i, |r i| := by
    rw [hspec]
    exact helstrom_traceNorm_conjDiag V hV r
  have htr : ∑ i, r i = p0 - p1 := by
    have h := helstrom_trace_delta p0 p1 ρ0 ρ1
    rw [hspec, fvdg_conjDiag_trace V hV, Complex.re_sum] at h
    simp only [Complex.ofReal_re] at h
    exact h
  rw [helstrom_sum_posPart r, htr] at hle
  rw [helstrom_score_eq, hnorm]
  linarith

/-- Helstrom attainment: for a spectral decomposition `Δ = V diag(r) Vᴴ` of
`Δ = p₀ ρ₀ − p₁ ρ₁`, the projector onto the positive spectral subspace of `Δ` is a valid
effect (`0 ≤ P₊ ≤ 1`, `P₊² = P₊`) whose success probability is `½ (1 + ‖Δ‖₁)`. -/
theorem helstrom_attained (p0 p1 : ℝ) (ρ0 ρ1 : State a) (hsum : p0 + p1 = 1)
    (V : CMatrix a) (hV : Vᴴ * V = 1) (r : a → ℝ)
    (hΔ : helstromDelta p0 p1 ρ0 ρ1 = V * diagonal (fun i => (r i : ℂ)) * Vᴴ) :
    (helstromProjector V r).PosSemidef ∧ (1 - helstromProjector V r).PosSemidef ∧
      helstromProjector V r * helstromProjector V r = helstromProjector V r ∧
      helstromScore p0 p1 ρ0 ρ1 (helstromProjector V r) =
        1 / 2 * (1 + traceNorm (helstromDelta p0 p1 ρ0 ρ1)) := by
  have hV2 : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hP : helstromProjector V r =
      V * diagonal (fun i => ((if 0 < r i then 1 else 0 : ℝ) : ℂ)) * Vᴴ := rfl
  have hind : ∀ i, 0 ≤ (if 0 < r i then (1 : ℝ) else 0) := fun i => by
    split_ifs <;> norm_num
  have hind' : ∀ i, 0 ≤ (1 - (if 0 < r i then (1 : ℝ) else 0)) := fun i => by
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP]
    exact (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (hind i))).mul_mul_conjTranspose_same V
  · have h1 : (1 : CMatrix a) = V * diagonal (fun _ => ((1 : ℝ) : ℂ)) * Vᴴ := by
      rw [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hV2]
    have hfun : (fun i => ((1 - (if 0 < r i then 1 else 0) : ℝ) : ℂ)) =
        fun i => ((1 : ℝ) : ℂ) - ((if 0 < r i then 1 else 0 : ℝ) : ℂ) := by
      funext i
      rw [Complex.ofReal_sub]
    have hEq : V * diagonal (fun i => ((1 - (if 0 < r i then 1 else 0) : ℝ) : ℂ)) * Vᴴ =
        1 - helstromProjector V r := by
      rw [hP, hfun, ← fvdg_conjDiag_sub, ← h1]
    rw [← hEq]
    exact (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (hind' i))).mul_mul_conjTranspose_same V
  · rw [hP, fvdg_conjDiag_mul V hV]
    have hfun : (fun i => ((if 0 < r i then 1 else 0 : ℝ) : ℂ) *
        ((if 0 < r i then 1 else 0 : ℝ) : ℂ)) =
        fun i => ((if 0 < r i then 1 else 0 : ℝ) : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, helstrom_ind_sq]
    rw [hfun]
  · have htr : ∑ i, r i = p0 - p1 := by
      have h := helstrom_trace_delta p0 p1 ρ0 ρ1
      rw [hΔ, fvdg_conjDiag_trace V hV, Complex.re_sum] at h
      simp only [Complex.ofReal_re] at h
      exact h
    have hPD : (helstromProjector V r * helstromDelta p0 p1 ρ0 ρ1).trace.re =
        ∑ i, max (r i) 0 := by
      rw [hP, hΔ, fvdg_conjDiag_mul V hV]
      have hfun : (fun i => ((if 0 < r i then 1 else 0 : ℝ) : ℂ) * (r i : ℂ)) =
          fun i => ((max (r i) 0 : ℝ) : ℂ) := by
        funext i
        rw [← Complex.ofReal_mul, helstrom_ind_mul]
      rw [hfun, fvdg_conjDiag_trace V hV, Complex.re_sum]
      simp only [Complex.ofReal_re]
    have hnorm : traceNorm (helstromDelta p0 p1 ρ0 ρ1) = ∑ i, |r i| := by
      rw [hΔ]
      exact helstrom_traceNorm_conjDiag V hV r
    rw [helstrom_score_eq, hPD, hnorm, helstrom_sum_posPart r, htr]
    linear_combination (1 / 2 : ℝ) * hsum

/-- Helstrom closed form: `½ (1 + ‖p₀ ρ₀ − p₁ ρ₁‖₁)` is the greatest success probability over
all two-outcome measurements `(M₀, 1 − M₀)` with `0 ≤ M₀ ≤ 1`. -/
theorem helstrom_max (p0 p1 : ℝ) (ρ0 ρ1 : State a) (hsum : p0 + p1 = 1) :
    IsGreatest {s : ℝ | ∃ M0 : CMatrix a, M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
        s = helstromScore p0 p1 ρ0 ρ1 M0}
      (1 / 2 * (1 + traceNorm (helstromDelta p0 p1 ρ0 ρ1))) := by
  obtain ⟨V, hV, r, hspec⟩ := helstrom_exists_conjDiag (helstrom_delta_isHermitian p0 p1 ρ0 ρ1)
  obtain ⟨hP, hPI, -, hscore⟩ := helstrom_attained p0 p1 ρ0 ρ1 hsum V hV r hspec
  constructor
  · rw [Set.mem_setOf_eq]
    exact ⟨helstromProjector V r, hP, hPI, hscore.symm⟩
  · rintro s ⟨M0, hM0, hM0I, rfl⟩
    exact helstrom_upper p0 p1 ρ0 ρ1 hsum M0 hM0 hM0I

/-- For equal priors, `‖½ ρ₀ − ½ ρ₁‖₁` is the QI-30 trace distance `D(ρ₀, ρ₁)`. -/
theorem helstrom_traceNorm_equal_priors (ρ0 ρ1 : State a) :
    traceNorm (helstromDelta (1 / 2) (1 / 2) ρ0 ρ1) = fvdgTraceDistance ρ0 ρ1 := by
  obtain ⟨V, hV, r, hspec⟩ :=
    helstrom_exists_conjDiag (helstrom_delta_isHermitian (1 / 2) (1 / 2) ρ0 ρ1)
  have hdiff : ρ0.matrix - ρ1.matrix =
      helstromDelta (1 / 2) (1 / 2) ρ0 ρ1 + helstromDelta (1 / 2) (1 / 2) ρ0 ρ1 := by
    ext i j
    simp only [helstromDelta, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hfun : (fun i => ((r i + r i : ℝ) : ℂ)) = fun i => (r i : ℂ) + (r i : ℂ) := by
    funext i
    rw [Complex.ofReal_add]
  have h2 : ρ0.matrix - ρ1.matrix = V * diagonal (fun i => ((r i + r i : ℝ) : ℂ)) * Vᴴ := by
    rw [hdiff, hspec, fvdg_conjDiag_add, hfun]
  have habs : ∀ i, |r i + r i| = 2 * |r i| := fun i => by
    rw [← two_mul, abs_mul, abs_two]
  show traceNorm (helstromDelta (1 / 2) (1 / 2) ρ0 ρ1) =
    (1 / 2 : ℝ) * traceNorm (ρ0.matrix - ρ1.matrix)
  rw [h2, hspec, helstrom_traceNorm_conjDiag V hV, helstrom_traceNorm_conjDiag V hV,
    Finset.sum_congr rfl (fun i _ => habs i), ← Finset.mul_sum]
  ring

/-- Equal priors: the optimal success probability is `½ (1 + D(ρ₀, ρ₁))`, with the QI-30 trace
distance `D(ρ₀, ρ₁) = ½ ‖ρ₀ − ρ₁‖₁`. -/
theorem helstrom_equal_priors (ρ0 ρ1 : State a) :
    IsGreatest {s : ℝ | ∃ M0 : CMatrix a, M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
        s = helstromScore (1 / 2) (1 / 2) ρ0 ρ1 M0}
      (1 / 2 * (1 + fvdgTraceDistance ρ0 ρ1)) := by
  rw [← helstrom_traceNorm_equal_priors]
  exact helstrom_max (1 / 2) (1 / 2) ρ0 ρ1 (by norm_num)

end

end Coelestis.QuantumInformation
