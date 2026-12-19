import QICLean.Algebra.Unitary.MatrixGramUnitary
import Mathlib.Analysis.Matrix.Normed
import QIT.States.TraceNorm.Distance
import QIT.Core.Pure

/-!
# QI-30 · Fuchs–van de Graaf inequalities (proofs)

Finite-dimensional density matrices `ρ σ : QIT.State a` over a finite index type `a`.
The trace distance is `D(ρ, σ) = ½ ‖ρ − σ‖₁`, with Lean-QIT's trace norm
`‖M‖₁ = tr √(Mᴴ M)` (`QIT.traceNorm`, built on Mathlib's CFC square root). The root
(Uhlmann) fidelity is `F(ρ, σ) = Re tr √(√ρ σ √ρ)` with the same square root
(`QIT.psdSqrt`). The Fuchs–van de Graaf inequalities read
`1 − F(ρ, σ) ≤ D(ρ, σ) ≤ √(1 − F(ρ, σ)²)`.

Proved here:

* both bounds `1 − F ≤ D ≤ √(1 − F²)` for arbitrary finite-dimensional density matrices;
* pure states: `F = |⟨ψ|φ⟩|` and `D = √(1 − |⟨ψ|φ⟩|²)`, so both inequalities hold and the
  upper bound is an equality;
* commuting states in a common orthonormal eigenbasis: `F = Σ √(pᵢ qᵢ)`,
  `D = ½ Σ |pᵢ − qᵢ|`, and the upper bound `D ≤ √(1 − F²)`.

Proof sketch.

* *Trace inequality.* For any matrix `M`, `|tr M| ≤ tr √(M Mᴴ)`: diagonalise
  `R = √(M Mᴴ) = U Λ Uᴴ`; then `N = Uᴴ M U` has `N Nᴴ = Λ²`, so each diagonal entry obeys
  `|Nᵢᵢ|² ≤ Σⱼ |Nᵢⱼ|² = λᵢ²`, and `|tr M| = |tr N| ≤ Σ λᵢ = tr R`. Conjugating by a unitary
  `S` gives `Re tr(S M) ≤ ‖M‖₁` for Hermitian `M`.
* *Lower bound* (Powers–Størmer route). Put `A = √ρ`, `B = √σ`, `X = A − B = X₊ − X₋`
  (spectral positive and negative parts) and `S = sign(X)`, so `S X = X S = X₊ + X₋`.
  From `ρ − σ = ½((A−B)(A+B) + (A+B)(A−B))`,
  `‖ρ − σ‖₁ ≥ Re tr(S(ρ − σ)) = Re tr((X₊ + X₋)(A + B))
   = Re tr(X²) + 2 Re tr(X₊ B) + 2 Re tr(X₋ A) ≥ Re tr(X²) = 2 − 2 Re tr(AB)`,
  and `Re tr(AB) ≤ |tr(AB)| ≤ tr √(AB(AB)ᴴ) = tr √(√ρ σ √ρ) = F`.
* *Pure states.* `P = |ψ⟩⟨ψ|`, `Q = |φ⟩⟨φ|` are projections with `PQP = t P`, `QPQ = t Q`,
  `t = |⟨ψ|φ⟩|²`. Hence `√P = P`, `√(PQP) = √t P` and `F = √t`. For `A = P − Q`,
  `A³ = (1 − t) A`, so `√(A²) = A² / √(1 − t)` when `t < 1` and `A = 0` when `t = 1`;
  `tr A² = 2 − 2t` then gives `‖A‖₁ = 2√(1 − t)`.
* *Commuting states.* Square roots of `V diag(r) Vᴴ` are `V diag(√r) Vᴴ`, which reduces `F`
  and `D` to the classical expressions; the classical upper bound follows from
  `|pᵢ − qᵢ| = |√pᵢ − √qᵢ| (√pᵢ + √qᵢ)` and Cauchy–Schwarz,
  `(Σ|pᵢ − qᵢ|)² ≤ Σ(√pᵢ − √qᵢ)² · Σ(√pᵢ + √qᵢ)² = (2 − 2F)(2 + 2F)`.

The general upper bound uses unitary Gram alignment (QICLean) and Frobenius
Cauchy–Schwarz on the sum and difference of amplitudes. It needs no inverses.
Not covered: infinite-dimensional states and the
squared-fidelity convention.

Catalogue id: QI-30.
-/

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Root (Uhlmann) fidelity `F(ρ, σ) = Re tr √(√ρ σ √ρ)`. -/
def fvdgFidelity (ρ σ : State a) : ℝ :=
  (psdSqrt (psdSqrt ρ.matrix * σ.matrix * psdSqrt ρ.matrix)).trace.re

/-- Trace distance `D(ρ, σ) = ½ ‖ρ − σ‖₁`, with `‖M‖₁ = tr √(Mᴴ M)`. -/
def fvdgTraceDistance (ρ σ : State a) : ℝ :=
  (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix)

/-- The overlap `⟨ψ|φ⟩ = Σᵢ conj(ψᵢ) φᵢ` of two amplitude vectors. -/
def fvdgOverlap (ψ φ : PureVector a) : ℂ :=
  ∑ i, star (ψ.amp i) * φ.amp i

/-! ### Scalar helpers -/

theorem fvdg_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.mul_conj' z

theorem fvdg_re_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [fvdg_mul_star, Complex.ofReal_re]

theorem fvdg_max_sub (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (show -x ≤ 0 by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (show (0 : ℝ) ≤ -x by linarith)]
    ring

theorem fvdg_sign_mul (x : ℝ) :
    (if 0 ≤ x then (1 : ℝ) else -1) * x = max x 0 + max (-x) 0 := by
  split_ifs with h
  · rw [max_eq_left h, max_eq_right (show -x ≤ 0 by linarith)]
    ring
  · rw [max_eq_right (show x ≤ 0 by linarith), max_eq_left (show (0 : ℝ) ≤ -x by linarith)]
    ring

theorem fvdg_sign_sq (x : ℝ) :
    (if 0 ≤ x then (1 : ℝ) else -1) * (if 0 ≤ x then (1 : ℝ) else -1) = 1 := by
  split_ifs <;> norm_num

/-! ### Conjugated diagonal matrices -/

theorem fvdg_conjDiag_mul (V : CMatrix a) (hV : Vᴴ * V = 1) (d e : a → ℂ) :
    (V * diagonal d * Vᴴ) * (V * diagonal e * Vᴴ) = V * diagonal (fun i => d i * e i) * Vᴴ := by
  have hX : ∀ X : CMatrix a, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  calc (V * diagonal d * Vᴴ) * (V * diagonal e * Vᴴ) = V * (diagonal d * diagonal e) * Vᴴ := by
        simp only [Matrix.mul_assoc, hX]
    _ = V * diagonal (fun i => d i * e i) * Vᴴ := by rw [diagonal_mul_diagonal]

theorem fvdg_conjDiag_add (V : CMatrix a) (d e : a → ℂ) :
    V * diagonal d * Vᴴ + V * diagonal e * Vᴴ = V * diagonal (fun i => d i + e i) * Vᴴ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

theorem fvdg_conjDiag_sub (V : CMatrix a) (d e : a → ℂ) :
    V * diagonal d * Vᴴ - V * diagonal e * Vᴴ = V * diagonal (fun i => d i - e i) * Vᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

theorem fvdg_conjDiag_trace (V : CMatrix a) (hV : Vᴴ * V = 1) (d : a → ℂ) :
    (V * diagonal d * Vᴴ).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal]

theorem fvdg_conjDiag_conjTranspose (V : CMatrix a) (r : a → ℝ) :
    (V * diagonal (fun i => (r i : ℂ)) * Vᴴ)ᴴ = V * diagonal (fun i => (r i : ℂ)) * Vᴴ :=
  (Matrix.isHermitian_mul_mul_conjTranspose V
    (Matrix.isHermitian_diagonal_of_self_adjoint _
      (funext fun i => (Complex.im_eq_zero_iff_isSelfAdjoint _).mp (Complex.ofReal_im (r i))))).eq

/-- Square root of a unitarily conjugated positive semidefinite matrix. -/
theorem fvdg_psdSqrt_conj (S P : CMatrix a) (hS : Sᴴ * S = 1) (hP : P.PosSemidef) :
    psdSqrt (S * P * Sᴴ) = S * psdSqrt P * Sᴴ := by
  have hX : ∀ X : CMatrix a, Sᴴ * (S * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hS, Matrix.one_mul]
  have hsq : (S * psdSqrt P * Sᴴ) * (S * psdSqrt P * Sᴴ) = S * P * Sᴴ := by
    calc (S * psdSqrt P * Sᴴ) * (S * psdSqrt P * Sᴴ) = S * (psdSqrt P * psdSqrt P) * Sᴴ := by
          simp only [Matrix.mul_assoc, hX]
      _ = S * P * Sᴴ := by rw [psdSqrt_mul_self_of_posSemidef hP]
  have hpos : (S * psdSqrt P * Sᴴ).PosSemidef := (psdSqrt_pos P).mul_mul_conjTranspose_same S
  exact CFC.sqrt_unique hsq hpos.nonneg

/-- Square root of `V diag(r) Vᴴ` for nonnegative real `r`. -/
theorem fvdg_psdSqrt_conjDiag (V : CMatrix a) (hV : Vᴴ * V = 1) (r : a → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    psdSqrt (V * diagonal (fun i => (r i : ℂ)) * Vᴴ) =
      V * diagonal (fun i => ((√(r i) : ℝ) : ℂ)) * Vᴴ := by
  have hsq : (V * diagonal (fun i => ((√(r i) : ℝ) : ℂ)) * Vᴴ) *
      (V * diagonal (fun i => ((√(r i) : ℝ) : ℂ)) * Vᴴ) =
      V * diagonal (fun i => (r i : ℂ)) * Vᴴ := by
    rw [fvdg_conjDiag_mul V hV]
    have hfun : (fun i => ((√(r i) : ℝ) : ℂ) * ((√(r i) : ℝ) : ℂ)) = fun i => (r i : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr i)]
    rw [hfun]
  have hpos : (V * diagonal (fun i => ((√(r i) : ℝ) : ℂ)) * Vᴴ).PosSemidef :=
    (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _))).mul_mul_conjTranspose_same V
  exact CFC.sqrt_unique hsq hpos.nonneg

/-- A state written as `V diag(p) Vᴴ` has a probability vector of eigenvalues. -/
theorem fvdg_conjDiag_state {ρ : State a} {V : CMatrix a} (hV : Vᴴ * V = 1) {p : a → ℝ}
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ) :
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  have hX : ∀ X : CMatrix a, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  constructor
  · intro i
    have hD := ρ.pos.conjTranspose_mul_mul_same V
    rw [hρ] at hD
    have hDeq : Vᴴ * (V * diagonal (fun i => (p i : ℂ)) * Vᴴ) * V =
        diagonal (fun i => (p i : ℂ)) := by
      simp only [Matrix.mul_assoc, hX, hV, Matrix.mul_one]
    rw [hDeq] at hD
    have h := hD.diag_nonneg (i := i)
    rw [Matrix.diagonal_apply_eq] at h
    exact Complex.zero_le_real.mp h
  · have h := ρ.trace_eq_one
    rw [hρ, fvdg_conjDiag_trace V hV] at h
    have h' := congrArg Complex.re h
    rw [Complex.re_sum] at h'
    simpa using h'

/-! ### Trace inequalities -/

/-- `|tr M| ≤ tr √(M Mᴴ)`. -/
theorem fvdg_norm_trace_le (M : CMatrix a) :
    ‖M.trace‖ ≤ (psdSqrt (M * Mᴴ)).trace.re := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = psdSqrt (M * Mᴴ) := ⟨_, rfl⟩
  rw [← hRdef]
  have hRpos : R.PosSemidef := by
    rw [hRdef]
    exact psdSqrt_pos _
  have hRR : R * R = M * Mᴴ := by
    rw [hRdef]
    exact psdSqrt_mul_self_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose M)
  let U : CMatrix a := hRpos.isHermitian.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hRpos.isHermitian.eigenvalues i : ℂ))
  have hspec0 : R = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hRpos.isHermitian.spectral_theorem
  have hU0 : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hRpos.isHermitian.eigenvectorUnitary]
  have hU0' : U * star U = 1 := by
    simp [U, Unitary.coe_mul_star_self hRpos.isHermitian.eigenvectorUnitary]
  have hU1 : Uᴴ * U = 1 := hU0
  have hU2 : U * Uᴴ = 1 := hU0'
  let ev : a → ℝ := hRpos.isHermitian.eigenvalues
  have hspec : R = U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Uᴴ := hspec0
  have hUL : ∀ X : CMatrix a, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hUR : ∀ X : CMatrix a, U * (Uᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  obtain ⟨N, hNdef⟩ : ∃ N, N = Uᴴ * M * U := ⟨_, rfl⟩
  have hNN : N * Nᴴ =
      diagonal (fun i => ((ev i : ℝ) : ℂ)) * diagonal (fun i => ((ev i : ℝ) : ℂ)) := by
    rw [hNdef]
    calc Uᴴ * M * U * (Uᴴ * M * U)ᴴ = Uᴴ * (R * R) * U := by
          rw [hRR]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc, hUR]
      _ = _ := by
          rw [hspec]
          simp only [Matrix.mul_assoc, hUL, hU1, Matrix.mul_one]
  have hrow : ∀ i, ∑ j, ‖N i j‖ ^ 2 = ev i * ev i := by
    intro i
    have hL : ((N * Nᴴ) i i).re = ∑ j, ‖N i j‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.conjTranspose_apply, fvdg_re_mul_star]
    have hR : ((diagonal (fun i => ((ev i : ℝ) : ℂ)) *
        diagonal (fun i => ((ev i : ℝ) : ℂ))) i i).re = ev i * ev i := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [← hL, ← hR, hNN]
  have hdiag_le : ∀ i, ‖N i i‖ ≤ ev i := by
    intro i
    have hev : 0 ≤ ev i := hRpos.eigenvalues_nonneg i
    have hsingle : ‖N i i‖ ^ 2 ≤ ∑ j, ‖N i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖N i j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h2 : ‖N i i‖ ^ 2 ≤ ev i ^ 2 := by
      rw [sq (ev i), ← hrow i]
      exact hsingle
    have h3 := abs_le_of_sq_le_sq h2 hev
    rwa [abs_of_nonneg (norm_nonneg _)] at h3
  have htrN : M.trace = N.trace := by
    rw [hNdef, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  have hRtr : R.trace.re = ∑ i, ev i := by
    rw [hspec, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [htrN, hRtr]
  calc ‖N.trace‖ = ‖∑ i, N i i‖ := rfl
    _ ≤ ∑ i, ‖N i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ev i := Finset.sum_le_sum (fun i _ => hdiag_le i)

/-- For Hermitian `M` and unitary `S`, `Re tr(S M) ≤ ‖M‖₁`. -/
theorem fvdg_re_trace_mul_le_traceNorm (S M : CMatrix a) (hS : Sᴴ * S = 1) (hM : Mᴴ = M) :
    (S * M).trace.re ≤ traceNorm M := by
  have hL := fvdg_norm_trace_le (S * M)
  have hprod : S * M * (S * M)ᴴ = S * (Mᴴ * M) * Sᴴ := by
    rw [Matrix.conjTranspose_mul, hM]
    simp only [Matrix.mul_assoc]
  rw [hprod, fvdg_psdSqrt_conj S _ hS (Matrix.posSemidef_conjTranspose_mul_self M),
    Matrix.trace_mul_cycle, hS, Matrix.one_mul] at hL
  exact (Complex.re_le_norm _).trans hL

/-- `Re tr(P Q) ≥ 0` for positive semidefinite `P`, `Q`. -/
theorem fvdg_re_trace_mul_nonneg {P Q : CMatrix a} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have hR := psdSqrt_mul_self_of_posSemidef hP
  have hRh : (psdSqrt P)ᴴ = psdSqrt P := (psdSqrt_isHermitian P).eq
  have hpos := hQ.conjTranspose_mul_mul_same (psdSqrt P)
  rw [hRh] at hpos
  have htr : (P * Q).trace = (psdSqrt P * Q * psdSqrt P).trace := by
    calc (P * Q).trace = (psdSqrt P * psdSqrt P * Q).trace := by rw [hR]
      _ = (psdSqrt P * Q * psdSqrt P).trace := by
          rw [Matrix.trace_mul_cycle (psdSqrt P) Q (psdSqrt P)]
  rw [htr]
  exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1

/-! ### The lower bound for general mixed states -/

/-- QI-30.1. Fuchs–van de Graaf lower bound `1 − F(ρ, σ) ≤ D(ρ, σ)` for arbitrary
finite-dimensional density matrices. -/
theorem fvdg_lower (ρ σ : State a) : 1 - fvdgFidelity ρ σ ≤ fvdgTraceDistance ρ σ := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = psdSqrt ρ.matrix := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = psdSqrt σ.matrix := ⟨_, rfl⟩
  have hApos : A.PosSemidef := by
    rw [hAdef]
    exact psdSqrt_pos _
  have hBpos : B.PosSemidef := by
    rw [hBdef]
    exact psdSqrt_pos _
  have hAA : A * A = ρ.matrix := by
    rw [hAdef]
    exact psdSqrt_mul_self_of_posSemidef ρ.pos
  have hBB : B * B = σ.matrix := by
    rw [hBdef]
    exact psdSqrt_mul_self_of_posSemidef σ.pos
  have hAh : Aᴴ = A := hApos.isHermitian.eq
  have hBh : Bᴴ = B := hBpos.isHermitian.eq
  -- Step 1: `Re tr(√ρ √σ) ≤ F(ρ, σ)`.
  have hF : (A * B).trace.re ≤ fvdgFidelity ρ σ := by
    have hL := fvdg_norm_trace_le (A * B)
    have hprod : A * B * (A * B)ᴴ = A * σ.matrix * A := by
      rw [Matrix.conjTranspose_mul, hAh, hBh, ← hBB]
      simp only [Matrix.mul_assoc]
    rw [hprod] at hL
    have hFdef : fvdgFidelity ρ σ = (psdSqrt (A * σ.matrix * A)).trace.re := by
      subst hAdef
      rfl
    rw [hFdef]
    exact (Complex.re_le_norm _).trans hL
  -- Step 2: spectral decomposition of `X = √ρ − √σ`.
  obtain ⟨X, hXdef⟩ : ∃ X, X = A - B := ⟨_, rfl⟩
  have hXh : X.IsHermitian := by
    rw [hXdef]
    exact hApos.isHermitian.sub hBpos.isHermitian
  let V : CMatrix a := hXh.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hXh.eigenvalues i : ℂ))
  have hspec0 : X = V * Λ * star V := by
    simpa [V, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hXh.spectral_theorem
  have hV0 : star V * V = 1 := by
    simp [V, Unitary.coe_star_mul_self hXh.eigenvectorUnitary]
  have hV0' : V * star V = 1 := by
    simp [V, Unitary.coe_mul_star_self hXh.eigenvectorUnitary]
  have hV1 : Vᴴ * V = 1 := hV0
  have hV2 : V * Vᴴ = 1 := hV0'
  let ev : a → ℝ := hXh.eigenvalues
  have hspec : X = V * diagonal (fun i => ((ev i : ℝ) : ℂ)) * Vᴴ := hspec0
  obtain ⟨S, hSdef⟩ : ∃ S : CMatrix a,
      S = V * diagonal (fun i => ((if 0 ≤ ev i then (1 : ℝ) else -1 : ℝ) : ℂ)) * Vᴴ :=
    ⟨_, rfl⟩
  obtain ⟨Xp, hXpdef⟩ : ∃ Xp : CMatrix a,
      Xp = V * diagonal (fun i => ((max (ev i) 0 : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  obtain ⟨Xm, hXmdef⟩ : ∃ Xm : CMatrix a,
      Xm = V * diagonal (fun i => ((max (-ev i) 0 : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  have hXdec : X = Xp - Xm := by
    rw [hspec, hXpdef, hXmdef, fvdg_conjDiag_sub]
    have hfun : (fun i => ((ev i : ℝ) : ℂ)) =
        fun i => ((max (ev i) 0 : ℝ) : ℂ) - ((max (-ev i) 0 : ℝ) : ℂ) := by
      funext i
      rw [← Complex.ofReal_sub, fvdg_max_sub]
    rw [hfun]
  have hSX : S * X = Xp + Xm := by
    rw [hSdef, hspec, fvdg_conjDiag_mul V hV1, hXpdef, hXmdef, fvdg_conjDiag_add]
    have hfun : (fun i => ((if 0 ≤ ev i then (1 : ℝ) else -1 : ℝ) : ℂ) * ((ev i : ℝ) : ℂ)) =
        fun i => ((max (ev i) 0 : ℝ) : ℂ) + ((max (-ev i) 0 : ℝ) : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, fvdg_sign_mul]
    rw [hfun]
  have hXS : X * S = Xp + Xm := by
    rw [hSdef, hspec, fvdg_conjDiag_mul V hV1, hXpdef, hXmdef, fvdg_conjDiag_add]
    have hfun : (fun i => ((ev i : ℝ) : ℂ) * ((if 0 ≤ ev i then (1 : ℝ) else -1 : ℝ) : ℂ)) =
        fun i => ((max (ev i) 0 : ℝ) : ℂ) + ((max (-ev i) 0 : ℝ) : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, mul_comm, fvdg_sign_mul]
    rw [hfun]
  have hSh : Sᴴ = S := by
    rw [hSdef]
    exact fvdg_conjDiag_conjTranspose V _
  have hSS : Sᴴ * S = 1 := by
    rw [hSh, hSdef, fvdg_conjDiag_mul V hV1]
    have hfun : (fun i => ((if 0 ≤ ev i then (1 : ℝ) else -1 : ℝ) : ℂ) *
        ((if 0 ≤ ev i then (1 : ℝ) else -1 : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, fvdg_sign_sq, Complex.ofReal_one]
    rw [hfun, Matrix.diagonal_one, Matrix.mul_one, hV2]
  have hXp : Xp.PosSemidef := by
    rw [hXpdef]
    exact (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (le_max_right _ _))).mul_mul_conjTranspose_same V
  have hXm : Xm.PosSemidef := by
    rw [hXmdef]
    exact (Matrix.PosSemidef.diagonal (by
      intro i
      exact Complex.zero_le_real.mpr (le_max_right _ _))).mul_mul_conjTranspose_same V
  rw [hXdef] at hSX hXS hXdec
  -- Step 3: `Re tr(S(ρ − σ)) = Re tr((X₊ + X₋)(A + B))`.
  have hρσ : ρ.matrix - σ.matrix = A * A - B * B := by rw [hAA, hBB]
  have hkey : (A - B) * (A + B) + (A + B) * (A - B) = (A * A - B * B) + (A * A - B * B) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hT2 : (S * (ρ.matrix - σ.matrix)).trace + (S * (ρ.matrix - σ.matrix)).trace =
      ((Xp + Xm) * (A + B)).trace + ((Xp + Xm) * (A + B)).trace := by
    calc (S * (ρ.matrix - σ.matrix)).trace + (S * (ρ.matrix - σ.matrix)).trace
        = (S * ((A - B) * (A + B)) + S * ((A + B) * (A - B))).trace := by
          rw [← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add, hkey, hρσ]
      _ = (S * (A - B) * (A + B)).trace + (S * (A + B) * (A - B)).trace := by
          rw [Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((Xp + Xm) * (A + B)).trace + ((Xp + Xm) * (A + B)).trace := by
          rw [hSX, Matrix.trace_mul_cycle S (A + B) (A - B), hXS]
  have hT : (S * (ρ.matrix - σ.matrix)).trace = ((Xp + Xm) * (A + B)).trace := by
    linear_combination hT2 / 2
  -- Step 4: `Re tr((X₊ + X₋)(A + B)) ≥ Re tr((A − B)²) = 2 − 2 Re tr(AB)`.
  have hKY : (Xp + Xm) * (A + B) =
      (A - B) * (A - B) + (Xp * B + Xp * B) + (Xm * A + Xm * A) := by
    calc (Xp + Xm) * (A + B) = (Xp - Xm) * (A - B) + (Xp * B + Xp * B) + (Xm * A + Xm * A) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
          abel
      _ = (A - B) * (A - B) + (Xp * B + Xp * B) + (Xm * A + Xm * A) := by rw [← hXdec]
  have hpos1 : 0 ≤ (Xp * B).trace.re := fvdg_re_trace_mul_nonneg hXp hBpos
  have hpos2 : 0 ≤ (Xm * A).trace.re := fvdg_re_trace_mul_nonneg hXm hApos
  have hKYre : ((Xp + Xm) * (A + B)).trace.re =
      ((A - B) * (A - B)).trace.re + 2 * (Xp * B).trace.re + 2 * (Xm * A).trace.re := by
    rw [hKY]
    simp only [Matrix.trace_add, Complex.add_re]
    ring
  have hXX : ((A - B) * (A - B)).trace.re = 2 - 2 * (A * B).trace.re := by
    have hexp : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hAA, hBB, ρ.trace_eq_one,
      σ.trace_eq_one, Matrix.trace_mul_comm B A]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    ring
  -- Step 5: `‖ρ − σ‖₁ ≥ Re tr(S(ρ − σ))`.
  have hL' : (S * (ρ.matrix - σ.matrix)).trace.re ≤ traceNorm (ρ.matrix - σ.matrix) :=
    fvdg_re_trace_mul_le_traceNorm S _ hSS (ρ.pos.isHermitian.sub σ.pos.isHermitian).eq
  have hTre : (S * (ρ.matrix - σ.matrix)).trace.re = ((Xp + Xm) * (A + B)).trace.re := by
    rw [hT]
  have hD : fvdgTraceDistance ρ σ = 1 / 2 * traceNorm (ρ.matrix - σ.matrix) := rfl
  rw [hD]
  linarith

/-! ### Pure states -/

theorem fvdg_amp_normalized (ψ : PureVector a) :
    (fun i => star (ψ.amp i)) ⬝ᵥ ψ.amp = 1 := by
  have h := ψ.trace_rankOne_eq_one
  rw [rankOneMatrix_trace, dotProduct_comm] at h
  exact h

theorem fvdg_dot_star_swap (ψ φ : a → ℂ) :
    (fun i => star (φ i)) ⬝ᵥ ψ = star ((fun i => star (ψ i)) ⬝ᵥ φ) := by
  simp only [dotProduct, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem fvdg_rankOne_mul_self (ψ : a → ℂ) (hψ : (fun i => star (ψ i)) ⬝ᵥ ψ = 1) :
    rankOneMatrix ψ * rankOneMatrix ψ = rankOneMatrix ψ := by
  unfold rankOneMatrix
  rw [vecMulVec_mul_vecMulVec, hψ, one_smul]

theorem fvdg_rankOne_sandwich (ψ φ : a → ℂ) :
    rankOneMatrix ψ * rankOneMatrix φ * rankOneMatrix ψ =
      (((fun i => star (ψ i)) ⬝ᵥ φ) * ((fun i => star (φ i)) ⬝ᵥ ψ)) • rankOneMatrix ψ := by
  unfold rankOneMatrix
  rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, smul_dotProduct, vecMulVec_smul]
  try rfl

theorem fvdg_rankOne_sandwich_norm (ψ φ : a → ℂ) :
    rankOneMatrix ψ * rankOneMatrix φ * rankOneMatrix ψ =
      ((‖(fun i => star (ψ i)) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) • rankOneMatrix ψ := by
  rw [fvdg_rankOne_sandwich, fvdg_dot_star_swap ψ φ, fvdg_mul_star]

/-- Root fidelity against a rank-one projection `P` with `P Q P = t P`. -/
theorem fvdg_fidelity_of_projection {P Q : CMatrix a} (hPpos : P.PosSemidef) (hPP : P * P = P)
    (t : ℝ) (ht : 0 ≤ t) (hPQP : P * Q * P = (t : ℂ) • P) (hP1 : P.trace = 1) :
    (psdSqrt (psdSqrt P * Q * psdSqrt P)).trace.re = √t := by
  have hsP : psdSqrt P = P := CFC.sqrt_unique hPP hPpos.nonneg
  rw [hsP, hPQP, psdSqrt_real_smul ht hPpos, hsP, Matrix.trace_smul, hP1, smul_eq_mul, mul_one,
    Complex.ofReal_re]

/-- Trace norm of the difference of two projections with `PQP = tP`, `QPQ = tQ`. -/
theorem fvdg_traceNorm_sub_of_projections {P Q : CMatrix a} (hPh : Pᴴ = P) (hQh : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (t : ℝ)
    (hPQP : P * Q * P = (t : ℂ) • P) (hQPQ : Q * P * Q = (t : ℂ) • Q)
    (hP1 : P.trace = 1) (hQ1 : Q.trace = 1) :
    t ≤ 1 ∧ traceNorm (P - Q) = 2 * √(1 - t) := by
  have hAh : (P - Q)ᴴ = P - Q := by rw [Matrix.conjTranspose_sub, hPh, hQh]
  have hA2 : (P - Q) * (P - Q) = P - P * Q - Q * P + Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hQQ]
    abel
  have hPQQ : P * Q * Q = P * Q := by rw [Matrix.mul_assoc, hQQ]
  have hQPP : Q * P * P = Q * P := by rw [Matrix.mul_assoc, hPP]
  have hA3 : (P - Q) * (P - Q) * (P - Q) = ((1 : ℂ) - t) • (P - Q) := by
    rw [hA2]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub]
    rw [hPQQ, hQPP, hPQP, hQPQ, hPP, hQQ]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hA4 : (P - Q) * (P - Q) * ((P - Q) * (P - Q)) =
      ((1 : ℂ) - t) • ((P - Q) * (P - Q)) := by
    rw [← Matrix.mul_assoc, hA3, Matrix.smul_mul]
  have htrPQ : (P * Q).trace = (t : ℂ) := by
    calc (P * Q).trace = (P * P * Q).trace := by rw [hPP]
      _ = (P * Q * P).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (t : ℂ) := by rw [hPQP, Matrix.trace_smul, hP1, smul_eq_mul, mul_one]
  have htrQP : (Q * P).trace = (t : ℂ) := by rw [Matrix.trace_mul_comm, htrPQ]
  have htrA2 : ((P - Q) * (P - Q)).trace = ((2 - 2 * t : ℝ) : ℂ) := by
    rw [hA2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hP1, hQ1, htrPQ, htrQP]
    push_cast
    ring
  have hnn : (0 : ℂ) ≤ ((2 - 2 * t : ℝ) : ℂ) := by
    rw [← htrA2]
    have h := (Matrix.posSemidef_conjTranspose_mul_self (P - Q)).trace_nonneg
    rwa [hAh] at h
  have ht1 : t ≤ 1 := by
    have h := Complex.zero_le_real.mp hnn
    linarith
  refine ⟨ht1, ?_⟩
  show (psdSqrt ((P - Q)ᴴ * (P - Q))).trace.re = 2 * √(1 - t)
  rw [hAh]
  rcases ht1.lt_or_eq with hlt | heq
  · obtain ⟨s, hs⟩ : ∃ s, s = √(1 - t) := ⟨_, rfl⟩
    rw [← hs]
    have hpos : 0 < 1 - t := by linarith
    have hs_pos : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = 1 - t := by
      rw [hs]
      exact Real.sq_sqrt hpos.le
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hsC2 : (s : ℂ) ^ 2 = 1 - (t : ℂ) := by
      rw [← Complex.ofReal_pow, hs_sq, Complex.ofReal_sub, Complex.ofReal_one]
    have hscal : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (1 - (t : ℂ)) = 1 := by
      rw [← hsC2]
      calc (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (s : ℂ) ^ 2 =
          ((s : ℂ)⁻¹ * (s : ℂ)) * ((s : ℂ)⁻¹ * (s : ℂ)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hsC, one_mul]
    have hk : (0 : ℂ) ≤ (s : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hs_pos.le)
    have hAApos : ((P - Q) * (P - Q)).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self (P - Q)
      rwa [hAh] at h
    have hsq : ((s : ℂ)⁻¹ • ((P - Q) * (P - Q))) * ((s : ℂ)⁻¹ • ((P - Q) * (P - Q))) =
        (P - Q) * (P - Q) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA4, smul_smul, hscal, one_smul]
    have hsqrt : psdSqrt ((P - Q) * (P - Q)) = (s : ℂ)⁻¹ • ((P - Q) * (P - Q)) :=
      CFC.sqrt_unique hsq (hAApos.smul hk).nonneg
    rw [hsqrt, Matrix.trace_smul, htrA2, smul_eq_mul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    calc s⁻¹ * (2 - 2 * t) = s⁻¹ * (2 * s ^ 2) := by
          rw [hs_sq]
          ring
      _ = 2 * s * (s⁻¹ * s) := by ring
      _ = 2 * s := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
  · have h0 : ((P - Q)ᴴ * (P - Q)).trace = 0 := by
      rw [hAh, htrA2, heq]
      norm_num
    have hzero : P - Q = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
    rw [hzero, heq]
    simp

/-- QI-30.2. For pure states the root fidelity is the modulus of the overlap. -/
theorem fvdg_pure_fidelity (ψ φ : PureVector a) :
    fvdgFidelity ψ.state φ.state = ‖fvdgOverlap ψ φ‖ := by
  have hψ := fvdg_amp_normalized ψ
  have hF := fvdg_fidelity_of_projection (rankOneMatrix_pos ψ.amp)
    (fvdg_rankOne_mul_self ψ.amp hψ) _ (sq_nonneg _)
    (fvdg_rankOne_sandwich_norm ψ.amp φ.amp) ψ.trace_rankOne_eq_one
  rw [Real.sqrt_sq (norm_nonneg _)] at hF
  exact hF

/-- QI-30.3. For pure states the trace distance is `√(1 − |⟨ψ|φ⟩|²)`. -/
theorem fvdg_pure_traceDistance (ψ φ : PureVector a) :
    fvdgTraceDistance ψ.state φ.state = √(1 - ‖fvdgOverlap ψ φ‖ ^ 2) := by
  have hψ := fvdg_amp_normalized ψ
  have hφ := fvdg_amp_normalized φ
  have hnorm : ‖(fun i => star (φ.amp i)) ⬝ᵥ ψ.amp‖ =
      ‖(fun i => star (ψ.amp i)) ⬝ᵥ φ.amp‖ := by
    rw [fvdg_dot_star_swap, norm_star]
  have hPQP := fvdg_rankOne_sandwich_norm ψ.amp φ.amp
  have hQPQ := fvdg_rankOne_sandwich_norm φ.amp ψ.amp
  rw [hnorm] at hQPQ
  have h := fvdg_traceNorm_sub_of_projections (rankOneMatrix_conjTranspose ψ.amp)
    (rankOneMatrix_conjTranspose φ.amp) (fvdg_rankOne_mul_self ψ.amp hψ)
    (fvdg_rankOne_mul_self φ.amp hφ) _ hPQP hQPQ ψ.trace_rankOne_eq_one
    φ.trace_rankOne_eq_one
  show (1 / 2 : ℝ) * traceNorm (rankOneMatrix ψ.amp - rankOneMatrix φ.amp) =
    √(1 - ‖(fun i => star (ψ.amp i)) ⬝ᵥ φ.amp‖ ^ 2)
  rw [h.2]
  ring

/-- QI-30.4. Fuchs–van de Graaf for pure states: the lower bound holds and the upper bound
is an equality. -/
theorem fvdg_pure (ψ φ : PureVector a) :
    1 - fvdgFidelity ψ.state φ.state ≤ fvdgTraceDistance ψ.state φ.state ∧
      fvdgTraceDistance ψ.state φ.state = √(1 - fvdgFidelity ψ.state φ.state ^ 2) :=
  ⟨fvdg_lower _ _, by rw [fvdg_pure_traceDistance, fvdg_pure_fidelity]⟩

/-! ### Commuting states -/

/-- Classical Fuchs–van de Graaf upper bound for probability vectors. -/
theorem fvdg_classical_upper (p q : a → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    1 / 2 * ∑ i, |p i - q i| ≤ √(1 - (∑ i, √(p i * q i)) ^ 2) := by
  have hmul : ∀ i, √(p i * q i) = √(p i) * √(q i) := fun i => Real.sqrt_mul (hp i) (q i)
  have hdiff : ∀ i, |p i - q i| = |√(p i) - √(q i)| * (√(p i) + √(q i)) := by
    intro i
    have h1 := Real.mul_self_sqrt (hp i)
    have h2 := Real.mul_self_sqrt (hq i)
    have hfac : p i - q i = (√(p i) - √(q i)) * (√(p i) + √(q i)) := by
      linear_combination h2 - h1
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsub : ∑ i, |√(p i) - √(q i)| ^ 2 = 2 - 2 * ∑ i, √(p i * q i) := by
    have hterm : ∀ i, |√(p i) - √(q i)| ^ 2 = p i + q i - 2 * √(p i * q i) := by
      intro i
      have h1 := Real.mul_self_sqrt (hp i)
      have h2 := Real.mul_self_sqrt (hq i)
      rw [sq_abs, hmul i]
      linear_combination h1 + h2
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
    ring
  have hadd : ∑ i, (√(p i) + √(q i)) ^ 2 = 2 + 2 * ∑ i, √(p i * q i) := by
    have hterm : ∀ i, (√(p i) + √(q i)) ^ 2 = p i + q i + 2 * √(p i * q i) := by
      intro i
      have h1 := Real.mul_self_sqrt (hp i)
      have h2 := Real.mul_self_sqrt (hq i)
      rw [hmul i]
      linear_combination h1 + h2
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
    ring
  have hCS : (∑ i, |√(p i) - √(q i)| * (√(p i) + √(q i))) ^ 2 ≤
      (∑ i, |√(p i) - √(q i)| ^ 2) * ∑ i, (√(p i) + √(q i)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hsub, hadd, ← Finset.sum_congr rfl (fun i _ => hdiff i)] at hCS
  have hT : 0 ≤ ∑ i, |p i - q i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hD2 : (1 / 2 * ∑ i, |p i - q i|) ^ 2 ≤ 1 - (∑ i, √(p i * q i)) ^ 2 := by
    nlinarith [hCS]
  calc 1 / 2 * ∑ i, |p i - q i| = √((1 / 2 * ∑ i, |p i - q i|) ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm
    _ ≤ √(1 - (∑ i, √(p i * q i)) ^ 2) := Real.sqrt_le_sqrt hD2

/-- QI-30.5. For commuting states, written in a common orthonormal eigenbasis, the root
fidelity is the classical Bhattacharyya coefficient `Σ √(pᵢ qᵢ)`. -/
theorem fvdg_commuting_fidelity (ρ σ : State a) (V : CMatrix a) (hV : Vᴴ * V = 1)
    (p q : a → ℝ)
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ)
    (hσ : σ.matrix = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) :
    fvdgFidelity ρ σ = ∑ i, √(p i * q i) := by
  have hp := (fvdg_conjDiag_state hV hρ).1
  have hq := (fvdg_conjDiag_state hV hσ).1
  show (psdSqrt (psdSqrt ρ.matrix * σ.matrix * psdSqrt ρ.matrix)).trace.re = _
  rw [hρ, hσ, fvdg_psdSqrt_conjDiag V hV p hp, fvdg_conjDiag_mul V hV, fvdg_conjDiag_mul V hV]
  have hfun : (fun i => ((√(p i) : ℝ) : ℂ) * (q i : ℂ) * ((√(p i) : ℝ) : ℂ)) =
      fun i => ((p i * q i : ℝ) : ℂ) := by
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc √(p i) * q i * √(p i) = (√(p i) * √(p i)) * q i := by ring
      _ = p i * q i := by rw [Real.mul_self_sqrt (hp i)]
  rw [hfun, fvdg_psdSqrt_conjDiag V hV _ (fun i => mul_nonneg (hp i) (hq i)),
    fvdg_conjDiag_trace V hV, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- QI-30.6. For commuting states the trace distance is the total-variation distance
`½ Σ |pᵢ − qᵢ|` of the eigenvalue distributions. -/
theorem fvdg_commuting_traceDistance (ρ σ : State a) (V : CMatrix a) (hV : Vᴴ * V = 1)
    (p q : a → ℝ)
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ)
    (hσ : σ.matrix = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) :
    fvdgTraceDistance ρ σ = 1 / 2 * ∑ i, |p i - q i| := by
  have hdiff : ρ.matrix - σ.matrix = V * diagonal (fun i => ((p i - q i : ℝ) : ℂ)) * Vᴴ := by
    rw [hρ, hσ, fvdg_conjDiag_sub]
    have hfun : (fun i => (p i : ℂ) - (q i : ℂ)) = fun i => ((p i - q i : ℝ) : ℂ) := by
      funext i
      rw [Complex.ofReal_sub]
    rw [hfun]
  have hh : (V * diagonal (fun i => ((p i - q i : ℝ) : ℂ)) * Vᴴ)ᴴ =
      V * diagonal (fun i => ((p i - q i : ℝ) : ℂ)) * Vᴴ :=
    fvdg_conjDiag_conjTranspose V _
  show 1 / 2 * (psdSqrt ((ρ.matrix - σ.matrix)ᴴ * (ρ.matrix - σ.matrix))).trace.re = _
  rw [hdiff, hh, fvdg_conjDiag_mul V hV]
  have hfun2 : (fun i => ((p i - q i : ℝ) : ℂ) * ((p i - q i : ℝ) : ℂ)) =
      fun i => (((p i - q i) * (p i - q i) : ℝ) : ℂ) := by
    funext i
    rw [Complex.ofReal_mul]
  rw [hfun2, fvdg_psdSqrt_conjDiag V hV _ (fun i => mul_self_nonneg (p i - q i)),
    fvdg_conjDiag_trace V hV, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.sqrt_mul_self_eq_abs]

/-- QI-30.7. Fuchs–van de Graaf upper bound `D ≤ √(1 − F²)` for commuting states. -/
theorem fvdg_commuting_upper (ρ σ : State a) (V : CMatrix a) (hV : Vᴴ * V = 1)
    (p q : a → ℝ)
    (hρ : ρ.matrix = V * diagonal (fun i => (p i : ℂ)) * Vᴴ)
    (hσ : σ.matrix = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) :
    fvdgTraceDistance ρ σ ≤ √(1 - fvdgFidelity ρ σ ^ 2) := by
  obtain ⟨hp, hp1⟩ := fvdg_conjDiag_state hV hρ
  obtain ⟨hq, hq1⟩ := fvdg_conjDiag_state hV hσ
  rw [fvdg_commuting_traceDistance ρ σ V hV p q hρ hσ,
    fvdg_commuting_fidelity ρ σ V hV p q hρ hσ]
  exact fvdg_classical_upper p q hp hq hp1 hq1

open scoped Matrix.Norms.Frobenius

private theorem gram_align (M : CMatrix a) :
    ∃ U : CMatrix a, Uᴴ * U = 1 ∧ psdSqrt (Mᴴ * M) = U * M := by
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    (psdSqrt (Mᴴ * M)) M (by
      rw [(psdSqrt_isHermitian _).eq, psdSqrt_mul_self_of_posSemidef
        (Matrix.posSemidef_conjTranspose_mul_self M)])
  exact ⟨U, U.property.1, hU⟩

private theorem frob_sq (A : CMatrix a) : ‖A‖ ^ 2 = (A * Aᴴ).trace.re := by
  rw [← Matrix.frobenius_norm_sq_eq_trace]
  change _ = ((‖A‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem fvdg_factor_bound (A B : CMatrix a) :
    traceNorm (A * Aᴴ - B * Bᴴ) ≤ ‖A - B‖ * ‖A + B‖ := by
  obtain ⟨S, hS, he⟩ := gram_align (A * Aᴴ - B * Bᴴ)
  have hbound (X Y : CMatrix a) : (S * X * Yᴴ).trace.re ≤ ‖X‖ * ‖Y‖ := by
    have hnorm : ‖S * X‖ = ‖X‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [frob_sq, frob_sq, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
        ← Matrix.mul_assoc Sᴴ S, hS, Matrix.one_mul]
    have h := Matrix.norm_trace_mul_le_frobenius_norm (S * X) Yᴴ
    rw [hnorm, Matrix.frobenius_norm_conjTranspose] at h
    exact (Complex.re_le_norm _).trans h
  have hid : S * (A - B) * (A + B)ᴴ + S * (A + B) * (A - B)ᴴ =
      S * (A * Aᴴ - B * Bᴴ) + S * (A * Aᴴ - B * Bᴴ) := by
    rw [conjTranspose_add, conjTranspose_sub]
    noncomm_ring
  have heq := congrArg (fun M : CMatrix a => M.trace.re) hid
  simp only [trace_add, Complex.add_re] at heq
  unfold traceNorm
  rw [he]
  nlinarith [hbound (A-B) (A+B), hbound (A+B) (A-B)]

/-- QI-30.8. The upper bound for arbitrary finite-dimensional states, including singular
noncommuting mixtures. -/
theorem fvdg_upper (ρ σ : State a) :
    fvdgTraceDistance ρ σ ≤ √(1 - fvdgFidelity ρ σ ^ 2) := by
  let A := psdSqrt ρ.matrix
  let C := psdSqrt σ.matrix
  have ha : Aᴴ = A := (psdSqrt_isHermitian _).eq
  have hc : Cᴴ = C := (psdSqrt_isHermitian _).eq
  have haa : A * Aᴴ = ρ.matrix := by rw [ha]; exact psdSqrt_mul_self_of_posSemidef ρ.pos
  have hcc : C * C = σ.matrix := psdSqrt_mul_self_of_posSemidef σ.pos
  obtain ⟨U, hu, he⟩ := gram_align (C * A)
  let B := C * Uᴴ
  have hbb : B * Bᴴ = σ.matrix := by
    unfold B
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hc, ← Matrix.mul_assoc,
      Matrix.mul_assoc C, hu, Matrix.mul_one, hcc]
  have hf : (Bᴴ * A).trace.re = fvdgFidelity ρ σ := by
    rw [conjTranspose_mul, hc, ha, ← Matrix.mul_assoc, Matrix.mul_assoc A C,
      hcc] at he
    unfold B
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hc, Matrix.mul_assoc, ← he]
    rfl
  have hab : (A * Bᴴ).trace.re = fvdgFidelity ρ σ := by rw [trace_mul_comm, hf]
  have hba : (B * Aᴴ).trace.re = fvdgFidelity ρ σ := by
    rw [← hab, ← show (A * Bᴴ)ᴴ = B * Aᴴ by simp, trace_conjTranspose]
    rfl
  have hminus : ‖A - B‖ ^ 2 = 2 - 2 * fvdgFidelity ρ σ := by
    rw [frob_sq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, haa, hbb]
    simp only [trace_sub, Complex.sub_re, hab, hba, ρ.trace_eq_one, σ.trace_eq_one, Complex.one_re]
    ring
  have hplus : ‖A + B‖ ^ 2 = 2 + 2 * fvdgFidelity ρ σ := by
    rw [frob_sq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, haa, hbb]
    simp only [trace_add, Complex.add_re, hab, hba, ρ.trace_eq_one, σ.trace_eq_one, Complex.one_re]
    ring
  have h := fvdg_factor_bound A B
  rw [haa, hbb] at h
  unfold fvdgTraceDistance
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)) ?_
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, mul_pow, hminus, hplus]
  exact le_of_eq (by ring)

end

end Coelestis.QuantumInformation
