import Coelestis.SolidElectronic.WannierStripOverlap

/-!
# BS-10 · Uniform projector strip for a simple band of a finite Bloch matrix

The momentum is one-dimensional with period 2π and the orbital dimension
is arbitrary and finite. The Hamiltonian entries and selected eigenvalue
branch are entire and periodic. At each real momentum the Hamiltonian is
diagonalizable, and the selected eigenvalue is distinct from all other
diagonal entries. The real-axis diagonalizations need no regularity.
The adjugate of the shifted Hamiltonian is a nonzero scalar multiple
of the selected spectral projector there. Periodic compactness keeps its
trace nonzero in a strip, so division gives a holomorphic continuation.
Construction of the eigenvalue branch and the continuum Schrödinger
fiber problem are separate.

Catalogue parent BS-10. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.SolidElectronic

/-- Normalized adjugate at the supplied band energy. Its use as a projector
requires the trace to be nonzero. -/
noncomputable def wannierAdjugateProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (E : ℂ) : Matrix ι ι ℂ :=
  let A := (H - E • (1 : Matrix ι ι ℂ)).adjugate
  A.trace⁻¹ • A

private theorem adjugate_similar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V D : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    (U * D * V).adjugate = U * D.adjugate * V := by
  have hU := congrArg (fun A => V * A) (Matrix.mul_adjugate U)
  have hV := congrArg (fun A => U * A) (Matrix.mul_adjugate V)
  change V * (U * U.adjugate) = V * (U.det • (1 : Matrix ι ι ℂ)) at hU
  change U * (V * V.adjugate) = U * (V.det • (1 : Matrix ι ι ℂ)) at hV
  rw [← Matrix.mul_assoc, hVU, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hU
  rw [← Matrix.mul_assoc, hUV, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hV
  have hdet : V.det * U.det = 1 := by simpa only [det_mul, det_one] using congrArg det hVU
  rw [adjugate_mul_distrib, adjugate_mul_distrib, hU, hV, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hdet, one_smul, Matrix.mul_assoc]

private theorem differentiable_det_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) (hA : ∀ i j, Differentiable ℂ (fun z => A z i j)) :
    Differentiable ℂ (fun z => (A z).det) := by
  intro z
  simp_rw [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul
    (DifferentiableAt.fun_finsetProd fun i _ => hA (σ i) i z)

theorem wannier_simple_band_adjugate_strip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℂ → Matrix ι ι ℂ) (E : ℂ → ℂ) (k : ι)
    (hH : ∀ i j, Differentiable ℂ (fun z => H z i j)) (hE : Differentiable ℂ E)
    (hHp : Function.Periodic H (2 * Real.pi : ℂ))
    (hEp : Function.Periodic E (2 * Real.pi : ℂ))
    (hSimple : ∀ x : ℝ, ∃ (U V : Matrix ι ι ℂ) (ε : ι → ℂ),
      U * V = 1 ∧ V * U = 1 ∧ H x = U * diagonal ε * V ∧
      ε k = E x ∧ ∀ j ≠ k, ε j ≠ E x) :
    let P := fun z => wannierAdjugateProjector (H z) (E z)
    Function.Periodic P (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, P x * P x = P x ∧ (P x).trace = 1 ∧ H x * P x = E x • P x) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, |z.im| ≤ d →
        ∀ i j, DifferentiableAt ℂ (fun w => P w i j) z := by
  let B (z : ℂ) := H z - E z • (1 : Matrix ι ι ℂ)
  let A (z : ℂ) := (B z).adjugate
  let q (z : ℂ) := (A z).trace
  have hB (i j : ι) : Differentiable ℂ (fun z => B z i j) :=
    (hH i j).sub (hE.mul_const ((1 : Matrix ι ι ℂ) i j))
  have hA (i j : ι) : Differentiable ℂ (fun z => A z i j) := by
    simp only [A, adjugate_apply]
    apply differentiable_det_entries
    intro m n
    by_cases hm : m = j
    · subst m
      let row : ι → ℂ := Pi.single i 1
      simpa only [updateRow_self, row] using
        (differentiable_const (row n) : Differentiable ℂ (fun _ : ℂ => row n))
    · simpa only [updateRow_ne hm] using hB m n
  have hq : Differentiable ℂ q := by
    intro z
    exact DifferentiableAt.fun_sum fun i _ => hA i i z
  have hAp : Function.Periodic A (2 * Real.pi : ℂ) := fun z => by
    simp only [A, B, hHp z, hEp z]
  have hqp : Function.Periodic q (2 * Real.pi : ℂ) := fun z => congrArg trace (hAp z)
  have hReal (x : ℝ) : q x ≠ 0 ∧
      wannierAdjugateProjector (H x) (E x) * wannierAdjugateProjector (H x) (E x) =
        wannierAdjugateProjector (H x) (E x) ∧
      (wannierAdjugateProjector (H x) (E x)).trace = 1 ∧
      H x * wannierAdjugateProjector (H x) (E x) =
        E x • wannierAdjugateProjector (H x) (E x) := by
    obtain ⟨U,V,ε,hUV,hVU,hx,hk,hGap⟩ := hSimple x
    let D := diagonal (fun j => ε j - E x)
    let R := diagonal (Pi.single k (1 : ℂ))
    let c := ∏ j ∈ Finset.univ.erase k, (ε j - E x)
    have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hGap j (Finset.mem_erase.mp hj).1)
    have hD : B x = U * D * V := by
      have hDiag : diagonal (fun j => ε j - E x) =
          diagonal ε - E x • (1 : Matrix ι ι ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      unfold B D
      rw [hx, hDiag, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUV]
    have hAdj : D.adjugate = c • R := by
      unfold D R
      rw [adjugate_diagonal, ← diagonal_smul]
      congr 1
      funext j
      by_cases hj : j = k
      · subst j
        simp [c]
      · have hz : (∏ l ∈ Finset.univ.erase j, (ε l - E x)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩)
            (show ε k - E x = 0 from sub_eq_zero.mpr hk)
        simp [hz, Pi.single_eq_of_ne hj]
    have hAeq : A x = c • (U * R * V) := by
      unfold A
      rw [hD, adjugate_similar U V D hUV hVU, hAdj, Matrix.mul_smul, Matrix.smul_mul]
    have hTr : (U * R * V).trace = 1 := by
      rw [trace_mul_cycle, hVU, Matrix.one_mul, trace_diagonal]
      simp
    have hqeq : q x = c := by
      change (A x).trace = c
      rw [hAeq, trace_smul, hTr, smul_eq_mul, mul_one]
    have hP : wannierAdjugateProjector (H x) (E x) = U * R * V := by
      change (q x)⁻¹ • A x = _
      rw [hAeq, hqeq, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hR : R * R = R := by
      unfold R
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = k <;> simp [hi, Pi.single_eq_of_ne]
    have hε : diagonal ε * R = E x • R := by
      unfold R
      rw [diagonal_mul_diagonal, ← diagonal_smul]
      congr 1
      funext i
      by_cases hi : i = k <;> simp [hi, Pi.single_eq_of_ne, hk]
    refine ⟨hqeq.symm ▸ hc, ?_⟩
    rw [hP]
    refine ⟨?_, hTr, ?_⟩
    · calc
        (U * R * V) * (U * R * V) = U * (R * (V * U) * R) * V := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hVU, Matrix.mul_one, hR]
    · rw [hx]
      calc
        (U * diagonal ε * V) * (U * R * V) = U * (diagonal ε * (V * U) * R) * V := by
          simp [Matrix.mul_assoc]
        _ = _ := by rw [hVU, Matrix.mul_one, hε, Matrix.mul_smul, Matrix.smul_mul]
  let F (z : ℂ) : ℂ := (‖q z‖ : ℂ)
  have hFc : Continuous F := Complex.continuous_ofReal.comp hq.continuous.norm
  have hFp : Function.Periodic F ((2 * Real.pi : ℝ) : ℂ) := by
    intro z
    push_cast
    simp only [F, hqp z]
  have hPos (x : ℝ) : 0 < (F x).re := by
    simpa [F] using norm_pos_iff.mpr (hReal x).1
  obtain ⟨d,δ,hd,hδ,hbound⟩ :=
    wannier_overlap_uniform_strip F (2 * Real.pi) (by positivity) hFc hFp hPos
  refine ⟨?_, fun x => (hReal x).2, d, hd, fun z hz i j => ?_⟩
  · intro z
    simp only [wannierAdjugateProjector, hHp z, hEp z]
  · have hNZ : q z ≠ 0 := by
      have hNorm : δ ≤ ‖q z‖ := by simpa [F] using hbound z hz
      exact norm_pos_iff.mp (hδ.trans_le hNorm)
    change DifferentiableAt ℂ (fun w => (q w)⁻¹ * A w i j) z
    exact ((hq z).inv hNZ).mul (hA i j z)

end Coelestis.SolidElectronic
