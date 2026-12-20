import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# BS-10 · Local analytic continuation of a simple finite-matrix eigenvalue

At one complex momentum the matrix is diagonalizable and the selected
eigenvalue occurs once. The matrix entries are analytic at that momentum.
Factoring the characteristic determinant at the base point yields a
nonzero energy derivative. The complex implicit function theorem then
gives an analytic eigenvalue branch near the base momentum.

This is the local finite-fiber step. Global periodic gluing, a uniform
strip and a continuum Bloch operator require separate arguments.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Topology ContDiff Matrix

namespace Coelestis.SolidElectronic

theorem wannier_local_simple_band {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℂ → Matrix ι ι ℂ) (z₀ : ℂ) (E : ι → ℂ) (k : ι)
    (U V : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1)
    (hDiagonal : H z₀ = U * diagonal E * V)
    (hSimple : ∀ j ≠ k, E j ≠ E k)
    (hAnalytic : ∀ i j, ContDiffAt ℂ ω (fun z => H z i j) z₀) :
    ∃ e : ℂ → ℂ, e z₀ = E k ∧ ContDiffAt ℂ ω e z₀ ∧
      (∀ᶠ z in 𝓝 z₀, (H z - e z • (1 : Matrix ι ι ℂ)).det = 0) := by
  let F (p : ℂ × ℂ) := (H p.1 - p.2 • (1 : Matrix ι ι ℂ)).det
  let j (w : ℂ) := (z₀, w)
  let G (w : ℂ) := ∏ i ∈ Finset.univ.erase k, (E i - w)
  have hFact (w : ℂ) : F (j w) = (E k - w) * G w := by
    have hDiag : diagonal (fun i => E i - w) =
        diagonal E - w • (1 : Matrix ι ι ℂ) := by
      ext i l
      by_cases h : i = l
      · subst l
        simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have hShift : H z₀ - w • (1 : Matrix ι ι ℂ) =
        U * diagonal (fun i => E i - w) * V := by
      rw [hDiagonal, hDiag, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUV]
    change (H z₀ - w • (1 : Matrix ι ι ℂ)).det = _
    rw [hShift, Matrix.det_mul_comm (U * _) V, ← mul_assoc, hVU, one_mul,
      Matrix.det_diagonal]
    exact (Finset.mul_prod_erase _ (fun i => E i - w) (Finset.mem_univ k)).symm
  have hRoot : F (z₀, E k) = 0 := by
    change F (j (E k)) = 0
    rw [hFact, sub_self, zero_mul]
  have hG : DifferentiableAt ℂ G (E k) :=
    DifferentiableAt.fun_finsetProd fun i _ =>
      (differentiableAt_const _).sub differentiableAt_id
  have hDeriv : HasDerivAt (fun w => F (j w)) (-G (E k)) (E k) := by
    simp_rw [hFact]
    simpa using ((hasDerivAt_const (E k) (E k)).fun_sub (hasDerivAt_id (E k))).fun_mul
      hG.hasDerivAt
  have hNonzero : -G (E k) ≠ 0 := neg_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr
      (hSimple i (Finset.mem_erase.mp hi).1))
  have hSmooth : ContDiffAt ℂ ω F (z₀, E k) := by
    simp only [F, Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro i _
    have hEntry : ContDiffAt ℂ ω (fun p : ℂ × ℂ => H p.1 (σ i) i) (z₀, E k) :=
      (hAnalytic (σ i) i).comp (z₀, E k) contDiffAt_fst
    exact hEntry.sub (contDiffAt_snd.mul contDiffAt_const)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℂ ℂ ℂ) (E k) :=
    (hasFDerivAt_const z₀ (E k)).prodMk (hasFDerivAt_id (E k))
  have hd := (hSmooth.differentiableAt (by norm_num)).hasFDerivAt.comp (E k) hj
  have hPartial : fderiv ℂ F (z₀, E k) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ (-G (E k)) :=
    hd.fderiv.symm.trans hDeriv.hasFDerivAt.fderiv
  have hInvertible : (fderiv ℂ F (z₀, E k) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hPartial]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hNonzero), rfl⟩
  let e := hSmooth.implicitFunction (by norm_num) hInvertible
  refine ⟨e, hSmooth.implicitFunction_apply_self _ hInvertible,
    hSmooth.contDiffAt_implicitFunction _ hInvertible, ?_⟩
  change ∀ᶠ z in 𝓝 z₀, F (z, e z) = 0
  simpa only [e, hRoot] using hSmooth.eventually_apply_implicitFunction (by norm_num)
    hInvertible

end Coelestis.SolidElectronic
