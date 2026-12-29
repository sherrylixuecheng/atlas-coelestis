import Coelestis.Response.ClosedShellTDHFDrivenProjectorFlow
import Coelestis.Response.ClosedShellTDHFWorkBalance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Trace

/-!
# RS-09 · Sharp rank-weighted work bound for driven closed-shell TDHF

In a fixed finite orthonormal basis with fixed real symmetric ERIs,
take a continuously differentiable Hermitian one-body Hamiltonian.
The actual all-time nonlinear TDHF solution through an initial
Hermitian projector has positive density and constant rank. On an
ordered time interval, the absolute electronic energy change is
bounded by twice this rank times the integral of the Euclidean
operator norm of the one-body derivative.

The proof compresses the two scalar matrix-order bounds for the
driving derivative by the evolving projector and takes traces. The
initial rank is identified with the conserved projector trace.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Coelestis.MeanField
open scoped Matrix MatrixOrder ComplexOrder

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private theorem projector_trace_rank {n : Type*} [Fintype n]
    (P : Matrix n n ℂ) (hP : P * P = P) : P.trace = (P.rank : ℂ) := by
  have hLin : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hP]
  have hProj := (LinearMap.isProj_range_iff_isIdempotentElem P.mulVecLin).mpr hLin
  rw [← Matrix.trace_mulVecLin_eq, LinearMap.IsProj.trace hProj, Matrix.finrank_range_mulVecLin]

private theorem projector_trace_pair_nonneg {n : Type*} [Fintype n]
    (P X : Matrix n n ℂ) (hHerm : P.IsHermitian) (hIdem : P * P = P)
    (hX : X.PosSemidef) : 0 ≤ (trace (X * P)).re := by
  have hComp := Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same P).trace_nonneg
  have hTrace : trace (P * X * Pᴴ) = trace (X * P) := by
    rw [hHerm.eq, trace_mul_cycle, hIdem, trace_mul_comm]
  rw [hTrace] at hComp
  exact hComp.1

open scoped Matrix.Norms.L2Operator in
private theorem projector_trace_pair_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℂ) (hA : A.IsHermitian) (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    |(trace (A * P)).re| ≤ ‖A‖ * (P.rank : ℝ) := by
  have hU : ((‖A‖ : ℝ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
    have hu := Matrix.le_iff.mp (hA.isSelfAdjoint.le_algebraMap_norm_self A)
    rwa [Algebra.algebraMap_eq_smul_one] at hu
  have hL : (A - (-‖A‖ : ℝ) • (1 : Matrix n n ℂ)).PosSemidef := by
    have hl := Matrix.le_iff.mp (hA.isSelfAdjoint.neg_algebraMap_norm_le_self A)
    rwa [Algebra.algebraMap_eq_smul_one, ← neg_smul] at hl
  have hUpper := projector_trace_pair_nonneg P _ hHerm hIdem hU
  have hLower := projector_trace_pair_nonneg P _ hHerm hIdem hL
  simp only [Matrix.sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, projector_trace_rank P hIdem, Complex.natCast_re] at hUpper hLower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.L2Operator in
private theorem continuous_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun A : Matrix n n ℂ => @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm A) :=
  continuous_norm

open scoped Matrix.Norms.Operator in
/-- Along the unique actual driven projector trajectory, the energy
variation is bounded by the integrated operator norm of the drive rate
times the closed-shell electron count. -/
theorem closedShellTDHF_driven_work_bound
    (h dh : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hDrive : ∀ t, HasDerivAt h (dh t) t) (hRate : Continuous dh)
    (hHermitian : ∀ t, (h t).IsHermitian) (hERI : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        (D t).PosSemidef ∧ D t * D t = D t ∧ (D t).rank = D₀.rank) ∧
      (∀ s t : ℝ, s ≤ t →
        |closedShellEnergy (h t) (fun p q r l => (g p q r l : ℂ)) (D t) -
          closedShellEnergy (h s) (fun p q r l => (g p q r l : ℂ)) (D s)| ≤
          2 * (D₀.rank : ℝ) * (∫ u in s..t,
            @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (dh u))) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField (h t) g (D' t)) t) → D' = D) := by
  have hContinuous : Continuous h :=
    continuous_iff_continuousAt.mpr fun t => (hDrive t).continuousAt
  obtain ⟨D, hStart, hFlow, hUnique⟩ :=
    closedShellTDHF_driven_projector_flow h g D₀ hContinuous hHermitian hERI hHerm hIdem
  have hRankTrace (t : ℝ) : ((D t).rank : ℂ) = (D₀.rank : ℂ) := by
    rw [← projector_trace_rank (D t) (hFlow t).2.2.1,
      ← projector_trace_rank D₀ hIdem, (hFlow t).2.2.2.1]
  have hRank (t : ℝ) : (D t).rank = D₀.rank := Nat.cast_injective (hRankTrace t)
  have hRateHerm (t : ℝ) : (dh t).IsHermitian := by
    let A : Matrix (o ⊕ v) (o ⊕ v) ℂ →L[ℝ] Matrix (o ⊕ v) (o ⊕ v) ℂ :=
      LinearMap.toContinuousLinearMap
        (conjTransposeLinearEquiv (o ⊕ v) (o ⊕ v) ℝ ℂ).toLinearMap
    have hAdj := A.hasFDerivAt.comp_hasDerivAt t (hDrive t)
    change HasDerivAt (fun u => (h u)ᴴ) (dh t)ᴴ t at hAdj
    have hEq : (fun u => (h u)ᴴ) = h := funext fun u => (hHermitian u).eq
    rw [hEq] at hAdj
    exact hAdj.unique (hDrive t)
  refine ⟨D, hStart, ?_, ?_, hUnique⟩
  · intro t
    have hP : (D t).PosSemidef := by
      have hSQ := posSemidef_self_mul_conjTranspose (D t)
      rw [(hFlow t).2.1.eq, (hFlow t).2.2.1] at hSQ
      exact hSQ
    exact ⟨(hFlow t).1, hP, (hFlow t).2.2.1, hRank t⟩
  · intro s t hst
    let work (u : ℝ) := 2 * (trace (dh u * D u)).re
    let rateNorm (u : ℝ) := @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (dh u)
    have hWork := closedShellTDHF_energy_work_balance h dh D g
      (fun p q r l => (hERI p q r l).2) s t
      (fun u _ => hDrive u) hRate.continuousOn (fun u _ => (hFlow u).1)
    have hBound (u : ℝ) : |work u| ≤ 2 * (D₀.rank : ℝ) * rateNorm u := by
      have hu := projector_trace_pair_bound (dh u) (D u) (hRateHerm u)
        (hFlow u).2.1 (hFlow u).2.2.1
      rw [hRank u] at hu
      change |(trace (dh u * D u)).re| ≤ rateNorm u * (D₀.rank : ℝ) at hu
      dsimp only [work]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
        mul_comm (D₀.rank : ℝ) (rateNorm u)]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    have hDCont : Continuous D :=
      continuous_iff_continuousAt.mpr fun u => (hFlow u).1.continuousAt
    let T : Matrix (o ⊕ v) (o ⊕ v) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)
    have hWorkCont : Continuous work :=
      continuous_const.mul (Complex.continuous_re.comp (T.continuous.comp (hRate.mul hDCont)))
    have hNormCont : Continuous rateNorm := continuous_l2_opNorm.comp hRate
    have hAbsInt :=
      intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := work) hst
    have hIntBound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst
      (hWorkCont.abs.intervalIntegrable s t)
      ((hNormCont.const_mul (2 * (D₀.rank : ℝ))).intervalIntegrable s t)
      (fun u _ => hBound u)
    rw [hWork]
    change |∫ u in s..t, work u| ≤ 2 * (D₀.rank : ℝ) * (∫ u in s..t, rateNorm u)
    refine hAbsInt.trans (hIntBound.trans_eq ?_)
    exact intervalIntegral.integral_const_mul _ _

end Coelestis.Response
