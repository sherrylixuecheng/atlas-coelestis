import Coelestis.Response.ClosedShellTDHFDrivenProjectorFlow
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# RS-09 · Isospectral driven TDHF at fractional occupation

A continuous Hermitian one-body drive and real permutation-symmetric
ERIs determine a unique finite closed-shell TDHF trajectory from any
Hermitian initial density. Dynamical unitary conjugation preserves the
whole occupation spectrum and the Pauli interval when the initial
occupations lie in it. Construct the self-consistent unitary trajectory
by a bounded cutoff, prove its Gram matrix is constant, and remove the
cutoff on that trajectory.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Metric Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator ComplexOrder Topology NNReal

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private abbrev M (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ
private abbrev ERI (o v : Type*) := o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ

private noncomputable def fockGenerator (h : M o v) (g : ERI o v) (D : M o v) : M o v :=
  (-Complex.I) • closedShellFock h (fun p q r s => (g p q r s : ℂ)) D

private theorem generator_skew (h D : M o v) (g : ERI o v)
    (hh : h.IsHermitian) (hg : IsRealERI g) (hD : D.IsHermitian) :
    (fockGenerator h g D)ᴴ = -(fockGenerator h g D) := by
  have hF : (closedShellFock h (fun p q r s => (g p q r s : ℂ)) D).IsHermitian := by
    apply closedShellFock_isHermitian _ _ hh _ _ hD
    · intro p q r s
      exact congrArg Complex.ofReal (hg p q r s).2
    · intro p q r s
      rw [Complex.star_def, Complex.conj_ofReal, (hg p q r s).1, hg.swap34 q p r s]
  unfold fockGenerator
  rw [Matrix.conjTranspose_smul, hF.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    neg_smul, neg_neg]

private theorem conjugated_hermitian (U D : M o v) (hD : D.IsHermitian) :
    (U * D * Uᴴ).IsHermitian := by
  change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hD.eq, Matrix.mul_assoc]

private theorem generator_commutator (h D : M o v) (g : ERI o v) :
    closedShellTDHFField h g D = fockGenerator h g D * D - D * fockGenerator h g D := by
  simp only [closedShellTDHFField, fockGenerator, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem charpoly_conjugated (U D : M o v) (hU : Uᴴ * U = 1) :
    (U * D * Uᴴ).charpoly = D.charpoly := by
  rw [Matrix.charpoly_mul_comm (U * D) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private theorem pauli_conjugated (U D : M o v) (hU : U * Uᴴ = 1)
    (hD : D.PosSemidef) (hUpper : (1 - D).PosSemidef) :
    (U * D * Uᴴ).PosSemidef ∧ (1 - U * D * Uᴴ).PosSemidef := by
  refine ⟨hD.mul_mul_conjTranspose_same U, ?_⟩
  have hComp := hUpper.mul_mul_conjTranspose_same U
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU] at hComp

open private ode_global_of_window_bounds compact_window_state_bounds ode_unique_all
  adjointCLM projectorSize projectorSize_eq projectorSize_contDiff frob frob_nonneg from
  Coelestis.Response.ClosedShellTDHFDrivenProjectorFlow
open private twoElectronLinear from Coelestis.Response.ClosedShellTDHFProjectorFlow

private noncomputable def fockInteraction (g : ERI o v) : M o v →L[ℝ] M o v :=
  LinearMap.toContinuousLinearMap (twoElectronLinear g)

private theorem generator_formula (h D : M o v) (g : ERI o v) :
    fockGenerator h g D = (-Complex.I) • (h + fockInteraction g D) := rfl

private theorem generator_path_continuous (h D : ℝ → M o v) (g : ERI o v)
    (hh : Continuous h) (hD : Continuous D) :
    Continuous (fun t => fockGenerator (h t) g (D t)) := by
  simp only [generator_formula]
  exact (hh.add ((fockInteraction g).continuous.comp hD)).fun_const_smul (-Complex.I)

private theorem propagator_field_smooth (g : ERI o v) (D₀ : M o v) :
    ContDiff ℝ 1 (fun p : M o v × M o v => fockGenerator p.1 g (p.2 * D₀ * (p.2)ᴴ) * p.2) := by
  let A : M o v →L[ℝ] M o v := adjointCLM
  have hAdj : ContDiff ℝ 1 (fun p : M o v × M o v => (p.2)ᴴ) :=
    A.contDiff.comp contDiff_snd
  have hDensity : ContDiff ℝ 1 (fun p : M o v × M o v => p.2 * D₀ * (p.2)ᴴ) :=
    (contDiff_snd.mul contDiff_const).mul hAdj
  have hF : ContDiff ℝ 1 (fun p : M o v × M o v =>
      p.1 + fockInteraction g (p.2 * D₀ * (p.2)ᴴ)) :=
    contDiff_fst.add ((fockInteraction g).contDiff.comp hDensity)
  simp only [generator_formula]
  exact (hF.const_smul (-Complex.I)).mul contDiff_snd

private theorem propagator_gram (U A : ℝ → M o v) (hStart : U 0 = 1)
    (hD : ∀ t, HasDerivAt U (A t * U t) t) (hA : ∀ t, (A t)ᴴ = -(A t)) :
    ∀ t, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 := by
  let G (t : ℝ) := (U t)ᴴ * U t
  have hG (t : ℝ) : HasDerivAt G (0 : M o v) t := by
    let adj : M o v →L[ℝ] M o v := adjointCLM
    have hAdj := adj.hasFDerivAt.comp_hasDerivAt t (hD t)
    change HasDerivAt (fun s => (U s)ᴴ) ((A t * U t)ᴴ) t at hAdj
    have h := hAdj.fun_mul (hD t)
    refine h.congr_deriv ?_
    rw [Matrix.conjTranspose_mul, hA t]
    simp only [mul_neg, neg_mul, Matrix.mul_assoc, neg_add_cancel]
  intro t
  have hConst : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  have hLeft : (U t)ᴴ * U t = 1 := by
    simpa only [G, hStart, Matrix.conjTranspose_one, Matrix.one_mul] using hConst
  exact ⟨hLeft, mul_eq_one_comm.mp hLeft⟩

set_option maxHeartbeats 700000 in
private theorem exists_self_consistent_propagator
    (h : ℝ → M o v) (g : ERI o v) (D₀ : M o v) (hh : Continuous h)
    (hHerm : ∀ t, (h t).IsHermitian) (hg : IsRealERI g) (hD₀ : D₀.IsHermitian) :
    ∃ U : ℝ → M o v, U 0 = 1 ∧ ∀ t,
      HasDerivAt U (fockGenerator (h t) g (U t * D₀ * (U t)ᴴ) * U t) t ∧
      (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := |projectorSize (1 : M o v)| + 1
      rOut := |projectorSize (1 : M o v)| + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let B (p : M o v × M o v) := b (projectorSize p.2) •
    (fockGenerator p.1 g (p.2 * D₀ * (p.2)ᴴ) * p.2)
  let cut (t : ℝ) (X : M o v) := B (h t, X)
  have hSmooth : ContDiff ℝ 1 B :=
    (b.contDiff.comp (projectorSize_contDiff.comp contDiff_snd)).smul
      (propagator_field_smooth g D₀)
  let r := Real.sqrt (Fintype.card (o ⊕ v)) * Real.sqrt b.rOut
  have hSupport (H X : M o v) (hX : X ∉ closedBall (0 : M o v) r) : B (H, X) = 0 := by
    have hb : b (projectorSize X) = 0 := by
      by_contra hNZ
      have hDist : dist (projectorSize X) (0 : ℝ) < b.rOut :=
        lt_of_not_ge (fun hLe => hNZ (b.zero_of_le_dist hLe))
      rw [Real.dist_eq, sub_zero] at hDist
      have hSize : projectorSize X ≤ b.rOut := ((le_abs_self _).trans_lt hDist).le
      have hNorm : frob X ≤ Real.sqrt b.rOut := by
        apply (sq_le_sq₀ (frob_nonneg X) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt b.rOut_pos.le, ← projectorSize_eq]
        exact hSize
      apply hX
      rw [mem_closedBall, dist_zero_right]
      exact (linfty_opNorm_le_sqrt_card_mul_frobenius_norm X).trans
        (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))
    simp only [B, hb, zero_smul]
  have hTime (X : M o v) : Continuous (fun t => cut t X) :=
    hSmooth.continuous.comp (hh.prodMk continuous_const)
  have hWindow (R : ℝ) (_ : 0 < R) :=
    compact_window_state_bounds h hh B hSmooth r hSupport R
  obtain ⟨U, hStart, hCut⟩ := ode_global_of_window_bounds cut hTime hWindow (1 : M o v)
  let A (t : ℝ) := b (projectorSize (U t)) • fockGenerator (h t) g (U t * D₀ * (U t)ᴴ)
  have hA (t : ℝ) : (A t)ᴴ = -(A t) := by
    have hSkew := generator_skew (h t) (U t * D₀ * (U t)ᴴ) g
      (hHerm t) hg (conjugated_hermitian _ _ hD₀)
    simp only [A, Matrix.conjTranspose_smul, star_trivial, hSkew, smul_neg]
  have hU (t : ℝ) : HasDerivAt U (A t * U t) t := by
    have hField : A t * U t = cut t (U t) := by
      simp only [A, smul_mul_assoc, cut, B]
    rw [hField]
    exact hCut t
  have hGram := propagator_gram U A hStart hU hA
  refine ⟨U, hStart, fun t => ⟨?_, (hGram t).1, (hGram t).2⟩⟩
  have hSize : projectorSize (U t) = projectorSize (1 : M o v) := by
    unfold projectorSize
    rw [(hGram t).2, Matrix.conjTranspose_one, Matrix.one_mul]
  have hInside : projectorSize (U t) ∈ ball (0 : ℝ) b.rIn := by
    rw [mem_ball, Real.dist_eq, sub_zero, hSize]
    change |projectorSize (1 : M o v)| < |projectorSize (1 : M o v)| + 1
    linarith
  have hb : b (projectorSize (U t)) = 1 := (b.eventuallyEq_one_of_mem_ball hInside).self_of_nhds
  simpa only [A, hb, one_smul] using hU t

private theorem conjugated_density_derivative (U : ℝ → M o v) (D₀ A : M o v) (t : ℝ)
    (hA : Aᴴ = -A) (hU : HasDerivAt U (A * U t) t) :
    HasDerivAt (fun s => U s * D₀ * (U s)ᴴ)
      (A * (U t * D₀ * (U t)ᴴ) - U t * D₀ * (U t)ᴴ * A) t := by
  let adj : M o v →L[ℝ] M o v := adjointCLM
  have hAdj := adj.hasFDerivAt.comp_hasDerivAt t hU
  change HasDerivAt (fun s => (U s)ᴴ) ((A * U t)ᴴ) t at hAdj
  refine ((hU.mul_const D₀).fun_mul hAdj).congr_deriv ?_
  rw [Matrix.conjTranspose_mul, hA]
  simp only [mul_neg, sub_eq_add_neg, Matrix.mul_assoc]

private theorem clm_window_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → E →L[ℝ] E) (hL : Continuous L) :
    ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc (-R) R, LipschitzWith K (L t) := by
  intro R _
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hL.continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, fun t ht => ?_⟩
  exact ContinuousLinearMap.opNorm_le_iff_lipschitzWith.mp ((hC t ht).trans (le_max_left _ _))

private noncomputable def commutatorLinear : M o v →L[ℝ] (M o v →L[ℝ] M o v) :=
  ContinuousLinearMap.mul ℝ (M o v) - (ContinuousLinearMap.mul ℝ (M o v)).flip

private theorem commutatorLinear_apply (A X : M o v) :
    commutatorLinear A X = A * X - X * A := rfl

private theorem commutator_difference {S : Type*} [Ring S] (A B X Y : S) :
    (A * X - X * A) - (B * Y - Y * B) =
      (A * (X - Y) - (X - Y) * A) - (Y * (A - B) - (A - B) * Y) := by
  noncomm_ring

private theorem generator_sub (h X Y : M o v) (g : ERI o v) :
    fockGenerator h g X - fockGenerator h g Y =
      (-Complex.I) • fockInteraction g (X - Y) := by
  simp only [generator_formula, map_sub, ← smul_sub, add_sub_add_left_eq_sub]

set_option maxHeartbeats 500000 in
private theorem nonlinear_density_unique (h : ℝ → M o v) (g : ERI o v)
    (hh : Continuous h) (D E : ℝ → M o v) (hInit : D 0 = E 0)
    (hD : ∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t)
    (hE : ∀ t, HasDerivAt E (closedShellTDHFField (h t) g (E t)) t) : D = E := by
  let A (t : ℝ) := fockGenerator (h t) g (D t)
  let G : M o v →L[ℝ] M o v := (-Complex.I) • fockInteraction g
  let L (t : ℝ) : M o v →L[ℝ] M o v :=
    commutatorLinear (A t) - (commutatorLinear (E t)).comp G
  have hDcont : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hEcont : Continuous E := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have hAcont : Continuous A := generator_path_continuous h D g hh hDcont
  have hL : Continuous L :=
    (commutatorLinear.continuous.comp hAcont).sub
      ((commutatorLinear.continuous.comp hEcont).clm_comp continuous_const)
  let Δ (t : ℝ) := D t - E t
  have hDelta (t : ℝ) : HasDerivAt Δ (L t (Δ t)) t := by
    refine ((hD t).fun_sub (hE t)).congr_deriv ?_
    rw [generator_commutator, generator_commutator]
    change _ = commutatorLinear (A t) (Δ t) - commutatorLinear (E t) (G (Δ t))
    rw [commutatorLinear_apply, commutatorLinear_apply]
    have hLin : fockGenerator (h t) g (D t) - fockGenerator (h t) g (E t) = G (Δ t) :=
      generator_sub (h t) (D t) (E t) g
    rw [← hLin]
    exact commutator_difference _ _ _ _
  have hZero (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : M o v)) (L t 0) t := by
    rw [map_zero]
    exact hasDerivAt_const t _
  have hStart : Δ 0 = 0 := sub_eq_zero.mpr hInit
  have hConst := ode_unique_all (fun t X => L t X) (clm_window_lipschitz L hL) hStart hDelta hZero
  funext t
  exact sub_eq_zero.mp (congrFun hConst t)

set_option maxHeartbeats 650000 in
/-- The actual global driven finite TDHF flow transports any Hermitian
initial density by its self-consistent unitary propagator. In particular
the characteristic polynomial and the Pauli occupation interval are
preserved, including for fractional occupations. -/
theorem closedShellTDHF_driven_isospectral_flow
    (h : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hContinuous : Continuous h) (hHermitian : ∀ t, (h t).IsHermitian)
    (hERI : IsRealERI g) (hHerm : D₀.IsHermitian) :
    ∃ (D U : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ), D 0 = D₀ ∧ U 0 = 1 ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        HasDerivAt U (((-Complex.I) •
          closedShellFock (h t) (fun p q r s => (g p q r s : ℂ)) (D t)) * U t) t ∧
        (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 ∧
        D t = U t * D₀ * (U t)ᴴ ∧ (D t).IsHermitian ∧ (D t).charpoly = D₀.charpoly ∧
        (D₀.PosSemidef → (1 - D₀).PosSemidef → (D t).PosSemidef ∧ (1 - D t).PosSemidef)) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField (h t) g (D' t)) t) → D' = D) ∧
      (∀ U' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, U' 0 = 1 →
        (∀ t, HasDerivAt U' (((-Complex.I) •
          closedShellFock (h t) (fun p q r s => (g p q r s : ℂ)) (D t)) * U' t) t) → U' = U) := by
  obtain ⟨U, hStart, hU⟩ := exists_self_consistent_propagator h g D₀ hContinuous hHermitian hERI hHerm
  let D (t : ℝ) := U t * D₀ * (U t)ᴴ
  have hD₀ : D 0 = D₀ := by simp [D, hStart]
  have hD (t : ℝ) : HasDerivAt D (closedShellTDHFField (h t) g (D t)) t := by
    rw [generator_commutator]
    exact conjugated_density_derivative U D₀ (fockGenerator (h t) g (D t)) t
      (generator_skew (h t) (D t) g (hHermitian t) hERI (conjugated_hermitian _ _ hHerm)) (hU t).1
  refine ⟨D, U, hD₀, hStart, ?_, ?_, ?_⟩
  · intro t
    exact ⟨hD t, (hU t).1, (hU t).2.1, (hU t).2.2, rfl,
      conjugated_hermitian _ _ hHerm, charpoly_conjugated _ _ (hU t).2.1,
      pauli_conjugated _ _ (hU t).2.2⟩
  · intro E hE₀ hE
    exact nonlinear_density_unique h g hContinuous E D (hE₀.trans hD₀.symm) hE hD
  · intro W hW₀ hW
    let L (t : ℝ) : M o v →L[ℝ] M o v :=
      ContinuousLinearMap.mul ℝ (M o v) (fockGenerator (h t) g (D t))
    have hDcont : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
    have hL : Continuous L := (ContinuousLinearMap.mul ℝ (M o v)).continuous.comp
      (generator_path_continuous h D g hContinuous hDcont)
    exact ode_unique_all (fun t X => L t X) (clm_window_lipschitz L hL)
      (hW₀.trans hStart.symm) hW (fun t => (hU t).1)

end Coelestis.Response
