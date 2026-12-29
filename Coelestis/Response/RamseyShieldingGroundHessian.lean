import Coelestis.Response.RamseyShieldingFiniteField
import CoelestisShared.SimpleEigenpairBranch
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-! # RS-13 · Smooth finite ground energy and the Ramsey mixed Hessian

With a simple finite ground level and signed Hermitian matrix coefficients
of the two fields and their product, the exact electronic ground energy is
twice continuously differentiable at zero. The simple characteristic root
constructs the local implicit branch, which agrees with the actual lowest
eigenvalue. The accepted finite-field quotient then identifies the classical
mixed Hessian with the existing Ramsey coefficient. The magnetic operators
are supplied as matrices. -/

set_option autoImplicit false

open Matrix Filter Asymptotics
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ground energy of the actual finite two-field Hamiltonian is C² at
zero. No smooth eigenvalue branch is assumed. -/
theorem ramseyGroundEnergy_contDiffAt
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ramseyGroundEnergy e A B C p.1 p.2) 0 := by
  classical
  let : Nonempty ι := ⟨g⟩
  let E (p : ℝ × ℝ) := ramseyGroundEnergy e A B C p.1 p.2
  let H (p : ℝ × ℝ) : Matrix ι ι ℂ :=
    diagonal (fun i => (e i : ℂ)) + (p.1 : ℂ) • A + (p.2 : ℂ) • B + ((p.1 * p.2 : ℝ) : ℂ) • C
  let φ (p : (ℝ × ℝ) × ℝ) := ((Matrix.scalar ι (p.2 : ℂ) - H p.1).det).re
  let b := e g
  let μ : Fin 3 → Matrix ι ι ℂ := ![-A, -B, -C]
  let F (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, p.1 * p.2]
  have hHermμ (i : Fin 3) : (μ i).IsHermitian := by
    fin_cases i
    · exact hA.neg
    · exact hB.neg
    · exact hC.neg
  have hE (p : ℝ × ℝ) : E p = fieldGroundEnergy e μ (F p) := by
    unfold E ramseyGroundEnergy fieldGroundEnergy fieldHamiltonian
    congr 1
    ext i j
    simp only [dipoleCoupling, μ, F, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hF0 : F 0 = 0 := by
    funext i
    fin_cases i <;> simp [F]
  have hE0 : E 0 = b := by rw [hE, hF0, fieldGroundEnergy_zero e μ g hGround]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have hContE : ContinuousAt E 0 := by
    rw [show E = fieldGroundEnergy e μ ∘ F from funext hE]
    have hm : ContinuousAt (fieldGroundEnergy e μ) (F 0) := by
      rw [hF0]
      exact (hasFDerivAt_fieldGroundEnergy e μ g hHermμ hGround).continuousAt
    exact hm.comp hF.continuousAt
  have hH (p : ℝ × ℝ) : (H p).IsHermitian := by
    have hd : (diagonal (fun i => (e i : ℂ))).IsHermitian :=
      Matrix.isHermitian_diagonal_iff.mpr fun i => by simp [isSelfAdjoint_iff]
    exact ((hd.add (hA.smul (isSelfAdjoint_iff.mpr (by simp)))).add
      (hB.smul (isSelfAdjoint_iff.mpr (by simp)))).add
      (hC.smul (isSelfAdjoint_iff.mpr (by simp)))
  have hRoot (p : ℝ × ℝ) : φ (p, E p) = 0 := by
    let D := H p
    have hD : D.IsHermitian := hH p
    have hDmin := QM.Finite.groundEnergy_eq hD
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hD.eigenvalues
    have hiE : hD.eigenvalues i = E p := hi.symm.trans hDmin.symm
    have hSpec : (E p : ℂ) ∈ spectrum ℂ D := by
      rw [hD.spectrum_eq_image_range]
      exact ⟨_, Set.mem_range_self i, congrArg Complex.ofReal hiE⟩
    have hEval := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hSpec
    change ((Matrix.scalar ι (E p : ℂ) - D).det).re = 0
    rw [← Matrix.eval_charpoly, hEval.eq_zero, Complex.zero_re]
  have hφ : ContDiffAt ℝ 2 φ (0, b) := by
    have he₂ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have hx : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => (p.1.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
    have hy : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => (p.1.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
    have hxy : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ => ((p.1.1 * p.1.2 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_mul] using hx.mul hy
    have hEntry (i j : ι) : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ =>
        (Matrix.scalar ι (p.2 : ℂ) - H p.1) i j) := by
      simp only [Matrix.sub_apply, Matrix.scalar_apply, H, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp only [Matrix.diagonal_apply, hij, ite_true, ite_false] <;>
        fun_prop
    have hDet : ContDiff ℝ 2
        (fun p : (ℝ × ℝ) × ℝ => (Matrix.scalar ι (p.2 : ℂ) - H p.1).det) := by
      simp only [Matrix.det_apply']
      apply ContDiff.sum
      intro σ _
      exact contDiff_const.mul (contDiff_prod fun i _ => hEntry (σ i) i)
    exact (Complex.reCLM.contDiff.comp hDet).contDiffAt
  have hAxis (energy : ℝ) : φ (0, energy) = ∏ i, (energy - e i) := by
    have hDiag : Matrix.scalar ι (energy : ℂ) - H 0 =
        diagonal (fun i => ((energy - e i : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j <;>
        simp [H, Matrix.scalar_apply, Matrix.sub_apply, h]
    change ((Matrix.scalar ι (energy : ℂ) - H 0).det).re = _
    rw [hDiag, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  let Q (energy : ℝ) := ∏ i ∈ Finset.univ.erase g, (energy - e i)
  have hQ : DifferentiableAt ℝ Q b := by dsimp only [Q]; fun_prop
  have hQ0 : Q b ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (hGround i (Finset.ne_of_mem_erase hi)).ne
  have hFactor : (fun energy : ℝ => φ (0, energy)) = fun energy => (energy - b) * Q energy := by
    funext energy
    rw [hAxis, ← Finset.prod_erase_mul _ _ (Finset.mem_univ g)]
    exact mul_comm _ _
  have hDerivative : HasDerivAt (fun energy : ℝ => φ (0, energy)) (Q b) b := by
    rw [hFactor]
    simpa only [id_eq, sub_self, zero_mul, one_mul, zero_add, add_zero] using
      ((hasDerivAt_id b).sub_const b).fun_mul hQ.hasDerivAt
  let D := fderiv ℝ φ (0, b) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hD : HasFDerivAt (fun energy : ℝ => φ (0, energy)) D b :=
    (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp b
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have hD1 : D 1 = Q b := hD.hasDerivAt.unique hDerivative
  have hDApply (energy : ℝ) : D energy = energy * Q b := by
    calc
      D energy = energy * D 1 := by simpa [smul_eq_mul] using D.map_smul energy (1 : ℝ)
      _ = energy * Q b := by rw [hD1]
  have hInv : D.IsInvertible := Coelestis.Shared.isInvertible_of_injective_finiteDimensional D
    (fun x y h => mul_right_cancel₀ hQ0 (by simpa only [hDApply] using h))
  have hTwo : (2 : ℕ∞ω) ≠ 0 := by norm_num
  let W := hφ.implicitFunction hTwo hInv
  have hW : ContDiffAt ℝ 2 W 0 := hφ.contDiffAt_implicitFunction hTwo hInv
  have hPair : Tendsto (fun p : ℝ × ℝ => (p, E p)) (𝓝 0) (𝓝 (0, b)) := by
    rw [← hE0]
    exact tendsto_id.prodMk_nhds hContE.tendsto
  have hLocal := hPair.eventually (hφ.eventually_apply_eq_iff_implicitFunction hTwo hInv)
  have hAgree : E =ᶠ[𝓝 0] W := by
    filter_upwards [hLocal] with p hp
    have hp0 : φ (p, E p) = φ (0, b) := (hRoot p).trans (by simpa only [hE0] using (hRoot 0).symm)
    exact (hp.mp hp0).symm
  exact hW.congr_of_eventuallyEq hAgree

private theorem local_taylor_two (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    (fun t => f t - (f 0 + t * deriv f 0 + (t ^ 2 / 2) * iteratedDeriv 2 f 0)) =o[𝓝 0]
      fun t => t ^ 2 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hs
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have hOpen : IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
  have hTaylor := taylor_isLittleO (convex_ball (0 : ℝ) δ) h0 (hfs.mono hBall)
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds _ hδ)] at hTaylor
  refine (hTaylor.congr_left ?_).congr_right (fun t => by simp)
  intro t
  congr 1
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero]
  norm_num [Nat.factorial, smul_eq_mul]
  rw [derivWithin_of_isOpen hOpen h0, iteratedDerivWithin_of_isOpen hOpen h0]
  ring

private theorem centered_second_diff_limit (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun t : ℝ => (f t + f (-t) - 2 * f 0) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f 0)) := by
  let Q (t : ℝ) := f 0 + t * deriv f 0 + (t ^ 2 / 2) * iteratedDeriv 2 f 0
  let r (t : ℝ) := f t - Q t
  have hSmall : r =o[𝓝 0] fun t => t ^ 2 := local_taylor_two f hf
  have hNeg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    have h := (continuous_neg : Continuous (fun t : ℝ => -t)).continuousAt (x := 0)
    change Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-(0 : ℝ))) at h
    simpa only [neg_zero] using h
  have hSmallNeg : (fun t => r (-t)) =o[𝓝 0] fun t => t ^ 2 := by
    have h := hSmall.comp_tendsto hNeg
    change (fun t => r (-t)) =o[𝓝 0] (fun t : ℝ => (-t) ^ 2) at h
    simpa only [neg_sq] using h
  have hp := hSmall.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hn := hSmallNeg.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have h := (hp.add hn).add (tendsto_const_nhds (x := iteratedDeriv 2 f 0))
  simp only [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [r, Q]
  field_simp
  ring

private theorem second_deriv_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : V → ℝ} (hW : ContDiffAt ℝ 2 W 0) (u : V) :
    iteratedDeriv 2 (fun t : ℝ => W (t • u)) 0 = iteratedFDeriv ℝ 2 W 0 (fun _ => u) := by
  obtain ⟨s, hs, hWs⟩ := hW.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨o, hos, ho, h0o⟩ := mem_nhds_iff.mp hs
  let g : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hg0 : g 0 ∈ o := by simpa [g] using h0o
  have hgo : IsOpen (g ⁻¹' o) := ho.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right (hWs.mono hos) ho.uniqueDiffOn
    hgo.uniqueDiffOn hg0 (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hgo (show (0 : ℝ) ∈ g ⁻¹' o from hg0),
    iteratedFDerivWithin_of_isOpen 2 ho hg0] at h
  have hcomp : (fun t : ℝ => W (t • u)) = W ∘ g := by funext t; simp [g]
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g]

/-- The mixed second Fréchet derivative of the exact finite ground energy
equals the signed finite-dimensional Ramsey coefficient. -/
theorem ramseyGroundEnergy_mixedHessian
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    iteratedFDeriv ℝ 2 (fun p : ℝ × ℝ => ramseyGroundEnergy e A B C p.1 p.2) 0
      ![(1, 0), (0, 1)] = ramseyShielding e A B C g := by
  let W (p : ℝ × ℝ) := ramseyGroundEnergy e A B C p.1 p.2
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  let p := u + v
  let q := u - v
  have hW : ContDiffAt ℝ 2 W 0 := ramseyGroundEnergy_contDiffAt e A B C g hGround hA hB hC
  have hLine (z : ℝ × ℝ) : ContDiffAt ℝ 2 (fun t : ℝ => W (t • z)) 0 := by
    have hLinear : ContDiffAt ℝ 2 (fun t : ℝ => t • z) (0 : ℝ) := by fun_prop
    have hAt : ContDiffAt ℝ 2 W ((fun t : ℝ => t • z) 0) := by
      simpa only [zero_smul] using hW
    exact ContDiffAt.fun_comp (g := W) (f := fun t : ℝ => t • z) 0 hAt hLinear
  have hp := centered_second_diff_limit (fun t : ℝ => W (t • p)) (hLine p)
  have hq := centered_second_diff_limit (fun t : ℝ => W (t • q)) (hLine q)
  have hSym := hW.isSymmSndFDerivAt (n := 2) (by simp)
  have hPolar :
      (iteratedFDeriv ℝ 2 W 0 (fun _ => p) - iteratedFDeriv ℝ 2 W 0 (fun _ => q)) / 4 =
        iteratedFDeriv ℝ 2 W 0 ![u, v] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, p, q,
      map_add, map_sub, add_apply, sub_apply]
    rw [hSym.eq v u]
    ring
  have hLimit := (hp.sub hq).div_const 4
  rw [second_deriv_line hW p, second_deriv_line hW q, hPolar] at hLimit
  have hpCoord (t : ℝ) : t • p = (t, t) := by
    ext <;> simp [p, u, v, smul_eq_mul]
  have hqCoord (t : ℝ) : t • q = (t, -t) := by
    ext <;> simp [q, u, v, smul_eq_mul]
  have hHessianLimit :
      Tendsto (fun t : ℝ =>
          (ramseyGroundEnergy e A B C t t - ramseyGroundEnergy e A B C t (-t) -
           ramseyGroundEnergy e A B C (-t) t + ramseyGroundEnergy e A B C (-t) (-t)) / (4 * t ^ 2))
        (𝓝[≠] 0) (𝓝 (iteratedFDeriv ℝ 2 W 0 ![u, v])) := by
    refine hLimit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    change ((W (t • p) + W ((-t) • p) - 2 * W (0 • p)) / t ^ 2 -
      (W (t • q) + W ((-t) • q) - 2 * W (0 • q)) / t ^ 2) / 4 = _
    rw [hpCoord t, hpCoord (-t), hqCoord t, hqCoord (-t), zero_smul, zero_smul, neg_neg]
    dsimp only [W]
    field_simp
    ring
  exact tendsto_nhds_unique hHessianLimit (tendsto_ramsey_finiteField e A B C g hGround hA hB hC)

end Coelestis.Response
