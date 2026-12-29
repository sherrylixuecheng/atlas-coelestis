import Coelestis.Plasma.GradShafranovCriticalLimit

/-!
# Positive-radius critical-limit checks for PL-11

For ψ(R,Z)=R²Z², F=0, μ=1 and p(s)=−2s, the Grad–Shafranov residual
vanishes at R=1 for all Z. At (1,0,0) the flux differential vanishes, but
points (1,0,t) with t>0 are regular and force-balanced and approach it.
The quadratic zero-profile counterexample separately checks what fails
if only pointwise force balance is known.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace Coelestis.Plasma

example :
    let ψ : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 * q.2 ^ 2
    let p : ℝ → ℝ := fun s => -2 * s
    let x : Fin 3 → ℝ := ![1, 0, 0]
    fderiv ℝ ψ (cylRadius x, x 2) = 0 ∧
      gradShafranovResidual ψ 0 p 1 (cylRadius x, x 2) = 0 := by
  let ψ : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 * q.2 ^ 2
  let p : ℝ → ℝ := fun s => -2 * s
  let path : ℝ → Fin 3 → ℝ := fun t => ![1, 0, t]
  let x := path 0
  change fderiv ℝ ψ (cylRadius x, x 2) = 0 ∧ _
  have hR (t : ℝ) : cylRadius (path t) = 1 := by norm_num [cylRadius, path]
  have hZ (t : ℝ) : path t 2 = t := by simp [path]
  have hψ : ContDiff ℝ 2 ψ := by dsimp [ψ]; fun_prop
  have hp : ContDiff ℝ 1 p := by dsimp [p]; fun_prop
  have hD (q : ℝ × ℝ) :
      fderiv ℝ ψ q = (q.1 ^ 2 * (2 * q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (q.2 ^ 2 * (2 * q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    unfold ψ
    rw [fderiv_fun_mul (by fun_prop) (by fun_prop), fderiv_fun_pow 2 (by fun_prop),
      fderiv_fun_pow 2 (by fun_prop)]
    norm_num [fderiv_snd, fderiv_fst, nsmul_eq_mul, smul_smul]
  have hDR : fluxDerivR ψ = fun q => 2 * q.1 * q.2 ^ 2 := by
    funext q
    rw [fluxDerivR, hD]
    simp
    ring
  have hDZ : fluxDerivZ ψ = fun q => 2 * q.2 * q.1 ^ 2 := by
    funext q
    rw [fluxDerivZ, hD]
    simp
    ring
  have hDRR (q : ℝ × ℝ) : fluxDerivR (fluxDerivR ψ) q = 2 * q.2 ^ 2 := by
    rw [fluxDerivR, hDR, fderiv_fun_mul (by fun_prop) (by fun_prop),
      fderiv_const_mul (by fun_prop), fderiv_fun_pow 2 (by fun_prop)]
    simp [fderiv_fst, fderiv_snd]
    ring
  have hDZZ (q : ℝ × ℝ) : fluxDerivZ (fluxDerivZ ψ) q = 2 * q.1 ^ 2 := by
    rw [fluxDerivZ, hDZ, fderiv_fun_mul (by fun_prop) (by fun_prop),
      fderiv_const_mul (by fun_prop), fderiv_fun_pow 2 (by fun_prop)]
    simp [fderiv_fst, fderiv_snd]
    ring
  have hPres (s : ℝ) : HasDerivAt p (-2) s := by
    simpa [p] using (hasDerivAt_id s).const_mul (-2)
  have hBalance (t : ℝ) (ht : 0 < t) :
      ∀ i, crossProduct ((1 : ℝ)⁻¹ • partialCurl3 (axisymField ψ 0) (path t))
        (axisymField ψ 0 (path t)) i =
        partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) (path t) i := by
    have hReg : fluxDerivZ ψ (cylRadius (path t), path t 2) ≠ 0 := by
      rw [hDZ, hR, hZ]
      positivity
    apply (gradShafranov_cartesian_iff ψ 0 0 p (fun _ => -2) 1 (path t) hψ
      (fun s => hasDerivAt_const s 0) hPres zero_lt_one (by rw [hR]; exact zero_lt_one)
      (.inr hReg)).mpr
    simp only [Pi.zero_apply, zero_mul, add_zero]
    change gradShafranovOperator (cylRadius (path t)) (fluxDerivR ψ (cylRadius (path t), path t 2))
      (fluxDerivR (fluxDerivR ψ) (cylRadius (path t), path t 2))
      (fluxDerivZ (fluxDerivZ ψ) (cylRadius (path t), path t 2)) +
      (1 : ℝ) * cylRadius (path t) ^ 2 * -2 = 0
    rw [hDRR, hDZZ, hDR, hR, hZ, gradShafranovOperator]
    ring
  refine ⟨?_, gradShafranov_of_regular_balance_limit ψ 0 p 1 x hψ contDiff_const hp zero_lt_one
    (by change 0 < cylRadius (path 0); rw [hR]; exact zero_lt_one) ?_⟩
  · simp [x, hR, hZ, hD]
  have hpath : Continuous path := by
    apply continuous_pi fun i => ?_
    fin_cases i
    · simpa [path] using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
    · simpa [path] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
    · change Continuous (fun t : ℝ => t)
      exact continuous_id
  have hT : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    hpath.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  refine ⟨by rw [hR]; exact zero_lt_one, .inr ?_, hBalance t ht'⟩
  rw [hDZ, hR, hZ]
  exact ne_of_gt (by positivity : 0 < 2 * t * (1 : ℝ) ^ 2)

end Coelestis.Plasma
