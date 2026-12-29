import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# EA-22 · The normal compliance of an isotropic elastic half-space

The homogeneous solid occupies depth `z ≥ 0`, with outward normal `-e_z`. Rotate a nonzero
horizontal wavevector to the first axis and use real quadratures `U(z) sin(k x)` and
`W(z) cos(k x)` for the longitudinal and inward displacements. With no transverse
component or body force, the static Navier–Lamé equations give the two modal equations
below. In particular the divergence amplitude is `k U + W'`. The shear and normal stress
amplitudes at the surface are `μ(U' - k W)` and `λ k U + (λ + 2μ)W'`. Thus a positive
inward normal traction amplitude `P` requires the normal stress amplitude `-P`.

The decaying affine-times-exponential solution yields
`W(0) = P (λ + 2μ)/(2μ k (λ + μ))`. In Young's modulus and Poisson's ratio this is
`2 (1 - ν²) P/(E k)`. The physical bulk stability assumptions imply the two positivity
conditions used here. Fourier superposition and the zero horizontal mode require their own
treatment.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set Filter Topology

namespace Coelestis.Elasticity

/-- The Fourier-mode Navier–Lamé equations and the normal-load boundary conditions.
Here `k` is angular wavenumber and `P` is the amplitude of inward surface traction. -/
noncomputable def boussinesqNormalModeSolves (lam μ k P : ℝ) (U W : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, 0 ≤ z →
    μ * (deriv (deriv U) z - k ^ 2 * U z) -
      (lam + μ) * k * (k * U z + deriv W z) = 0 ∧
    μ * (deriv (deriv W) z - k ^ 2 * W z) +
      (lam + μ) * (k * deriv U z + deriv (deriv W) z) = 0) ∧
  μ * (deriv U 0 - k * W 0) = 0 ∧
  lam * k * U 0 + (lam + 2 * μ) * deriv W 0 = -P

/-- Longitudinal sine-quadrature displacement for the normal traction mode. -/
noncomputable def boussinesqLongitudinalMode (lam μ k P z : ℝ) : ℝ :=
  (-(P / (2 * k * (lam + μ))) + P / (2 * μ) * z) * exp (-k * z)

/-- Inward normal cosine-quadrature displacement for the normal traction mode. -/
noncomputable def boussinesqInwardMode (lam μ k P z : ℝ) : ℝ :=
  (P * (lam + 2 * μ) / (2 * μ * k * (lam + μ)) + P / (2 * μ) * z) * exp (-k * z)

private lemma hasDerivAt_exp_affine (a b k z : ℝ) :
    HasDerivAt (fun t : ℝ => (a + b * t) * exp (-k * t))
      ((b - k * (a + b * z)) * exp (-k * z)) z := by
  have hLin : HasDerivAt (fun t : ℝ => a + b * t) b z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_add a
  have hExp : HasDerivAt (fun t : ℝ => exp (-k * t)) (exp (-k * z) * -k) z := by
    simpa using ((hasDerivAt_id z).const_mul (-k)).exp
  convert hLin.mul hExp using 1
  ring

private lemma deriv_exp_affine (a b k z : ℝ) :
    deriv (fun t : ℝ => (a + b * t) * exp (-k * t)) z =
      ((b - k * a) + (-k * b) * z) * exp (-k * z) := by
  rw [(hasDerivAt_exp_affine a b k z).deriv]
  ring

private lemma deriv_deriv_exp_affine (a b k z : ℝ) :
    deriv (deriv (fun t : ℝ => (a + b * t) * exp (-k * t))) z =
      (k ^ 2 * (a + b * z) - 2 * k * b) * exp (-k * z) := by
  rw [show deriv (fun t : ℝ => (a + b * t) * exp (-k * t)) =
      (fun t : ℝ => ((b - k * a) + (-k * b) * t) * exp (-k * t)) from
        funext (deriv_exp_affine a b k),
    deriv_exp_affine]
  ring

private lemma tendsto_exp_affine (a b : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun z : ℝ => (a + b * z) * exp (-k * z)) atTop (𝓝 0) := by
  have hConst : Tendsto (fun z : ℝ => exp (-k * z)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  have hLinear : Tendsto (fun z : ℝ => z * exp (-k * z)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have hSum := (hConst.const_mul a).add (hLinear.const_mul b)
  simpa only [mul_add, add_mul, mul_assoc, mul_zero, add_zero] using hSum

/-- The explicit inward load mode satisfies the static equations and both traction conditions,
decays into the solid, and has the stated surface compliance. -/
theorem boussinesq_normal_mode (lam μ k P : ℝ)
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hk : 0 < k) :
    boussinesqNormalModeSolves lam μ k P
      (boussinesqLongitudinalMode lam μ k P) (boussinesqInwardMode lam μ k P) ∧
    Tendsto (boussinesqLongitudinalMode lam μ k P) atTop (𝓝 0) ∧
    Tendsto (boussinesqInwardMode lam μ k P) atTop (𝓝 0) ∧
    boussinesqInwardMode lam μ k P 0 = P * (lam + 2 * μ) / (2 * μ * k * (lam + μ)) := by
  refine ⟨?_, tendsto_exp_affine _ _ hk, tendsto_exp_affine _ _ hk,
    by simp [boussinesqInwardMode]⟩
  unfold boussinesqNormalModeSolves boussinesqLongitudinalMode boussinesqInwardMode
  refine ⟨fun z _ => ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [deriv_deriv_exp_affine, deriv_exp_affine, mul_zero, neg_zero, add_zero,
      exp_zero, mul_one] <;>
    field_simp [hμ.ne', hLamμ.ne', hk.ne'] <;> ring

/-- The inward compliance in Young's modulus and Poisson's ratio, with the angular-wavenumber
convention. The elastic constants are tied by the isotropic Hooke relations. -/
theorem boussinesq_normal_mode_young {lam μ E ν k P : ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hE : 0 < E) (hk : 0 < k)
    (hYoung : E = 2 * μ * (1 + ν)) (hLame : (1 - 2 * ν) * lam = 2 * μ * ν) :
    boussinesqInwardMode lam μ k P 0 = 2 * (1 - ν ^ 2) * P / (E * k) := by
  rw [(boussinesq_normal_mode lam μ k P hμ hLamμ hk).2.2.2]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [hYoung]
  linear_combination -2 * P * μ * k * (1 + ν) * hLame


private lemma boussinesq_zero_normal_mode {lam μ k : ℝ} {U W : ℝ → ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hk : 0 < k)
    (hU : Differentiable ℝ U) (hW : Differentiable ℝ W)
    (hDU : Differentiable ℝ (deriv U)) (hDW : Differentiable ℝ (deriv W))
    (hSol : boussinesqNormalModeSolves lam μ k 0 U W)
    (hUDecay : Tendsto U atTop (𝓝 0)) (hWDecay : Tendsto W atTop (𝓝 0))
    (hUDerivDecay : Tendsto (deriv U) atTop (𝓝 0))
    (hWDerivDecay : Tendsto (deriv W) atTop (𝓝 0)) :
    ∀ z ∈ Ici (0 : ℝ), U z = 0 ∧ W z = 0 := by
  let S (z : ℝ) := μ * (deriv U z - k * W z)
  let N (z : ℝ) := lam * k * U z + (lam + 2 * μ) * deriv W z
  let F (z : ℝ) := U z * S z + W z * N z
  let Q (z : ℝ) :=
    μ * (deriv U z - k * W z) ^ 2 + μ * (k * U z - deriv W z) ^ 2 +
      (lam + μ) * (k * U z + deriv W z) ^ 2
  have hS (z : ℝ) : HasDerivAt S (μ * (deriv (deriv U) z - k * deriv W z)) z :=
    (((hDU z).hasDerivAt).sub ((hW z).hasDerivAt.const_mul k)).const_mul μ
  have hN (z : ℝ) :
      HasDerivAt N (lam * k * deriv U z + (lam + 2 * μ) * deriv (deriv W) z) z :=
    (((hU z).hasDerivAt).const_mul (lam * k)).add (((hDW z).hasDerivAt).const_mul (lam + 2 * μ))
  have hFAll (z : ℝ) :=
    (((hU z).hasDerivAt).mul (hS z)).add (((hW z).hasDerivAt).mul (hN z))
  have hF (z : ℝ) (hz : 0 ≤ z) : HasDerivAt F (Q z) z := by
    have hDerivative := hFAll z
    have hCoeff :
        (deriv U z * S z + U z * (μ * (deriv (deriv U) z - k * deriv W z))) +
          (deriv W z * N z + W z * (lam * k * deriv U z + (lam + 2 * μ) * deriv (deriv W) z)) =
          Q z := by
      unfold S N Q
      obtain ⟨hX, hZ⟩ := hSol.1 z hz
      linear_combination U z * hX + W z * hZ
    rw [hCoeff] at hDerivative
    exact hDerivative
  have hQNonneg (z : ℝ) : 0 ≤ Q z := by unfold Q; positivity
  have hMono : MonotoneOn F (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun z _ => (hFAll z).continuousAt.continuousWithinAt)
      (fun z _ => (hFAll z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hzNonneg : 0 ≤ z := interior_subset hz
    change 0 ≤ deriv F z
    rw [(hF z hzNonneg).deriv]
    exact hQNonneg z
  have hS0 : S 0 = 0 := hSol.2.1
  have hN0 : N 0 = 0 := by simpa using hSol.2.2
  have hF0 : F 0 = 0 := by simp only [F, hS0, hN0, mul_zero, add_zero]
  have hSDecay : Tendsto S atTop (𝓝 0) := by
    simpa only [S, mul_zero, sub_zero] using
      (hUDerivDecay.sub (hWDecay.const_mul k)).const_mul μ
  have hNDecay : Tendsto N atTop (𝓝 0) := by
    simpa only [N, mul_zero, add_zero] using
      (hUDecay.const_mul (lam * k)).add (hWDerivDecay.const_mul (lam + 2 * μ))
  have hFDecay : Tendsto F atTop (𝓝 0) := by
    simpa only [F, mul_zero, add_zero] using (hUDecay.mul hSDecay).add (hWDecay.mul hNDecay)
  have hFZero (z : ℝ) (hz : 0 ≤ z) : F z = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto hFDecay
      exact (eventually_ge_atTop z).mono fun t ht => hMono (show z ∈ Ici (0 : ℝ) from hz) (hz.trans ht) ht
    · simpa only [hF0] using hMono (show (0 : ℝ) ∈ Ici (0 : ℝ) by exact mem_Ici.mpr le_rfl) hz hz
  have hQZero (z : ℝ) (hz : 0 < z) : Q z = 0 := by
    have hLocal : F =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
      (lt_mem_nhds hz).mono fun t ht => hFZero t ht.le
    rw [← (hF z hz.le).deriv, hLocal.deriv_eq, deriv_const]
  have hUZero (z : ℝ) (hz : 0 < z) : U z = 0 := by
    have hEnergy := hQZero z hz
    unfold Q at hEnergy
    have hSNonneg := mul_nonneg hμ.le (sq_nonneg (deriv U z - k * W z))
    have hDiffNonneg := mul_nonneg hμ.le (sq_nonneg (k * U z - deriv W z))
    have hSumNonneg := mul_nonneg hLamμ.le (sq_nonneg (k * U z + deriv W z))
    have hDiff : μ * (k * U z - deriv W z) ^ 2 = 0 := by linarith only [hEnergy, hSNonneg, hDiffNonneg, hSumNonneg]
    have hSum : (lam + μ) * (k * U z + deriv W z) ^ 2 = 0 := by linarith only [hEnergy, hSNonneg, hDiffNonneg, hSumNonneg]
    have hDiffZero := sq_eq_zero_iff.mp ((mul_eq_zero.mp hDiff).resolve_left hμ.ne')
    have hSumZero := sq_eq_zero_iff.mp ((mul_eq_zero.mp hSum).resolve_left hLamμ.ne')
    exact (mul_eq_zero.mp (show k * U z = 0 by linarith only [hDiffZero, hSumZero])).resolve_left hk.ne'
  have hWZero (z : ℝ) (hz : 0 < z) : W z = 0 := by
    have hLocal : U =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
      (lt_mem_nhds hz).mono fun t ht => hUZero t ht
    have hDerivZero : deriv U z = 0 := hLocal.deriv_eq.trans (deriv_const z 0)
    have hEnergy := hQZero z hz
    unfold Q at hEnergy
    have hSNonneg := mul_nonneg hμ.le (sq_nonneg (deriv U z - k * W z))
    have hDiffNonneg := mul_nonneg hμ.le (sq_nonneg (k * U z - deriv W z))
    have hSumNonneg := mul_nonneg hLamμ.le (sq_nonneg (k * U z + deriv W z))
    have hShear : μ * (deriv U z - k * W z) ^ 2 = 0 :=
      by linarith only [hEnergy, hSNonneg, hDiffNonneg, hSumNonneg]
    have hShearZero := sq_eq_zero_iff.mp ((mul_eq_zero.mp hShear).resolve_left hμ.ne')
    exact (mul_eq_zero.mp (show k * W z = 0 by linarith only [hShearZero, hDerivZero])).resolve_left hk.ne'
  have hClosed : IsClosed {z : ℝ | U z = 0 ∧ W z = 0} :=
    (isClosed_eq hU.continuous continuous_const).inter (isClosed_eq hW.continuous continuous_const)
  have hMem : closure (Ioi (0 : ℝ)) ⊆ {z : ℝ | U z = 0 ∧ W z = 0} :=
    closure_minimal (fun z hz => ⟨hUZero z hz, hWZero z hz⟩) hClosed
  rwa [closure_Ioi] at hMem

/-- The explicit mode is unique on the closed half-space among twice continuously
differentiable depth profiles whose displacements and first derivatives decay. -/
theorem boussinesq_normal_mode_unique {lam μ k P : ℝ} {U W : ℝ → ℝ}
    (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (hk : 0 < k)
    (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W)
    (hSol : boussinesqNormalModeSolves lam μ k P U W)
    (hUDecay : Tendsto U atTop (𝓝 0)) (hWDecay : Tendsto W atTop (𝓝 0))
    (hUDerivDecay : Tendsto (deriv U) atTop (𝓝 0))
    (hWDerivDecay : Tendsto (deriv W) atTop (𝓝 0)) :
    ∀ z : ℝ, 0 ≤ z →
      U z = boussinesqLongitudinalMode lam μ k P z ∧
      W z = boussinesqInwardMode lam μ k P z := by
  let U₀ := boussinesqLongitudinalMode lam μ k P
  let W₀ := boussinesqInwardMode lam μ k P
  let V := fun z => U z - U₀ z
  let Y := fun z => W z - W₀ z
  have hU₀ : ContDiff ℝ 2 U₀ := by unfold U₀ boussinesqLongitudinalMode; fun_prop
  have hW₀ : ContDiff ℝ 2 W₀ := by unfold W₀ boussinesqInwardMode; fun_prop
  have hV : ContDiff ℝ 2 V := hU.sub hU₀
  have hY : ContDiff ℝ 2 Y := hW.sub hW₀
  have hV' : deriv V = fun z => deriv U z - deriv U₀ z :=
    funext fun z => deriv_sub (hU.differentiable (by norm_num) z) (hU₀.differentiable (by norm_num) z)
  have hY' : deriv Y = fun z => deriv W z - deriv W₀ z :=
    funext fun z => deriv_sub (hW.differentiable (by norm_num) z) (hW₀.differentiable (by norm_num) z)
  have hV'' (z : ℝ) : deriv (deriv V) z = deriv (deriv U) z - deriv (deriv U₀) z := by
    rw [hV']
    exact deriv_fun_sub (hU.differentiable_deriv_two z) (hU₀.differentiable_deriv_two z)
  have hY'' (z : ℝ) : deriv (deriv Y) z = deriv (deriv W) z - deriv (deriv W₀) z := by
    rw [hY']
    exact deriv_fun_sub (hW.differentiable_deriv_two z) (hW₀.differentiable_deriv_two z)
  obtain ⟨hSol₀, hU₀Decay, hW₀Decay, _⟩ := boussinesq_normal_mode lam μ k P hμ hLamμ hk
  have hU₀DerivDecay : Tendsto (deriv U₀) atTop (𝓝 0) := by
    let a := -(P / (2 * k * (lam + μ)))
    let b := P / (2 * μ)
    have hEq : deriv U₀ = fun z => ((b - k * a) + (-k * b) * z) * exp (-k * z) := by
      funext z
      change deriv (fun z : ℝ => (a + b * z) * exp (-k * z)) z = _
      rw [deriv_exp_affine]
    rw [hEq]
    exact tendsto_exp_affine _ _ hk
  have hW₀DerivDecay : Tendsto (deriv W₀) atTop (𝓝 0) := by
    let a := P * (lam + 2 * μ) / (2 * μ * k * (lam + μ))
    let b := P / (2 * μ)
    have hEq : deriv W₀ = fun z => ((b - k * a) + (-k * b) * z) * exp (-k * z) := by
      funext z
      change deriv (fun z : ℝ => (a + b * z) * exp (-k * z)) z = _
      rw [deriv_exp_affine]
    rw [hEq]
    exact tendsto_exp_affine _ _ hk
  have hDiffSol : boussinesqNormalModeSolves lam μ k 0 V Y := by
    refine ⟨fun z hz => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hV'', hY']
      dsimp only [V]
      linear_combination (hSol.1 z hz).1 - (hSol₀.1 z hz).1
    · rw [hY'', hV']
      dsimp only [Y]
      linear_combination (hSol.1 z hz).2 - (hSol₀.1 z hz).2
    · rw [hV']
      dsimp only [Y]
      linear_combination hSol.2.1 - hSol₀.2.1
    · rw [hY']
      dsimp only [V]
      linear_combination hSol.2.2 - hSol₀.2.2
  have hDiff := boussinesq_zero_normal_mode hμ hLamμ hk
    (hV.differentiable (by norm_num)) (hY.differentiable (by norm_num))
    hV.differentiable_deriv_two hY.differentiable_deriv_two hDiffSol
    (by simpa only [V, sub_zero] using hUDecay.sub hU₀Decay)
    (by simpa only [Y, sub_zero] using hWDecay.sub hW₀Decay)
    (by simpa only [hV', sub_zero] using hUDerivDecay.sub hU₀DerivDecay)
    (by simpa only [hY', sub_zero] using hWDerivDecay.sub hW₀DerivDecay)
  intro z hz
  exact ⟨sub_eq_zero.mp (hDiff z hz).1, sub_eq_zero.mp (hDiff z hz).2⟩

end Coelestis.Elasticity
