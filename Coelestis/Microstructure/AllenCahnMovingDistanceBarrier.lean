import Coelestis.Microstructure.AllenCahnRadialTrapping
import ForMathlib.Analysis.LaplacianCalculus

/-!
# MK-14 · Allen–Cahn barriers from smooth moving distances

The scalar spatial chain rule gives the Laplacian of a standing wave composed
with a smooth distance. Together with the time derivative, this realizes the
jets in the standing-wave residual. On a supplied region where the distance
satisfies the eikonal condition and its heat residual has absolute bound
`M`, shifting the distance by `±(η + M t)` gives actual differential sub-
and supersolution inequalities. The distance, its regularity and the heat
residual bound are inputs. This covers the local differential barrier step.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Classical diffusive Allen–Cahn residual, evaluated using the actual time and spatial
derivatives of the supplied field. -/
noncomputable def allenCahnProfileResidual (ε : ℝ) (u : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  deriv (fun t ↦ u (t, p.2)) p.1 - (Δ (fun x ↦ u (p.1, x))) p.2 +
    (u p ^ 3 - u p) / ε ^ 2

/-- The spatial Laplacian chain rule for a real scalar composition. -/
theorem allenCahn_laplacian_comp_scalar (g : ℝ → ℝ) (f : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ g z)
    (hg' : DifferentiableAt ℝ (deriv g) (f x)) :
    (Δ (fun y ↦ g (f y))) x = deriv (deriv g) (f x) * ‖gradient f x‖ ^ 2 +
      deriv g (f x) * (Δ f) x := by
  have hNear := hf.continuousAt.tendsto.eventually hg
  have hFDeriv : fderiv ℝ (fun y ↦ g (f y)) =ᶠ[𝓝 x]
      (fun y ↦ deriv g (f y) • fderiv ℝ f y) := by
    filter_upwards [ForMathlib.eventually_differentiableAt hf, hNear] with y hy hgy
    exact (hgy.hasDerivAt.comp_hasFDerivAt y hy.hasFDerivAt).fderiv
  have hScalar : HasFDerivAt (fun y ↦ deriv g (f y))
      (deriv (deriv g) (f x) • fderiv ℝ f x) x :=
    hg'.hasDerivAt.comp_hasFDerivAt x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hSecond := hScalar.smul (ForMathlib.hasFDerivAt_fderiv hf)
  change HasFDerivAt (fun y ↦ deriv g (f y) • fderiv ℝ f y) _ x at hSecond
  rw [ForMathlib.laplacian_eq_sum_fderiv_fderiv, hFDeriv.fderiv_eq, hSecond.fderiv,
    ForMathlib.laplacian_eq_sum_fderiv_fderiv, ← real_inner_self_eq_norm_sq,
    ← ForMathlib.sum_fderiv_mul_fderiv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The standing-wave residual with all jets computed from the distance function. -/
theorem allenCahn_distance_profile_residual (ε : ℝ) (d : ℝ × E → ℝ) (t : ℝ) (x : E)
    (hε : 0 < ε) (hTime : DifferentiableAt ℝ (fun s ↦ d (s, x)) t)
    (hSpace : ContDiffAt ℝ 2 (fun y ↦ d (t, y)) x) :
    allenCahnProfileResidual ε (fun p ↦ allenCahnWave ε (d p)) (t, x) =
      deriv (allenCahnWave ε) (d (t, x)) *
        (deriv (fun s ↦ d (s, x)) t - (Δ (fun y ↦ d (t, y))) x) +
      deriv (deriv (allenCahnWave ε)) (d (t, x)) *
        (1 - ‖gradient (fun y ↦ d (t, y)) x‖ ^ 2) := by
  have hWave := ac_wave_regular ε
  have hDt : deriv (fun s ↦ allenCahnWave ε (d (s, x))) t =
      deriv (allenCahnWave ε) (d (t, x)) * deriv (fun s ↦ d (s, x)) t :=
    ((hWave.1 _).hasDerivAt.comp t hTime.hasDerivAt).deriv
  have hLap := allenCahn_laplacian_comp_scalar (allenCahnWave ε) (fun y ↦ d (t, y)) x
    hSpace (Filter.Eventually.of_forall hWave.1) (hWave.2 _)
  unfold allenCahnProfileResidual
  rw [hDt, hLap]
  exact allenCahn_distance_residual hε

/-- On a smooth eikonal region, linear shifts at speed dominating the heat residual of
the distance give actual lower and upper standing-wave barriers. -/
theorem allenCahn_moving_distance_barriers (ε η M : ℝ) (d : ℝ × E → ℝ)
    (Q : Set (ℝ × E)) (hε : 0 < ε)
    (hTime : ∀ p ∈ Q, DifferentiableAt ℝ (fun s ↦ d (s, p.2)) p.1)
    (hSpace : ∀ p ∈ Q, ContDiffAt ℝ 2 (fun y ↦ d (p.1, y)) p.2)
    (hEikonal : ∀ p ∈ Q, ‖gradient (fun y ↦ d (p.1, y)) p.2‖ ^ 2 = 1)
    (hError : ∀ p ∈ Q, |deriv (fun s ↦ d (s, p.2)) p.1 -
      (Δ (fun y ↦ d (p.1, y))) p.2| ≤ M) :
    ∀ p ∈ Q,
      allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (d q - (η + M * q.1))) p ≤ 0 ∧
      0 ≤ allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (d q + (η + M * q.1))) p := by
  rintro ⟨t, x⟩ hp
  have hSpeed (s : ℝ) :
      HasDerivAt (fun τ : ℝ ↦ s * (η + M * τ)) (s * M) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul M).const_add η).const_mul s
  have hShift (s : ℝ) :
      allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (d q + s * (η + M * q.1))) (t, x) =
        deriv (allenCahnWave ε) (d (t, x) + s * (η + M * t)) *
          (deriv (fun τ ↦ d (τ, x)) t - (Δ (fun y ↦ d (t, y))) x + s * M) := by
    have hSpaceShift : ContDiffAt ℝ 2 (fun y ↦ d (t, y) + s * (η + M * t)) x :=
      (hSpace (t, x) hp).add contDiffAt_const
    have hTimeShift : HasDerivAt (fun τ ↦ d (τ, x) + s * (η + M * τ))
        (deriv (fun τ ↦ d (τ, x)) t + s * M) t :=
      (hTime (t, x) hp).hasDerivAt.add (hSpeed s)
    have hLap : (Δ (fun y ↦ d (t, y) + s * (η + M * t))) x = (Δ (fun y ↦ d (t, y))) x := by
      have hConst : ContDiffAt ℝ 2 (fun _ : E ↦ s * (η + M * t)) x := contDiffAt_const
      have hAdd := (hSpace (t, x) hp).laplacian_add hConst
      change (Δ (fun y ↦ d (t, y) + s * (η + M * t))) x =
        (Δ (fun y ↦ d (t, y))) x + (Δ (fun _ : E ↦ s * (η + M * t))) x at hAdd
      simpa only [laplacian_const, Pi.zero_apply, add_zero] using hAdd
    have hGrad : gradient (fun y ↦ d (t, y) + s * (η + M * t)) x =
        gradient (fun y ↦ d (t, y)) x := by simp [gradient, fderiv_add_const]
    have hRes := allenCahn_distance_profile_residual ε
      (fun q ↦ d q + s * (η + M * q.1)) t x hε hTimeShift.differentiableAt hSpaceShift
    dsimp only at hRes
    have hNorm : ‖gradient (fun y ↦ d (t, y)) x‖ ^ 2 = 1 := hEikonal (t, x) hp
    rw [hTimeShift.deriv, hLap, hGrad, hNorm, sub_self, mul_zero, add_zero] at hRes
    rw [hRes]
    ring
  have hBound := abs_le.mp (hError (t, x) hp)
  constructor
  · have hNonpos : deriv (fun τ ↦ d (τ, x)) t - (Δ (fun y ↦ d (t, y))) x + (-1 : ℝ) * M ≤ 0 := by
      linarith only [hBound.2]
    have hLower := mul_nonpos_of_nonneg_of_nonpos
      (allenCahnWave_deriv_pos hε (d (t, x) + (-1 : ℝ) * (η + M * t))).le hNonpos
    rw [← hShift (-1)] at hLower
    simpa only [neg_one_mul, sub_eq_add_neg] using hLower
  · rw [show (fun q : ℝ × E ↦ allenCahnWave ε (d q + (η + M * q.1))) =
        (fun q ↦ allenCahnWave ε (d q + (1 : ℝ) * (η + M * q.1))) by simp only [one_mul], hShift 1]
    exact mul_nonneg (allenCahnWave_deriv_pos hε _).le (by linarith only [hBound.1])

end Coelestis.Microstructure
