import Coelestis.AMOPhysics.GPPositiveStationaryMinimum
import Coelestis.AMOPhysics.GPHarmonicLinearGround
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic

/-!
# AM-47 · What the sign condition on the competitor does

`gp_positive_stationary_minimal_unique` compares a positive stationary profile `u` of the
one-dimensional repulsive Gross–Pitaevskii functional with a competitor `v ≥ 0` of equal mass.

* `gp_stationary_minimal_unique_up_to_sign`: without `v ≥ 0` the energy excess is still
  nonnegative, and it vanishes only for `v = u` or `v = −u`.
* `gp_sign_flip_equal_energy`: `v = −u` does occur with zero excess, so the conclusion `v = u`
  needs the sign condition. The witness is the normalized Gaussian in a compensated trap, for
  every coupling `g`.

Assumptions: those of the original theorem (a differentiable logarithmic derivative `w`, equal
masses, integrability and vanishing boundary terms).

Proof sketch: zero excess forces `∫ (v² − u²)² = 0`, hence `v² = u²` by continuity; since `u` has
no zero on the connected line the sign of `v/u` is constant.

Catalogue id: AM-47. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Coelestis.AMOPhysics

/-- Minimality, and uniqueness up to a global sign, without a sign condition on `v`. -/
theorem gp_stationary_minimal_unique_up_to_sign
    (u du v dv w dw V : ℝ → ℝ) (g μ : ℝ) (hg : 0 < g) (huPos : ∀ x, 0 < u x)
    (hLog : ∀ x, du x = w x * u x)
    (hRic : ∀ x, dw x = V x + g * u x ^ 2 - μ - w x ^ 2)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hw : ∀ x, HasDerivAt w (dw x) x)
    (he : Integrable (fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)))
    (hm : Integrable (fun x => v x ^ 2 - u x ^ 2))
    (hmass : (∫ x, v x ^ 2 - u x ^ 2) = 0)
    (hk : Integrable (fun x => (dv x - w x * v x) ^ 2))
    (hp : Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2))
    (hLeft : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atBot (𝓝 0))
    (hRight : Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atTop (𝓝 0)) :
    0 ≤ (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) ∧
      ((∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) = 0 → v = u ∨ v = -u) := by
  have hGap : (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
      gpRepulsiveDensity (V x) g (u x) (du x)) = (∫ x, (dv x - w x * v x) ^ 2) +
      ∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2 :=
    gp_positive_stationary_gap u du v dv w dw V g μ hLog hRic hu hv hw
      he hm hmass hk hp hLeft hRight
  have hKinetic : 0 ≤ ∫ x, (dv x - w x * v x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hDensity : ∀ x, 0 ≤ g / 2 * (v x ^ 2 - u x ^ 2) ^ 2 := fun x => by positivity
  have hPotential : 0 ≤ ∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2 := integral_nonneg hDensity
  refine ⟨by rw [hGap]; exact add_nonneg hKinetic hPotential, fun hE => ?_⟩
  rw [hGap] at hE
  have hZero : (∫ x, g / 2 * (v x ^ 2 - u x ^ 2) ^ 2) = 0 := by linarith
  have huCont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hvCont : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hAE := (integral_eq_zero_iff_of_nonneg hDensity hp).mp hZero
  have hSqAE : (fun x => v x ^ 2) =ᵐ[volume] fun x => u x ^ 2 := by
    filter_upwards [hAE] with x hx
    have hSq := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left
      (div_ne_zero hg.ne' (by norm_num)))
    exact sub_eq_zero.mp hSq
  have hSq : (fun x => v x ^ 2) = fun x => u x ^ 2 :=
    (Continuous.ae_eq_iff_eq volume (hvCont.pow 2) (huCont.pow 2)).mp hSqAE
  have hSigns := isPreconnected_univ.eq_or_eq_neg_of_sq_eq hvCont.continuousOn
    huCont.continuousOn (fun x _ => congrFun hSq x) (fun {x} _ => (huPos x).ne')
  rcases hSigns with hSame | hOpposite
  · exact Or.inl (funext fun x => hSame (Set.mem_univ x))
  · exact Or.inr (funext fun x => hOpposite (Set.mem_univ x))

/-- Counterexample to `v = u` when `v ≥ 0` is dropped: every other hypothesis holds, the energy
excess is zero and `v ≠ u`. -/
theorem gp_sign_flip_equal_energy (g : ℝ) :
    ∃ (u du v dv w dw V : ℝ → ℝ) (μ : ℝ),
      (∀ x, 0 < u x) ∧ (∀ x, du x = w x * u x) ∧
      (∀ x, dw x = V x + g * u x ^ 2 - μ - w x ^ 2) ∧
      (∀ x, HasDerivAt u (du x) x) ∧ (∀ x, HasDerivAt v (dv x) x) ∧
      (∀ x, HasDerivAt w (dw x) x) ∧
      Integrable (fun x => gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) ∧
      Integrable (fun x => v x ^ 2 - u x ^ 2) ∧ (∫ x, v x ^ 2 - u x ^ 2) = 0 ∧
      Integrable (fun x => (dv x - w x * v x) ^ 2) ∧
      Integrable (fun x => g / 2 * (v x ^ 2 - u x ^ 2) ^ 2) ∧
      Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atBot (𝓝 0) ∧
      Tendsto (fun x => w x * (v x ^ 2 - u x ^ 2)) atTop (𝓝 0) ∧
      (∫ x, u x ^ 2) = 1 ∧
      (∫ x, gpRepulsiveDensity (V x) g (v x) (dv x) -
        gpRepulsiveDensity (V x) g (u x) (du x)) = 0 ∧ v ≠ u := by
  obtain ⟨hPos, hDeriv, _, _, _, _, hNorm, _⟩ := gp_linear_trap_gaussian_minimizer
  generalize gpLinearTrapGaussian = u at hPos hDeriv hNorm
  have hEnergy : ∀ x, gpRepulsiveDensity (x ^ 2 - g * u x ^ 2) g (-u x) (-(-x * u x)) -
      gpRepulsiveDensity (x ^ 2 - g * u x ^ 2) g (u x) (-x * u x) = 0 := by
    intro x
    unfold gpRepulsiveDensity
    ring
  have hMass : ∀ x, (-u x) ^ 2 - u x ^ 2 = 0 := fun x => by ring
  have hKinetic : ∀ x, -(-x * u x) - -x * -u x = 0 := fun x => by ring
  refine ⟨u, fun x => -x * u x, fun x => -u x, fun x => -(-x * u x), fun x => -x, fun _ => -1,
    fun x => x ^ 2 - g * u x ^ 2, 1, hPos, fun _ => rfl, ?_, hDeriv,
    fun x => (hDeriv x).fun_neg, fun x => (hasDerivAt_id' x).fun_neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hNorm, ?_, ?_⟩
  · intro x
    ring
  · simp only [hEnergy]
    simp
  · simp only [hMass]
    simp
  · simp only [hMass]
    simp
  · simp only [hKinetic]
    simp
  · simp only [hMass]
    simp
  · simp only [hMass]
    simp
  · simp only [hMass]
    simp
  · simp only [hEnergy]
    simp
  · intro h
    have hAt := congrFun h 0
    have hPosAt := hPos 0
    simp only at hAt
    linarith

end Coelestis.AMOPhysics
