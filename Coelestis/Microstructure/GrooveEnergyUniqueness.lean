import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# MK-22 · Energy uniqueness for the linear half-line groove

For a difference of two profiles, the root slope and root flux are both
zero. With integrable derivative products and vanishing boundary terms,
two integrations by parts give the nonnegative fourth-order quadratic
form. This yields uniqueness in the class with differentiable squared
energy, valid differentiation under the spatial integral, and vanishing
initial squared energy. Construction of a profile is separate.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Filter MeasureTheory Set
open scoped Topology

/-- The half-line biharmonic quadratic form equals the integral of squared curvature
under homogeneous root slope and flux and vanishing far-field boundary terms. -/
theorem groove_biharmonic_energy
    (u u₁ u₂ u₃ u₄ : ℝ → ℝ)
    (hd : ∀ x ≥ 0, HasDerivAt u (u₁ x) x ∧ HasDerivAt u₁ (u₂ x) x ∧
      HasDerivAt u₂ (u₃ x) x ∧ HasDerivAt u₃ (u₄ x) x)
    (hroot₁ : u₁ 0 = 0) (hroot₃ : u₃ 0 = 0)
    (hi₀ : IntegrableOn (u * u₄) (Ioi 0))
    (hi₁ : IntegrableOn (u₁ * u₃) (Ioi 0))
    (hi₂ : IntegrableOn (u₂ * u₂) (Ioi 0))
    (hfar₀ : Tendsto (u * u₃) atTop (𝓝 0))
    (hfar₁ : Tendsto (u₁ * u₂) atTop (𝓝 0)) :
    (∫ x in Ioi 0, u x * u₄ x) = ∫ x in Ioi 0, (u₂ x) ^ 2 := by
  have hzero₀ : Tendsto (u * u₃) (𝓝[>] 0) (𝓝 0) := by
    have h := ((hd 0 le_rfl).1.mul (hd 0 le_rfl).2.2.2).continuousAt.continuousWithinAt
      (s := Ioi 0)
    simpa [hroot₃] using h.tendsto
  have hzero₁ : Tendsto (u₁ * u₂) (𝓝[>] 0) (𝓝 0) := by
    have h := ((hd 0 le_rfl).2.1.mul (hd 0 le_rfl).2.2.1).continuousAt.continuousWithinAt
      (s := Ioi 0)
    simpa [hroot₁] using h.tendsto
  have h₀ := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (fun x hx => (hd x (le_of_lt hx)).1) (fun x hx => (hd x (le_of_lt hx)).2.2.2)
    hi₀ hi₁ hzero₀ hfar₀
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (fun x hx => (hd x (le_of_lt hx)).2.1) (fun x hx => (hd x (le_of_lt hx)).2.2.1)
    hi₁ hi₂ hzero₁ hfar₁
  rw [h₀, h₁]
  simp [pow_two]

/-- A homogeneous groove has zero squared energy at all positive times.
The derivative hypothesis states the interchange of time derivative and
space integral using the equation `u_t = -B uₓₓₓₓ`. -/
theorem groove_homogeneous_unique
    (B : ℝ) (hB : 0 ≤ B) (u u₁ u₂ u₃ u₄ : ℝ → ℝ → ℝ)
    (hd : ∀ t > 0, ∀ x ≥ 0, HasDerivAt (u t) (u₁ t x) x ∧
      HasDerivAt (u₁ t) (u₂ t x) x ∧ HasDerivAt (u₂ t) (u₃ t x) x ∧
      HasDerivAt (u₃ t) (u₄ t x) x)
    (hroot : ∀ t > 0, u₁ t 0 = 0 ∧ u₃ t 0 = 0)
    (hi : ∀ t > 0, IntegrableOn (u t * u₄ t) (Ioi 0) ∧
      IntegrableOn (u₁ t * u₃ t) (Ioi 0) ∧ IntegrableOn (u₂ t * u₂ t) (Ioi 0))
    (hfar : ∀ t > 0, Tendsto (u t * u₃ t) atTop (𝓝 0) ∧
      Tendsto (u₁ t * u₂ t) atTop (𝓝 0))
    (hL2 : ∀ t > 0, IntegrableOn (fun x => u t x ^ 2) (Ioi 0))
    (hEnergy : ∀ t > 0, HasDerivAt (fun s => ∫ x in Ioi 0, u s x ^ 2)
      (-2 * B * ∫ x in Ioi 0, u t x * u₄ t x) t)
    (hInitial : Tendsto (fun t => ∫ x in Ioi 0, u t x ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ∀ t > 0, ∀ x > 0, u t x = 0 := by
  let E := fun t => ∫ x in Ioi (0 : ℝ), u t x ^ 2
  have hmono : AntitoneOn E (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro t ht
      exact (hEnergy t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hEnergy t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hEnergy t ht').deriv]
      rw [groove_biharmonic_energy (u t) (u₁ t) (u₂ t) (u₃ t) (u₄ t)
        (hd t ht') (hroot t ht').1 (hroot t ht').2
        (hi t ht').1 (hi t ht').2.1 (hi t ht').2.2 (hfar t ht').1 (hfar t ht').2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (integral_nonneg fun x => sq_nonneg (u₂ t x))
  intro t ht x hx
  have hzero : E t = 0 := by
    apply le_antisymm _ (integral_nonneg fun x => sq_nonneg (u t x))
    apply ge_of_tendsto hInitial
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t :=
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    filter_upwards [show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin, hlt]
      with s hs hst
    exact hmono hs ht hst.le
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u t x)) (hL2 t ht)).mp hzero
  have hu : ContinuousOn (u t) (Ioi 0) := fun y hy => (hd t ht y (le_of_lt hy)).1.continuousAt.continuousWithinAt
  exact sq_eq_zero_iff.mp (Measure.eqOn_open_of_ae_eq hae isOpen_Ioi (hu.pow 2) continuousOn_const hx)

end Coelestis.Microstructure
