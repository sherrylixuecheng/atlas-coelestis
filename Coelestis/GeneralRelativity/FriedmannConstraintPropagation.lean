import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# What the divergence identities do give in FLRW: constraint propagation (GR-29)

GR-29 shows that conservation of stress-energy and the contracted Bianchi identity do not imply
Einstein's equations. In an FLRW metric with curvature `k`, write
`E = G₀₀ - κ ρ` and `P = G_{ii}/g_{ii} - κ p` for the two defects. The two divergence identities
are equivalent to `E' = -3 (a'/a)(E + P)`. Hence

* the spatial equation `P = 0` and conservation leave exactly `E = C / a³`;
* adding the constraint `E = 0` at one time gives all Einstein equations;
* the constraint `E = 0` on an interval with `a' ≠ 0` and conservation give `P = 0`.

Setting: real functions of time with `a ≠ 0`. The values `G₀₀ = 3(a'² + k)/a²` and
`G_{ii}/g_{ii} = -(2 a a'' + a'² + k)/a²` are used as definitions and are not derived here.
Proof sketch: differentiate `E`, then `a³ E`.
Catalogue id: GR-29. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set

namespace Coelestis.GeneralRelativity

/-- Defect of the time-time equation, `G₀₀ - κ ρ`. -/
noncomputable def energyDefect (κ k : ℝ) (a a₁ ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * (a₁ t ^ 2 + k) / a t ^ 2 - κ * ρ t

/-- Defect of the spatial equation, `G_{ii}/g_{ii} - κ p`. -/
noncomputable def pressureDefect (κ k : ℝ) (a a₁ a₂ p : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(2 * a t * a₂ t + a₁ t ^ 2 + k) / a t ^ 2 - κ * p t

/-- Conservation of stress-energy turns the Bianchi identity into an equation for the defects. -/
theorem energyDefect_hasDerivAt {κ k : ℝ} {a a₁ a₂ ρ ρ₁ p : ℝ → ℝ} {t : ℝ}
    (hScale : a t ≠ 0) (ha : HasDerivAt a (a₁ t) t) (ha₁ : HasDerivAt a₁ (a₂ t) t)
    (hρ : HasDerivAt ρ (ρ₁ t) t)
    (hConservation : ρ₁ t = -3 * (a₁ t / a t) * (ρ t + p t)) :
    HasDerivAt (energyDefect κ k a a₁ ρ)
      (-3 * (a₁ t / a t) * (energyDefect κ k a a₁ ρ t + pressureDefect κ k a a₁ a₂ p t)) t := by
  have hSquare : HasDerivAt (fun s => a s ^ 2) (2 * a t * a₁ t) t :=
    (ha.fun_pow 2).congr_deriv (by norm_num)
  have hSpeed : HasDerivAt (fun s => a₁ s ^ 2) (2 * a₁ t * a₂ t) t :=
    (ha₁.fun_pow 2).congr_deriv (by norm_num)
  have hTop : HasDerivAt (fun s => 3 * (a₁ s ^ 2 + k)) (3 * (2 * a₁ t * a₂ t)) t :=
    (hSpeed.add_const k).const_mul 3
  have h : HasDerivAt (energyDefect κ k a a₁ ρ) _ t :=
    (hTop.fun_div hSquare (pow_ne_zero 2 hScale)).fun_sub (hρ.const_mul κ)
  refine h.congr_deriv ?_
  unfold energyDefect pressureDefect
  rw [hConservation]
  field_simp
  ring

/-- If the spatial equation holds, `a³ (G₀₀ - κ ρ)` is constant. -/
theorem scaled_energyDefect_constant {κ k t₀ t₁ : ℝ} {a a₁ a₂ ρ ρ₁ p : ℝ → ℝ}
    (hScale : ∀ t ∈ Icc t₀ t₁, a t ≠ 0)
    (ha : ∀ t ∈ Icc t₀ t₁, HasDerivAt a (a₁ t) t)
    (ha₁ : ∀ t ∈ Icc t₀ t₁, HasDerivAt a₁ (a₂ t) t)
    (hρ : ∀ t ∈ Icc t₀ t₁, HasDerivAt ρ (ρ₁ t) t)
    (hConservation : ∀ t ∈ Icc t₀ t₁, ρ₁ t = -3 * (a₁ t / a t) * (ρ t + p t))
    (hSpatial : ∀ t ∈ Icc t₀ t₁, pressureDefect κ k a a₁ a₂ p t = 0) :
    ∀ t ∈ Icc t₀ t₁,
      a t ^ 3 * energyDefect κ k a a₁ ρ t = a t₀ ^ 3 * energyDefect κ k a a₁ ρ t₀ := by
  have hDeriv (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
      HasDerivAt (fun s => a s ^ 3 * energyDefect κ k a a₁ ρ s) 0 t := by
    have hCube : HasDerivAt (fun s => a s ^ 3) (3 * a t ^ 2 * a₁ t) t :=
      ((ha t ht).fun_pow 3).congr_deriv (by norm_num)
    have hE := energyDefect_hasDerivAt (κ := κ) (k := k) (hScale t ht) (ha t ht) (ha₁ t ht)
      (hρ t ht) (hConservation t ht)
    refine (hCube.fun_mul hE).congr_deriv ?_
    rw [hSpatial t ht]
    have hNonzero := hScale t ht
    field_simp
    ring
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hDeriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)

/-- The spatial equation, conservation and the constraint at one time give the constraint
at every later time. -/
theorem energyDefect_zero_of_initial {κ k t₀ t₁ : ℝ} {a a₁ a₂ ρ ρ₁ p : ℝ → ℝ}
    (hScale : ∀ t ∈ Icc t₀ t₁, a t ≠ 0)
    (ha : ∀ t ∈ Icc t₀ t₁, HasDerivAt a (a₁ t) t)
    (ha₁ : ∀ t ∈ Icc t₀ t₁, HasDerivAt a₁ (a₂ t) t)
    (hρ : ∀ t ∈ Icc t₀ t₁, HasDerivAt ρ (ρ₁ t) t)
    (hConservation : ∀ t ∈ Icc t₀ t₁, ρ₁ t = -3 * (a₁ t / a t) * (ρ t + p t))
    (hSpatial : ∀ t ∈ Icc t₀ t₁, pressureDefect κ k a a₁ a₂ p t = 0)
    (hInitial : energyDefect κ k a a₁ ρ t₀ = 0) :
    ∀ t ∈ Icc t₀ t₁, energyDefect κ k a a₁ ρ t = 0 := by
  intro t ht
  have h := scaled_energyDefect_constant hScale ha ha₁ hρ hConservation hSpatial t ht
  rw [hInitial, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 (hScale t ht))

/-- The constraint near a time with `a' ≠ 0` and conservation give the spatial equation there. -/
theorem pressureDefect_zero_of_constraint {κ k : ℝ} {a a₁ a₂ ρ ρ₁ p : ℝ → ℝ} {t : ℝ}
    (hScale : a t ≠ 0) (hMoving : a₁ t ≠ 0)
    (ha : HasDerivAt a (a₁ t) t) (ha₁ : HasDerivAt a₁ (a₂ t) t) (hρ : HasDerivAt ρ (ρ₁ t) t)
    (hConservation : ρ₁ t = -3 * (a₁ t / a t) * (ρ t + p t))
    (hConstraint : ∀ᶠ s in nhds t, energyDefect κ k a a₁ ρ s = 0) :
    pressureDefect κ k a a₁ a₂ p t = 0 := by
  have h := energyDefect_hasDerivAt (κ := κ) (k := k) hScale ha ha₁ hρ hConservation
  have hZero : HasDerivAt (energyDefect κ k a a₁ ρ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hConstraint
  have hEq := h.unique hZero
  rw [hConstraint.self_of_nhds, zero_add] at hEq
  exact (mul_eq_zero.mp hEq).resolve_left
    (mul_ne_zero (by norm_num) (div_ne_zero hMoving hScale))

end Coelestis.GeneralRelativity
