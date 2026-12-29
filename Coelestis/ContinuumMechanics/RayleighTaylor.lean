import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Coelestis.ContinuumMechanics.KelvinHelmholtz

set_option autoImplicit false

open Filter
open scoped Topology

/-!
# Rayleigh–Taylor normal modes (FL-18)

For two inviscid incompressible fluids in unbounded half-spaces with no surface
tension, use a planar interface mode with real growth exponent σ, horizontal
wavenumber k > 0, and unit displacement amplitude. The decaying harmonic velocity
potentials below and above the interface have normal derivatives k a and -k b.
The kinematic conditions identify each with σ. Linear Bernoulli with downward
gravity g gives continuity of ρ(σ φ + g) at the displaced interface.
Eliminating the two potential amplitudes gives the squared growth rate.
The modal conditions are supplied explicitly.
-/

namespace Coelestis.ContinuumMechanics

/-- The kinematic and dynamic interface equations give the Atwood growth rate. -/
theorem rayleigh_taylor_growth_sq_iff {ρl ρu g k σ : ℝ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k) :
    (∃ a b : ℝ, k * a = σ ∧ -k * b = σ ∧
      ρl * (σ * a + g) = ρu * (σ * b + g)) ↔
    σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k := by
  have hsum : ρu + ρl ≠ 0 := ne_of_gt (add_pos hu hl)
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    have hka := congrArg (fun z : ℝ ↦ σ * z) ha
    have hkb := congrArg (fun z : ℝ ↦ σ * z) hb
    have hkp := congrArg (fun z : ℝ ↦ k * z) hp
    field_simp
    linear_combination hkp - ρl * hka - ρu * hkb
  · intro h
    refine ⟨σ / k, -σ / k, by field_simp [hk.ne'], by field_simp [hk.ne'], ?_⟩
    field_simp
    field_simp at h
    linear_combination h


-- ==== appended: R-FL18-19-24 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Normal-mode derivation of the interface equations (FL-18.2)

Two fluids at rest in unbounded half-spaces, the lower one in `z < 0`, with downward
gravity `g` and no surface tension. A normal mode with horizontal wavenumber `k > 0`
and real growth exponent `σ` has perturbation potentials `f(z) · exp(i k x + σ t)`
and interface displacement `exp(i k x + σ t)`. Laplace's equation in the open
half-spaces, boundedness away from the interface, the linearized kinematic condition
`∂_z φ = ∂_t η` and continuity of the linearized pressure `-ρ (∂_t φ + g η)` at
`z = 0` give the modal equations of `rayleigh_taylor_growth_sq_iff`, and hence the
squared growth rate. The derivation is the shared normal-mode lemma
`interface_normal_mode_matching` (FL-19.3) with both stream velocities zero.
Written by Claude Opus 5.5 medium.
-/

/-- Rayleigh–Taylor growth rate derived from linearized potential flow: every bounded
normal mode with real growth exponent `σ` has `σ² = (ρu - ρl)/(ρu + ρl) · g k`. -/
theorem rayleigh_taylor_normal_mode_growth {ρl ρu g k σ : ℝ}
    {φl φu : ℝ → ℝ → ℝ → ℂ} {η : ℝ → ℝ → ℂ} {fl fl' fl'' fu fu' fu'' : ℝ → ℂ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k)
    (hη : ∀ x t, η x t = Complex.exp (Complex.I * k * x + σ * t))
    (hφl : ∀ x z t, φl x z t = fl z * η x t)
    (hφu : ∀ x z t, φu x z t = fu z * η x t)
    (hfl : ∀ z ≤ 0, HasDerivAt fl (fl' z) z) (hfl' : ∀ z ≤ 0, HasDerivAt fl' (fl'' z) z)
    (hfu : ∀ z ≥ 0, HasDerivAt fu (fu' z) z) (hfu' : ∀ z ≥ 0, HasDerivAt fu' (fu'' z) z)
    (hlapl : ∀ x z t, z < 0 →
      deriv (fun y => deriv (fun y' => φl y' z t) y) x +
        deriv (fun w => deriv (fun w' => φl x w' t) w) z = 0)
    (hlapu : ∀ x z t, 0 < z →
      deriv (fun y => deriv (fun y' => φu y' z t) y) x +
        deriv (fun w => deriv (fun w' => φu x w' t) w) z = 0)
    (hbddl : ∀ x t, ∃ C, ∀ z ≤ 0, ‖φl x z t‖ ≤ C)
    (hbddu : ∀ x t, ∃ C, ∀ z ≥ 0, ‖φu x z t‖ ≤ C)
    (hkinl : ∀ x t, deriv (fun w => φl x w t) 0 = deriv (fun s => η x s) t)
    (hkinu : ∀ x t, deriv (fun w => φu x w t) 0 = deriv (fun s => η x s) t)
    (hbern : ∀ x t,
      (ρl : ℂ) * (deriv (fun s => φl x 0 s) t + g * η x t) =
      (ρu : ℂ) * (deriv (fun s => φu x 0 s) t + g * η x t)) :
    σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k := by
  obtain ⟨a, b, -, -, ha, hb, hp⟩ := interface_normal_mode_matching (lam := (σ : ℂ))
    (Ul := 0) (Uu := 0) (ρl := ρl) (ρu := ρu) (g := g) hk hη hφl hφu
    hfl hfl' hfu hfu' hlapl hlapu hbddl hbddu
    (fun x t => by simpa using hkinl x t) (fun x t => by simpa using hkinu x t)
    (fun x t => by simpa using hbern x t)
  simp only [mul_zero, Complex.ofReal_zero, mul_zero, add_zero] at ha hb hp
  have hC : ((σ ^ 2 * (ρu + ρl) : ℝ) : ℂ) = (((ρu - ρl) * g * k : ℝ) : ℂ) := by
    push_cast
    linear_combination (k : ℂ) * hp - (ρl : ℂ) * (σ : ℂ) * ha - (ρu : ℂ) * (σ : ℂ) * hb
  have hR : σ ^ 2 * (ρu + ρl) = (ρu - ρl) * g * k := by exact_mod_cast hC
  have hsum : ρu + ρl ≠ 0 := ne_of_gt (add_pos hu hl)
  field_simp
  linear_combination hR

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## FL-18.2: the interface equations from the linearized potential-flow normal mode

Coordinates (x, z), with z vertical; the lower fluid (density ρl) fills z < 0 and the
upper fluid (density ρu) fills z > 0, and gravity g points down. The interface is
η = e^{σt} cos(kx). The perturbation potentials are A e^{kz} η below and B e^{−kz} η above.
They are harmonic and decay away from the interface. The linearized kinematic condition
∂zφ = ∂tη at z = 0 and the linearized Bernoulli condition, continuity of the pressure
−ρ(∂tφ + g η) at z = 0, are imposed for all x and t. They hold for some amplitudes
exactly when σ² = (ρu − ρl)/(ρu + ρl) g k. -/

/-- Interface displacement e^{σt} cos(kx) of the Rayleigh–Taylor normal mode. -/
noncomputable def rtInterface (k σ x t : ℝ) : ℝ := Real.exp (σ * t) * Real.cos (k * x)

/-- Perturbation potential A e^{kz} η of the lower fluid (z < 0). -/
noncomputable def rtLowerPotential (A k σ x z t : ℝ) : ℝ :=
  A * Real.exp (k * z) * rtInterface k σ x t

/-- Perturbation potential B e^{−kz} η of the upper fluid (z > 0). -/
noncomputable def rtUpperPotential (B k σ x z t : ℝ) : ℝ :=
  B * Real.exp (-(k * z)) * rtInterface k σ x t

/-- Rayleigh–Taylor normal mode: harmonic decaying potentials. The linearized kinematic
and pressure conditions at the interface hold for some amplitudes iff the Atwood
growth law σ² = (ρu − ρl)/(ρu + ρl) g k holds. -/
theorem rayleigh_taylor_normal_mode {ρl ρu g k σ : ℝ}
    (hl : 0 < ρl) (hu : 0 < ρu) (hk : 0 < k) :
    (∀ A x z t, deriv (deriv (fun x' => rtLowerPotential A k σ x' z t)) x +
        deriv (deriv (fun z' => rtLowerPotential A k σ x z' t)) z = 0) ∧
    (∀ B x z t, deriv (deriv (fun x' => rtUpperPotential B k σ x' z t)) x +
        deriv (deriv (fun z' => rtUpperPotential B k σ x z' t)) z = 0) ∧
    (∀ A x t, Tendsto (fun z => rtLowerPotential A k σ x z t) atBot (𝓝 0)) ∧
    (∀ B x t, Tendsto (fun z => rtUpperPotential B k σ x z t) atTop (𝓝 0)) ∧
    ((∃ A B : ℝ,
      (∀ x t, deriv (fun z => rtLowerPotential A k σ x z t) 0 =
        deriv (fun t' => rtInterface k σ x t') t) ∧
      (∀ x t, deriv (fun z => rtUpperPotential B k σ x z t) 0 =
        deriv (fun t' => rtInterface k σ x t') t) ∧
      (∀ x t, ρl * (deriv (fun t' => rtLowerPotential A k σ x 0 t') t + g * rtInterface k σ x t) =
        ρu * (deriv (fun t' => rtUpperPotential B k σ x 0 t') t + g * rtInterface k σ x t))) ↔
      σ ^ 2 = (ρu - ρl) / (ρu + ρl) * g * k) := by
  -- one-variable derivative facts
  have dCos (c x : ℝ) : HasDerivAt (fun x' => c * Real.cos (k * x'))
      (c * (-Real.sin (k * x) * k)) x :=
    ((((hasDerivAt_id' x).const_mul k).cos).const_mul c).congr_deriv (by ring)
  have dSin (c x : ℝ) : HasDerivAt (fun x' => c * (-Real.sin (k * x') * k))
      (c * (-(Real.cos (k * x) * k) * k)) x :=
    ((((hasDerivAt_id' x).const_mul k).sin.neg.mul_const k).const_mul c).congr_deriv (by ring)
  have dExp (c s z : ℝ) : HasDerivAt (fun z' => c * Real.exp (s * z'))
      (c * (s * Real.exp (s * z))) z :=
    ((((hasDerivAt_id' z).const_mul s).exp).const_mul c).congr_deriv (by ring)
  have dd_cos (c x : ℝ) : deriv (deriv (fun x' => c * Real.cos (k * x'))) x =
      -(k ^ 2) * (c * Real.cos (k * x)) := by
    have h1 : deriv (fun x' => c * Real.cos (k * x')) =
        fun x' => c * (-Real.sin (k * x') * k) :=
      funext fun x' => (dCos c x').deriv
    rw [h1, (dSin c x).deriv]
    ring
  have dd_exp (c s z : ℝ) : deriv (deriv (fun z' => c * Real.exp (s * z'))) z =
      s ^ 2 * (c * Real.exp (s * z)) := by
    have h1 : deriv (fun z' => c * Real.exp (s * z')) =
        fun z' => (c * s) * Real.exp (s * z') :=
      funext fun z' => by rw [(dExp c s z').deriv]; ring
    rw [h1, (dExp (c * s) s z).deriv]
    ring
  -- interface derivatives
  have htI (x t : ℝ) : deriv (fun t' => rtInterface k σ x t') t = σ * rtInterface k σ x t := by
    have h := (dExp (Real.cos (k * x)) σ t).deriv
    have e : (fun t' => rtInterface k σ x t') =
        fun t' => Real.cos (k * x) * Real.exp (σ * t') :=
      funext fun t' => by simp only [rtInterface]; ring
    rw [e, h]
    simp only [rtInterface]
    ring
  have hzL (A x t : ℝ) : deriv (fun z => rtLowerPotential A k σ x z t) 0 =
      k * A * rtInterface k σ x t := by
    have e : (fun z => rtLowerPotential A k σ x z t) =
        fun z => (A * rtInterface k σ x t) * Real.exp (k * z) :=
      funext fun z => by simp only [rtLowerPotential]; ring
    rw [e, (dExp (A * rtInterface k σ x t) k 0).deriv]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hzU (B x t : ℝ) : deriv (fun z => rtUpperPotential B k σ x z t) 0 =
      -k * B * rtInterface k σ x t := by
    have e : (fun z => rtUpperPotential B k σ x z t) =
        fun z => (B * rtInterface k σ x t) * Real.exp (-k * z) :=
      funext fun z => by simp only [rtUpperPotential, neg_mul]; ring
    rw [e, (dExp (B * rtInterface k σ x t) (-k) 0).deriv]
    simp only [mul_zero, Real.exp_zero]
    ring
  have htL (A x t : ℝ) : deriv (fun t' => rtLowerPotential A k σ x 0 t') t =
      σ * A * rtInterface k σ x t := by
    have e : (fun t' => rtLowerPotential A k σ x 0 t') =
        fun t' => (A * Real.cos (k * x)) * Real.exp (σ * t') :=
      funext fun t' => by simp only [rtLowerPotential, rtInterface, mul_zero, Real.exp_zero]; ring
    rw [e, (dExp (A * Real.cos (k * x)) σ t).deriv]
    simp only [rtInterface]
    ring
  have htU (B x t : ℝ) : deriv (fun t' => rtUpperPotential B k σ x 0 t') t =
      σ * B * rtInterface k σ x t := by
    have e : (fun t' => rtUpperPotential B k σ x 0 t') =
        fun t' => (B * Real.cos (k * x)) * Real.exp (σ * t') :=
      funext fun t' => by
        simp only [rtUpperPotential, rtInterface, mul_zero, neg_zero, Real.exp_zero]; ring
    rw [e, (dExp (B * Real.cos (k * x)) σ t).deriv]
    simp only [rtInterface]
    ring
  have hI0 : rtInterface k σ 0 0 = 1 := by simp [rtInterface]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A x z t
    have ex : (fun x' => rtLowerPotential A k σ x' z t) =
        fun x' => (A * Real.exp (k * z) * Real.exp (σ * t)) * Real.cos (k * x') :=
      funext fun x' => by simp only [rtLowerPotential, rtInterface]; ring
    have ez : (fun z' => rtLowerPotential A k σ x z' t) =
        fun z' => (A * rtInterface k σ x t) * Real.exp (k * z') :=
      funext fun z' => by simp only [rtLowerPotential]; ring
    rw [ex, ez, dd_cos, dd_exp]
    simp only [rtInterface]
    ring
  · intro B x z t
    have ex : (fun x' => rtUpperPotential B k σ x' z t) =
        fun x' => (B * Real.exp (-(k * z)) * Real.exp (σ * t)) * Real.cos (k * x') :=
      funext fun x' => by simp only [rtUpperPotential, rtInterface]; ring
    have ez : (fun z' => rtUpperPotential B k σ x z' t) =
        fun z' => (B * rtInterface k σ x t) * Real.exp (-k * z') :=
      funext fun z' => by simp only [rtUpperPotential, neg_mul]; ring
    rw [ex, ez, dd_cos, dd_exp]
    simp only [rtInterface, neg_mul]
    ring
  · intro A x t
    have h : Tendsto (fun z => Real.exp (k * z)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
    have h2 := (h.const_mul A).mul_const (rtInterface k σ x t)
    simpa [rtLowerPotential] using h2
  · intro B x t
    have h : Tendsto (fun z => Real.exp (-(k * z))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
    have h2 := (h.const_mul B).mul_const (rtInterface k σ x t)
    simpa [rtUpperPotential] using h2
  · rw [← rayleigh_taylor_growth_sq_iff hl hu hk]
    simp only [hzL, hzU, htI, htL, htU]
    constructor
    · rintro ⟨A, B, hA, hB, hP⟩
      refine ⟨A, B, ?_, ?_, ?_⟩
      · simpa [hI0] using hA 0 0
      · simpa [hI0] using hB 0 0
      · simpa [hI0] using hP 0 0
    · rintro ⟨a, b, ha, hb, hp⟩
      refine ⟨a, b, fun x t => by rw [ha], fun x t => by rw [hb], fun x t => ?_⟩
      linear_combination rtInterface k σ x t * hp

end Coelestis.ContinuumMechanics
