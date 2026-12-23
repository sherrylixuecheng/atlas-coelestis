import Mathlib

/-!
# General solution of one-delayed-group point kinetics (NP-30; extends NP-15)

Setting: point reactor kinetics with a single delayed-neutron group and constant reactivity `ρ`,
neutron generation time `Λ > 0`, delayed fraction `β > 0` and precursor decay constant
`lam > 0` (written `λ` in the literature):
`n' = ((ρ - β)/Λ) n + lam C` and `C' = (β/Λ) n - lam C`.
The modes `n = exp(ω t)` are governed by the one-group inhour equation
`ρ = Λ ω + β ω / (ω + lam)`, equivalently the quadratic
`Λ ω² + (lam Λ + β - ρ) ω - lam ρ = 0` (`inhourPoly`).

Proved:
* `inhour_two_roots`: the quadratic always has exactly two distinct real roots `ω₁ < ω₂`; its
  discriminant equals `(lam Λ - β + ρ)² + 4 lam Λ β > 0`, for every reactivity.
* `one_group_general_solution`: for two distinct roots, every differentiable solution `(n, C)`
  on `ℝ` is `n = A₁ e^{ω₁ t} + A₂ e^{ω₂ t}` and
  `C = A₁ β/(Λ(ω₁ + lam)) e^{ω₁ t} + A₂ β/(Λ(ω₂ + lam)) e^{ω₂ t}` for some constants `A₁, A₂`.
  In particular `ω_i + lam ≠ 0`, so the precursor amplitudes are well defined.

Version: one delayed group, constant reactivity, real solutions on the whole line. The upstream
Englib results (NP-15.1–NP-15.2) show that each exponential mode solves the equations; this file
proves the converse direction for one group: there are no other solutions.

Proof sketch: for a root `ω`, the left-eigenvector combination `u = (ω + lam) n + lam C` satisfies
`u' = ω u`, so `u e^{-ω t}` has zero derivative and `u = u(0) e^{ω t}`. The two combinations for
`ω₁ ≠ ω₂` form an invertible linear system for `(n, C)`, and Vieta's relation
`Λ (ω₁ + lam)(ω₂ + lam) = -lam β` identifies the precursor amplitudes.

Not covered: several delayed groups, time-dependent reactivity or feedback, sources, the prompt
jump approximation, and signs or asymptotic sizes of the two roots.
Catalogue id: NP-30 (extension of parent NP-15, closing its remaining gap). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- One-group inhour polynomial `Λ ω² + (lam Λ + β - ρ) ω - lam ρ`; its zeros are the
exponents of the point-kinetics modes. -/
noncomputable def inhourPoly (Λ β lam ρ ω : ℝ) : ℝ := Λ * ω ^ 2 + (lam * Λ + β - ρ) * ω - lam * ρ

/-- The one-group inhour equation has exactly two distinct real roots for every reactivity. -/
theorem inhour_two_roots {Λ β lam : ℝ} (ρ : ℝ) (hΛ : 0 < Λ) (hβ : 0 < β) (hlam : 0 < lam) :
    ∃ ω₁ ω₂ : ℝ, ω₁ < ω₂ ∧ inhourPoly Λ β lam ρ ω₁ = 0 ∧ inhourPoly Λ β lam ρ ω₂ = 0 ∧
      ∀ ω, inhourPoly Λ β lam ρ ω = 0 → ω = ω₁ ∨ ω = ω₂ := by
  have hDpos : 0 < (lam * Λ + β - ρ) ^ 2 + 4 * Λ * (lam * ρ) := by
    nlinarith [sq_nonneg (lam * Λ - β + ρ), mul_pos (mul_pos hlam hΛ) hβ]
  obtain ⟨s, hs, hspos⟩ : ∃ s : ℝ, s * s = (lam * Λ + β - ρ) ^ 2 + 4 * Λ * (lam * ρ) ∧ 0 < s :=
    ⟨Real.sqrt _, Real.mul_self_sqrt hDpos.le, Real.sqrt_pos.mpr hDpos⟩
  have hdisc : discrim Λ (lam * Λ + β - ρ) (-(lam * ρ)) = s * s := by
    rw [hs]
    unfold discrim
    ring
  have hiff : ∀ ω, inhourPoly Λ β lam ρ ω = 0 ↔
      ω = (-(lam * Λ + β - ρ) + s) / (2 * Λ) ∨ ω = (-(lam * Λ + β - ρ) - s) / (2 * Λ) := by
    intro ω
    refine Iff.trans ?_ (quadratic_eq_zero_iff hΛ.ne' hdisc ω)
    simp only [inhourPoly]
    constructor <;> intro h <;> linarith
  refine ⟨(-(lam * Λ + β - ρ) - s) / (2 * Λ), (-(lam * Λ + β - ρ) + s) / (2 * Λ), ?_,
    (hiff _).mpr (Or.inr rfl), (hiff _).mpr (Or.inl rfl), ?_⟩
  · exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  · intro ω hω
    rcases (hiff ω).mp hω with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- A function with `u' = ω u` on `ℝ` is `u 0 · e^{ω t}`. -/
private lemma exp_mode (ω : ℝ) (u : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (ω * u t) t) (t : ℝ) :
    u t = u 0 * Real.exp (ω * t) := by
  have hv : ∀ s, HasDerivAt (fun y => u y * Real.exp (-(ω * y))) 0 s := by
    intro s
    have he : HasDerivAt (fun y => Real.exp (-(ω * y))) (Real.exp (-(ω * s)) * -(ω * 1)) s :=
      ((hasDerivAt_id' (x := s)).const_mul ω).fun_neg.exp
    exact ((hu s).fun_mul he).congr_deriv (by ring)
  have hdiff : Differentiable ℝ (fun y => u y * Real.exp (-(ω * y))) :=
    fun s => (hv s).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun s => (hv s).deriv) t 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [Real.exp_neg, mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at hconst
  exact hconst

/-- For a root `ω` of the inhour polynomial, `(ω + lam) n + lam C` evolves as `e^{ω t}`. -/
private lemma mode_hasDerivAt {Λ β lam ρ ω : ℝ} (hΛ : Λ ≠ 0)
    (hroot : inhourPoly Λ β lam ρ ω = 0) (n C : ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - β) / Λ * n t + lam * C t) t)
    (hC : ∀ t, HasDerivAt C (β / Λ * n t - lam * C t) t) (t : ℝ) :
    HasDerivAt (fun y => (ω + lam) * n y + lam * C y)
      (ω * ((ω + lam) * n t + lam * C t)) t := by
  have ha : Λ * ((ρ - β) / Λ) = ρ - β := mul_div_cancel₀ (ρ - β) hΛ
  have hb : Λ * (β / Λ) = β := mul_div_cancel₀ β hΛ
  have key : (ω + lam) * ((ρ - β) / Λ) + lam * (β / Λ) = ω * (ω + lam) := by
    apply mul_left_cancel₀ hΛ
    simp only [inhourPoly] at hroot
    linear_combination (ω + lam) * ha + lam * hb - hroot
  exact (((hn t).const_mul (ω + lam)).fun_add ((hC t).const_mul lam)).congr_deriv
    (by linear_combination (n t) * key)

/-- **General solution of one-group point kinetics.** If `ω₁ ≠ ω₂` are roots of the inhour
polynomial, every solution of the one-delayed-group equations on `ℝ` is a combination of the two
exponential modes, with precursor amplitudes `β / (Λ (ω_i + lam))`. -/
theorem one_group_general_solution {Λ β lam ρ ω₁ ω₂ : ℝ} (hΛ : 0 < Λ) (hβ : 0 < β)
    (hlam : 0 < lam) (hroot₁ : inhourPoly Λ β lam ρ ω₁ = 0)
    (hroot₂ : inhourPoly Λ β lam ρ ω₂ = 0) (hne : ω₁ ≠ ω₂) (n C : ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - β) / Λ * n t + lam * C t) t)
    (hC : ∀ t, HasDerivAt C (β / Λ * n t - lam * C t) t) :
    ∃ A₁ A₂ : ℝ, ∀ t, n t = A₁ * Real.exp (ω₁ * t) + A₂ * Real.exp (ω₂ * t) ∧
      C t = A₁ * (β / (Λ * (ω₁ + lam))) * Real.exp (ω₁ * t) +
        A₂ * (β / (Λ * (ω₂ + lam))) * Real.exp (ω₂ * t) := by
  have hΛ0 : Λ ≠ 0 := hΛ.ne'
  have hd : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hu₁ : ∀ t, (ω₁ + lam) * n t + lam * C t =
      ((ω₁ + lam) * n 0 + lam * C 0) * Real.exp (ω₁ * t) :=
    exp_mode ω₁ (fun y => (ω₁ + lam) * n y + lam * C y) (mode_hasDerivAt hΛ0 hroot₁ n C hn hC)
  have hu₂ : ∀ t, (ω₂ + lam) * n t + lam * C t =
      ((ω₂ + lam) * n 0 + lam * C 0) * Real.exp (ω₂ * t) :=
    exp_mode ω₂ (fun y => (ω₂ + lam) * n y + lam * C y) (mode_hasDerivAt hΛ0 hroot₂ n C hn hC)
  generalize (ω₁ + lam) * n 0 + lam * C 0 = U₁ at hu₁
  generalize (ω₂ + lam) * n 0 + lam * C 0 = U₂ at hu₂
  -- Vieta's relations for the two roots.
  have hsum : Λ * (ω₁ + ω₂) + (lam * Λ + β - ρ) = 0 := by
    have h : (ω₁ - ω₂) * (Λ * (ω₁ + ω₂) + (lam * Λ + β - ρ)) = 0 := by
      simp only [inhourPoly] at hroot₁ hroot₂
      linear_combination hroot₁ - hroot₂
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hd
    · exact h
  have hK : Λ * (ω₁ + lam) * (ω₂ + lam) = -(lam * β) := by
    simp only [inhourPoly] at hroot₁
    linear_combination (-1 : ℝ) * hroot₁ + (ω₁ + lam) * hsum
  have hprod : Λ * (ω₁ + lam) * (ω₂ + lam) ≠ 0 := by
    rw [hK]
    exact neg_ne_zero.mpr (mul_pos hlam hβ).ne'
  have hA₁ : Λ * (ω₁ + lam) ≠ 0 := left_ne_zero_of_mul hprod
  have hω₂ : ω₂ + lam ≠ 0 := right_ne_zero_of_mul hprod
  have hA₂ : Λ * (ω₂ + lam) ≠ 0 := mul_ne_zero hΛ0 hω₂
  have hc₁ : β / (Λ * (ω₁ + lam)) = -(ω₂ + lam) / lam := by
    rw [div_eq_div_iff hA₁ hlam.ne']
    linear_combination hK
  have hc₂ : β / (Λ * (ω₂ + lam)) = -(ω₁ + lam) / lam := by
    rw [div_eq_div_iff hA₂ hlam.ne']
    linear_combination hK
  refine ⟨U₁ / (ω₁ - ω₂), -U₂ / (ω₁ - ω₂), fun t => ⟨?_, ?_⟩⟩
  · have h1 := hu₁ t
    have h2 := hu₂ t
    have hnt : n t = (U₁ * Real.exp (ω₁ * t) - U₂ * Real.exp (ω₂ * t)) / (ω₁ - ω₂) := by
      rw [eq_div_iff hd]
      linear_combination h1 - h2
    rw [hnt]
    ring
  · have h1 := hu₁ t
    have h2 := hu₂ t
    have hCt : C t = ((ω₁ + lam) * U₂ * Real.exp (ω₂ * t) -
        (ω₂ + lam) * U₁ * Real.exp (ω₁ * t)) / (ω₁ - ω₂) / lam := by
      rw [eq_div_iff hlam.ne', eq_div_iff hd]
      linear_combination (ω₁ + lam) * h2 - (ω₂ + lam) * h1
    rw [hCt, hc₁, hc₂]
    ring

end Coelestis.NuclearPhysics
