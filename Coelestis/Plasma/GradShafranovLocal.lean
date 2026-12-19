import Mathlib.Tactic

/-!
# The local Grad–Shafranov reduction (PL-29)

In cylindrical coordinates away from the axis, the poloidal field is
(-ψ_z/R, ψ_R/R) and the toroidal field is F(ψ)/R. The cylindrical curl has
meridional components F′ times the poloidal field and toroidal component
−Δ*ψ/R. We use these supplied coordinate jets to factor the poloidal force
balance; at a regular flux point it is equivalent to the Grad–Shafranov
equation. The global flux-surface representation and boundary-value
problem are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The cylindrical poloidal flux operator ∂ᵣᵣψ − ∂ᵣψ/R + ∂zzψ. -/
noncomputable def gradShafranovOperator (R ψR ψRR ψZZ : ℝ) : ℝ := ψRR - ψR / R + ψZZ

/-- On a regular axisymmetric flux surface, the two poloidal components of
static scalar-pressure force balance reduce to one equation for the flux. -/
theorem gradShafranov_iff_poloidal_balance
    (R μ ψR ψZ ψRR ψZZ F Fψ pψ : ℝ) (hR : 0 < R) (hμ : 0 < μ)
    (hRegular : ψR ≠ 0 ∨ ψZ ≠ 0) :
    let Δ := gradShafranovOperator R ψR ψRR ψZZ
    let BR := -ψZ / R
    let BZ := ψR / R
    let Bφ := F / R
    let JR := Fψ * BR / μ
    let JZ := Fψ * BZ / μ
    let Jφ := -Δ / (μ * R)
    (Jφ * BZ - JZ * Bφ = pψ * ψR ∧ JR * Bφ - Jφ * BR = pψ * ψZ) ↔
      Δ + F * Fψ + μ * R ^ 2 * pψ = 0 := by
  dsimp only
  let Δ := gradShafranovOperator R ψR ψRR ψZZ
  let Q := Δ + F * Fψ + μ * R ^ 2 * pψ
  have hr :
      -Δ / (μ * R) * (ψR / R) - Fψ * (ψR / R) / μ * (F / R) - pψ * ψR =
        -(Q * ψR) / (μ * R ^ 2) := by
    dsimp [Q]
    field_simp [hR.ne', hμ.ne']
    ring
  have hz :
      Fψ * (-ψZ / R) / μ * (F / R) - (-Δ / (μ * R)) * (-ψZ / R) - pψ * ψZ =
        -(Q * ψZ) / (μ * R ^ 2) := by
    dsimp [Q]
    field_simp [hR.ne', hμ.ne']
    ring
  rw [← sub_eq_zero (b := pψ * ψR), ← sub_eq_zero (b := pψ * ψZ), hr, hz]
  have hDenom : μ * R ^ 2 ≠ 0 := by positivity
  simp only [div_eq_zero_iff, hDenom, or_false, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact hRegular.elim (fun h => h₁.resolve_right h) (fun h => h₂.resolve_right h)
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

end Coelestis.Plasma
