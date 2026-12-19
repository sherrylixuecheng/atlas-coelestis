import CoelestisStatements.SolidElectronic.EffectiveMassTaylorWindow

/-!
# BS-09 · Complement leakage in the finite microscopic fibre equation

Decompose the exact coupled eigenstate into its component along each
normalized Bloch eigenvector and an orthogonal complement. A lower
singular-value bound at the target energy on that complement controls
its size. Its contribution to the projected envelope equation is then
bounded by a second application of the perturbation. Both estimates are
on the given finite grid; the complement resolvent bound and the Bloch
gauge are inputs.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.SolidElectronic

variable {H K : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complement to the unit band direction. -/
noncomputable def effectiveMassLeakage (u ψ : H) : H := ψ - ⟪u, ψ⟫_ℂ • u

/-- The complement satisfies a gap-controlled estimate, and the projected
one-band equation has a residual bounded by the resulting admixture. -/
theorem effective_mass_finite_leakage
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u ψ : K → H)
    (hu : ∀ k, ‖u k‖ = 1) (energy g : ℝ) (hg : 0 < g)
    (A : K → H →ₗ[ℂ] H) (hA : ∀ k, (A k).IsSymmetric)
    (hband : ∀ k, A k (u k) = (ε (p k) : ℂ) • u k)
    (hgap : ∀ k (v : H), ⟪u k, v⟫_ℂ = 0 →
      g * ‖v‖ ≤ ‖A k v - (energy : ℂ) • v‖)
    (hEq : ∀ k, A k (ψ k) + ∑ q, V (p k - p q) • ψ q = (energy : ℂ) • ψ k)
    (k : K) :
    let f := fun j => ⟪u j, ψ j⟫_ℂ
    let χ := fun j => effectiveMassLeakage (u j) (ψ j)
    (‖χ k‖ ≤ (∑ q, ‖V (p k - p q)‖ * ‖ψ q‖) / g) ∧
    ‖envelopeAction p ε V (fun j q => ⟪u j, u q⟫_ℂ) f k - (energy : ℂ) * f k‖ ≤
      ∑ q, ‖V (p k - p q)‖ * ((∑ j, ‖V (p q - p j)‖ * ‖ψ j‖) / g) := by
  sorry

/-- The quadratic envelope equation of an exact finite-grid eigenstate has
dispersion, overlap, and gap-controlled complement errors. -/
theorem effective_mass_quadratic_with_leakage
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u : ℝ → H) (ψ : K → H)
    (hu : ∀ x, ‖u x‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy g M : ℝ) (hg : 0 < g)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ k t, t ∈ Set.uIcc (0 : ℝ) (p k) → |iteratedDeriv 3 ε t| ≤ M)
    (A : K → H →ₗ[ℂ] H) (hA : ∀ k, (A k).IsSymmetric)
    (hband : ∀ k, A k (u (p k)) = (ε (p k) : ℂ) • u (p k))
    (hgap : ∀ k (v : H), ⟪u (p k), v⟫_ℂ = 0 →
      g * ‖v‖ ≤ ‖A k v - (energy : ℂ) • v‖)
    (hEq : ∀ k, A k (ψ k) + ∑ q, V (p k - p q) • ψ q = (energy : ℂ) • ψ k)
    (k : K) :
    let f := fun j => ⟪u (p j), ψ j⟫_ℂ
    ‖envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V
      (fun _ _ => 1) f k - (energy : ℂ) * f k‖ ≤
      (M * |p k| ^ 3 / 6) * ‖f k‖ +
      (∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖) +
      ∑ q, ‖V (p k - p q)‖ * ((∑ j, ‖V (p q - p j)‖ * ‖ψ j‖) / g) := by
  sorry

end Coelestis.SolidElectronic
