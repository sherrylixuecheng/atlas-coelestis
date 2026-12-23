import Coelestis.QuantumFieldTheory.ScatteringSpeciesMomentum

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example (A B : ℝ →ₗ[ℝ] ℝ) (q : ℝ)
    (h₁ : A 1 + B (-1) = q) (h₂ : A (-1) + B 1 = q) : A = B := by
  apply scattering_mixed_linear_charge (Module.Basis.singleton Unit ℝ) A B q
  · intro i
    simpa using h₁
  · intro i
    simpa using h₂

/-- Two-dimensional momentum space: amplitudes `A = 2 • id` and `B = id` differ,
so by the theorem no common charge `q` can satisfy both mixed-sign relations. -/
example (q : Fin 2 → ℝ) :
    ¬ ((∀ i, (2 : ℝ) • Pi.basisFun ℝ (Fin 2) i + -Pi.basisFun ℝ (Fin 2) i = q) ∧
      ∀ i, (2 : ℝ) • -Pi.basisFun ℝ (Fin 2) i + Pi.basisFun ℝ (Fin 2) i = q) := by
  rintro ⟨hpos, hneg⟩
  have h := scattering_mixed_linear_charge (Pi.basisFun ℝ (Fin 2))
    ((2 : ℝ) • LinearMap.id) LinearMap.id q
    (fun i => by simpa using hpos i) (fun i => by simpa using hneg i)
  have h0 := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f (Pi.single 0 1) 0) h
  norm_num at h0

end Coelestis.QuantumFieldTheory
