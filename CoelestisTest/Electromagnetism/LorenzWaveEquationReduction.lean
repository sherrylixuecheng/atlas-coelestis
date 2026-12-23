import Coelestis.Electromagnetism.LorenzWaveEquationReduction

/-! EL-52 tests: the Lorenz-gauge reduction for a linear potential in 1+1 dimensions.

With metric signs `η = (-1, 1)` and potential `A₀ = x₁`, `A₁ = x₀`, the gauge condition
`∂₀A₀ + ∂₁A₁ = 0` holds, the field component `F₀₁ = η₁∂₁A₀ - η₀∂₀A₁ = 2` is nonzero, and
the wave operator of the potential vanishes. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset

example (x : Fin 2 → ℝ) :
    (∑ i : Fin 2, pd (fun y => (-1 : ℝ) * pd (fun _ => 3) i y -
      pd (fun _ => 3) 0 y) i x) = 0 := by
  simp [pd]

example (x : Fin 2 → ℝ) : (∑ i : Fin 2, pd (fun _ => 3) i x) = 0 := by
  simp [pd]

/-- Partial derivatives of a coordinate function. -/
private lemma pd_coord {n : ℕ} (k j : Fin n) (x : Fin n → ℝ) :
    pd (fun y : Fin n → ℝ => y k) j x = (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
  rw [pd, (hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv] <;> rfl

private lemma pd_coord_fun {n : ℕ} (k j : Fin n) :
    pd (fun y : Fin n → ℝ => y k) j = fun _ => (Pi.single j (1 : ℝ) : Fin n → ℝ) k :=
  funext (pd_coord k j)

/-- Minkowski signs in 1+1 dimensions. -/
private def signs : Fin 2 → ℝ := ![-1, 1]

/-- The potential `A₀ = x₁`, `A₁ = x₀`. -/
private def potential (i : Fin 2) : (Fin 2 → ℝ) → ℝ := fun y => y (![1, 0] i)

private lemma potential_eq (i : Fin 2) : potential i = fun y => y (![1, 0] i) := rfl

private lemma potential_contDiff (i : Fin 2) : ContDiff ℝ 2 (potential i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (![1, 0] i)).contDiff

private lemma potential_lorenz : (fun x => ∑ i, pd (potential i) i x) = 0 := by
  funext x
  simp [potential_eq, pd_coord, Fin.sum_univ_two, Pi.single_apply]

/-- Known answer: the field component `F₀₁ = η₁ ∂₁A₀ - η₀ ∂₀A₁ = 1 + 1 = 2`. -/
example (x : Fin 2 → ℝ) :
    signs 1 * pd (potential 0) 1 x - signs 0 * pd (potential 1) 0 x = 2 := by
  norm_num [signs, potential_eq, pd_coord]

/-- Known answer: the wave operator of a linear potential vanishes. -/
example (x : Fin 2 → ℝ) : ∑ i, signs i * pd (pd (potential 0) i) i x = 0 := by
  simp [potential_eq, pd_coord_fun, pd]

/-- Non-vacuity witness: every hypothesis of `lorenz_field_divergence_wave` holds for the
linear Lorenz-gauge potential. -/
example (x : Fin 2 → ℝ) :
    (∑ i, pd (fun y => signs i * pd (potential 0) i y - signs 0 * pd (potential i) 0 y) i x) =
      ∑ i, signs i * pd (pd (potential 0) i) i x :=
  lorenz_field_divergence_wave signs potential potential_contDiff potential_lorenz 0 x

end Coelestis.Electromagnetism
