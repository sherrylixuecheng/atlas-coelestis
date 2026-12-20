import CoelestisStatements.ClassicalDynamics.ShadowHamiltonian
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Exact shadow Hamiltonian of velocity Verlet for a quadratic Hamiltonian in `n` dimensions

**Theory.** For a linear force, velocity Verlet conserves a modified ("shadow") quadratic form
exactly, with no remainder, and that form differs from the true energy by an explicit `h²` term.
This extends MD-04 (one degree of freedom, unit mass) to any finite number of coordinates, any
diagonal mass matrix and any symmetric coupling (stiffness) matrix.

**Setting.** Coordinates indexed by a finite type `ι`; diagonal masses `m : ι → ℝ`, written
`M = diag m`; a symmetric stiffness matrix `K` (`K.IsSymm`), force `F(q) = −K q`. True energy
`H(q, p) = pᵀM⁻¹p/2 + qᵀKq/2`. One step of size `h` is the vendored FormalChem
`verletStep m F h` (kick `h/2`, drift `h`, kick `h/2`; positions and momenta at integer times),
the same integrator as MD-04. `M⁻¹v` is `invMass m v = (vᵢ / mᵢ)ᵢ`, exactly the drift of `driftStep`.

**Shadow form.** `H̃(q, p) = H(q, p) − (h²/8) (Kq)ᵀ M⁻¹ (Kq)`
(equivalently `pᵀM⁻¹p/2 + qᵀ(K − (h²/4) K M⁻¹ K) q/2`). It is exact: there are no `h⁴`
or higher terms in this convention.

**Results.**
* `quadShadow_verletStep`, `quadShadow_iterate`: `H̃` is conserved by one step and by `n` steps,
  for every real `h`, every mass vector and every symmetric `K` (no positivity or step-size
  condition is needed for this algebraic identity).
* `quadEnergy_sub_quadShadow`, `shadowCorrection_nonneg`: `H − H̃ = (h²/8)(Kq)ᵀM⁻¹(Kq)`, which is
  `≥ 0` for positive masses.
* `quadEnergy_error_le`: positive masses, `K` positive semidefinite, and the stability condition
  stated as an explicit hypothesis `(h²/4)(Kq)ᵀM⁻¹(Kq) ≤ θ qᵀKq` for all `q`, with `0 ≤ θ < 1`
  (this is `h² λ_max(M^{-1/2} K M^{-1/2}) ≤ 4θ`, i.e. `h ω_max < 2`), give for every `n`
  `|H(zₙ) − H(z₀)| ≤ θ/(1 − θ) · H(z₀)`.
* `quadVerlet_fin_one`, `quadShadow_fin_one`: with one coordinate, unit mass and `K = ω²`, the
  integrator and the shadow form are exactly MD-04's `hoVerlet` and `shadowEnergy`.

**Proof sketch.** Let `r = p − (h/2)Kq` be the half-step momentum and `w = M⁻¹r`, so
`q' = q + h w` and `p' = r − (h/2)Kq'`. Substituting `p = r + (h/2)Kq` gives
`H̃(q, p) = rᵀM⁻¹r/2 + qᵀKq/2 + (h/2) wᵀKq`; substituting `r = p' + (h/2)Kq'` gives
`H̃(q', p') = rᵀM⁻¹r/2 + q'ᵀKq'/2 − (h/2) wᵀKq'`; expanding `q' = q + h w` with `Kᵀ = K` makes the two
equal. The bound uses `H − H̃ = (h²/8)c(q) ≥ 0`, the conservation of `H̃`, and
`(h²/8)c(q) ≤ (θ/2) qᵀKq`.

**Not covered here.** The general backward-error-analysis theorem for nonlinear forces (the modified
Hamiltonian as an asymptotic series, exponentially small remainders over exponentially long times),
non-diagonal mass matrices, the staggered (half-step momentum) convention, other splitting methods,
and the derivation of the stability constant `θ` from the spectrum of `M^{-1/2} K M^{-1/2}`
(it is an explicit hypothesis here).

Catalogue id: MD-04 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open ChemPaperLib.ComputationalChemistry.MolecularDynamics Matrix

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Inverse diagonal mass matrix applied to a vector, `M⁻¹ v = (vᵢ / mᵢ)ᵢ` (the drift velocity of
FormalChem's `driftStep`). -/
def invMass (m : ι → ℝ) (v : ι → ℝ) : ι → ℝ := fun i => v i / m i

/-- Linear restoring force `F(q) = −K q`. -/
def linForce (K : Matrix ι ι ℝ) : (ι → ℝ) → (ι → ℝ) := fun q => -(K *ᵥ q)

/-- One velocity-Verlet step (FormalChem `verletStep`) for masses `m` and the force `−K q`. -/
def quadVerlet (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) : Phase ι → Phase ι :=
  verletStep m (linForce K) h

/-- True energy `H(q, p) = pᵀM⁻¹p/2 + qᵀKq/2`. -/
def quadEnergy (m : ι → ℝ) (K : Matrix ι ι ℝ) (z : Phase ι) : ℝ :=
  (z.2 ⬝ᵥ invMass m z.2) / 2 + (z.1 ⬝ᵥ K *ᵥ z.1) / 2

/-- The quadratic form `(Kq)ᵀ M⁻¹ (Kq)` that carries the `h²` correction. -/
def shadowCorrection (m : ι → ℝ) (K : Matrix ι ι ℝ) (q : ι → ℝ) : ℝ :=
  (K *ᵥ q) ⬝ᵥ invMass m (K *ᵥ q)

/-- Shadow energy `H̃ = H − (h²/8)(Kq)ᵀM⁻¹(Kq)`. -/
def quadShadow (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (z : Phase ι) : ℝ :=
  quadEnergy m K z - h ^ 2 / 8 * shadowCorrection m K z.1

theorem invMass_add_smul (m a b : ι → ℝ) (c : ℝ) :
    invMass m (a + c • b) = invMass m a + c • invMass m b := by
  sorry

theorem dotProduct_invMass_symm (m x y : ι → ℝ) :
    x ⬝ᵥ invMass m y = y ⬝ᵥ invMass m x := by
  sorry

theorem dotProduct_invMass (m x y : ι → ℝ) :
    x ⬝ᵥ invMass m y = invMass m x ⬝ᵥ y := by
  sorry

theorem dotProduct_invMass_self_nonneg (m : ι → ℝ) (hMass : ∀ i, 0 < m i) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ invMass m v := by
  sorry

theorem dotProduct_mulVec_symm (K : Matrix ι ι ℝ) (hSymm : K.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
  sorry

theorem kinetic_expand (m a b : ι → ℝ) (c : ℝ) :
    (a + c • b) ⬝ᵥ invMass m (a + c • b) =
      a ⬝ᵥ invMass m a + 2 * c * (a ⬝ᵥ invMass m b) + c ^ 2 * (b ⬝ᵥ invMass m b) := by
  sorry

theorem potential_expand (K : Matrix ι ι ℝ) (hSymm : K.IsSymm) (a b : ι → ℝ) (c : ℝ) :
    (a + c • b) ⬝ᵥ K *ᵥ (a + c • b) =
      a ⬝ᵥ K *ᵥ a + 2 * c * (a ⬝ᵥ K *ᵥ b) + c ^ 2 * (b ⬝ᵥ K *ᵥ b) := by
  sorry

/-- **Explicit step.** With `r = p − (h/2)Kq`: `q' = q + h M⁻¹r`, `p' = r − (h/2)Kq'`. -/
theorem quadVerlet_apply (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (q p : ι → ℝ) :
    quadVerlet m K h (q, p) =
      (q + h • invMass m (p - (h / 2) • (K *ᵥ q)),
        (p - (h / 2) • (K *ᵥ q)) -
          (h / 2) • (K *ᵥ (q + h • invMass m (p - (h / 2) • (K *ᵥ q))))) := by
  sorry

/-- The shadow energy in half-step-momentum variables: `H̃` after the step, written with `r`. -/
theorem quadShadow_halfStep (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (hSymm : K.IsSymm)
    (q r : ι → ℝ) :
    quadShadow m K h (q + h • invMass m r, r - (h / 2) • (K *ᵥ (q + h • invMass m r))) =
      quadShadow m K h (q, r + (h / 2) • (K *ᵥ q)) := by
  sorry

/-- **Exact conservation, one step.** For symmetric `K`, velocity Verlet conserves `H̃` exactly. -/
theorem quadShadow_verletStep (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (hSymm : K.IsSymm)
    (z : Phase ι) : quadShadow m K h (quadVerlet m K h z) = quadShadow m K h z := by
  sorry

/-- **Exact conservation, all times.** After any number `n` of steps, `H̃` is unchanged. -/
theorem quadShadow_iterate (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (hSymm : K.IsSymm) (n : ℕ)
    (z : Phase ι) : quadShadow m K h ((quadVerlet m K h)^[n] z) = quadShadow m K h z := by
  sorry

/-- **The explicit `h²` term.** `H − H̃ = (h²/8)(Kq)ᵀM⁻¹(Kq)`. -/
theorem quadEnergy_sub_quadShadow (m : ι → ℝ) (K : Matrix ι ι ℝ) (h : ℝ) (z : Phase ι) :
    quadEnergy m K z - quadShadow m K h z = h ^ 2 / 8 * shadowCorrection m K z.1 := by
  sorry

/-- For positive masses the correction form is nonnegative, so `H̃ ≤ H`. -/
theorem shadowCorrection_nonneg (m : ι → ℝ) (K : Matrix ι ι ℝ) (hMass : ∀ i, 0 < m i)
    (q : ι → ℝ) : 0 ≤ shadowCorrection m K q := by
  sorry

/-- **Bounded energy error for all times.** Positive masses, positive semidefinite symmetric `K`,
and the stability condition `(h²/4)(Kq)ᵀM⁻¹(Kq) ≤ θ qᵀKq` with `0 ≤ θ < 1` give, for every `n`,
`|H(zₙ) − H(z₀)| ≤ θ/(1 − θ) · H(z₀)`. -/
theorem quadEnergy_error_le (m : ι → ℝ) (K : Matrix ι ι ℝ) (h θ : ℝ) (hMass : ∀ i, 0 < m i)
    (hSymm : K.IsSymm) (hPSD : ∀ q : ι → ℝ, 0 ≤ q ⬝ᵥ K *ᵥ q) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hStab : ∀ q : ι → ℝ, h ^ 2 / 4 * shadowCorrection m K q ≤ θ * (q ⬝ᵥ K *ᵥ q))
    (n : ℕ) (z : Phase ι) :
    |quadEnergy m K ((quadVerlet m K h)^[n] z) - quadEnergy m K z| ≤
      θ / (1 - θ) * quadEnergy m K z := by
  sorry

/-- **MD-04 is the one-coordinate case: the step.** With unit mass and `K = ω²`, `quadVerlet` is
MD-04's `hoVerlet`. -/
theorem quadVerlet_fin_one (freq h : ℝ) :
    quadVerlet (fun _ => 1) (freq ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) h = hoVerlet freq h := by
  sorry

/-- **MD-04 is the one-coordinate case: the shadow form.** With unit mass and `K = ω²`,
`quadShadow` is MD-04's `shadowEnergy`. -/
theorem quadShadow_fin_one (freq h : ℝ) (z : Phase (Fin 1)) :
    quadShadow (fun _ => 1) (freq ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) h z =
      shadowEnergy freq h z := by
  sorry

end

end Coelestis.ClassicalDynamics
