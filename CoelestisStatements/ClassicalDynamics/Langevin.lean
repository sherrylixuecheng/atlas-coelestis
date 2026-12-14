import CoelestisStatements.Nonequilibrium.FokkerPlanck
import CoelestisStatements.Nonequilibrium.OrnsteinUhlenbeck

/-!
# MD-06 · The Gibbs density is stationary for the Kramers operator (statement)

**Theory.** Underdamped Langevin dynamics of a particle of mass `m` in a potential `U`,
`dq = (p/m) dt`, `dp = −U'(q) dt − γ p dt + √(2 γ m k_B T) dW`,
is the standard canonical-ensemble thermostat of molecular dynamics. Its phase-space density
`ρ(q, p, t)` obeys the Kramers (Klein–Kramers) Fokker–Planck equation `∂ₜ ρ = L*ρ` with
`L*ρ = −(p/m) ∂_q ρ + U'(q) ∂_p ρ + γ ∂_p (p ρ) + γ m k_B T ∂_p² ρ`.
The unnormalized canonical (Gibbs) density `exp(−β H)`, `H = p²/(2m) + U(q)`,
`β = 1/(k_B T)`, is a pointwise stationary solution of this formal forward operator:
`L* exp(−βH) = 0`. Here `k_B T` is written `β⁻¹` throughout. The physical SDE as written
requires `m > 0`, `β > 0` and `γ ≥ 0` for a real noise amplitude; these conditions are not needed
for the formal operator identity below. Calling a normalized Gibbs probability measure invariant
would additionally require a finite partition function and a well-defined SDE, neither of which is
established here.

**Sign and coefficient check.** The first two terms are `−∂_q((p/m) ρ) − ∂_p(−U' ρ)` (Liouville
transport by Hamilton's equations); they annihilate every differentiable function of `H`. The last
two are `−∂_p(−γ p ρ) + ½ (2 γ m k_B T) ∂_p² ρ`: friction `−γ p` (rate `γ`, momentum variable `p`)
and noise of variance `2 γ m k_B T` per unit time. With these signs, the diffusion coefficient
`γ m k_B T` is exactly the one for which `exp(−βp²/(2m))` is annihilated (fluctuation–dissipation
relation): the catalogue's operator is correct as written, no correction was needed.

**Setting.** One degree of freedom (`q, p ∈ ℝ`), and `n` degrees of freedom of equal mass
(`q, p ∈ EuclideanSpace ℝ (Fin n)`). Partial derivatives are one-variable `deriv` (resp. Fréchet
`fderiv` along the standard basis) of the `q`- and `p`-slices. Explicit hypotheses: `m ≠ 0`,
`β ≠ 0` and `U` differentiable (weaker than the `C²` of the catalogue; `γ` is arbitrary). The
density is the unnormalized `exp(−βH)`; the reused configurational factor is NE-03's
`gibbsDensity β U = exp(−βU)`.

**Results.**
* `kramersOp_eq_add`: `L*` is the Liouville part plus the friction-plus-noise part.
* `liouvilleOp_comp_hamiltonian`: the Liouville part annihilates `f ∘ H` for differentiable `f`.
* `frictionNoiseOp_maxwell`: the friction-plus-noise part annihilates `g(q) exp(−βp²/(2m))`.
* `langevinGibbs_eq_mul`: `exp(−βH) = exp(−βU(q)) · exp(−βp²/(2m))`.
* `kramersOp_langevinGibbs_eq_zero`: `L* exp(−βH) = 0` at every `(q, p)`.
* `maxwell_eq_ouStationaryDensity`: for `γ, m, β > 0` the normalized momentum factor is NE-07's
  stationary Ornstein–Uhlenbeck density with `D = γ m β⁻¹`.
* `maxwell_second_moment`: equipartition `⟨p²⟩ = m β⁻¹ = m k_B T`.
* `kramersOpEuclid_langevinGibbs_eq_zero`: `L* exp(−βH) = 0` on `ℝⁿ × ℝⁿ`.

**Not covered here.** The Langevin SDE itself and the derivation of the Kramers equation from it
(Itô calculus); existence, uniqueness and positivity of time-dependent solutions; ergodicity,
uniqueness of an invariant measure and convergence to it (hypocoercivity); integrability of
`exp(−βU)` (confinement) and normalization of the phase-space density; position-dependent or
matrix-valued friction and unequal masses on `ℝⁿ`; the overdamped limit (NE-03).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ClassicalDynamics/Langevin.lean` under the same names.
-/

namespace Coelestis.ClassicalDynamics

open Real Coelestis.Nonequilibrium

/-- The Hamiltonian `H(q, p) = p²/(2m) + U(q)` of one particle of mass `m` in the potential `U`. -/
noncomputable def langevinHamiltonian (m : ℝ) (U : ℝ → ℝ) (q p : ℝ) : ℝ :=
  p ^ 2 / (2 * m) + U q

/-- The Gibbs (canonical) phase-space density `exp(−β H(q, p))`, unnormalized. -/
noncomputable def langevinGibbs (m β : ℝ) (U : ℝ → ℝ) (q p : ℝ) : ℝ :=
  Real.exp (-β * langevinHamiltonian m U q p)

/-- The Liouville (Hamiltonian transport) part of the Kramers operator,
`−(p/m) ∂_q ρ + U'(q) ∂_p ρ`. Partial derivatives are one-variable `deriv`s of the slices. -/
noncomputable def liouvilleOp (m : ℝ) (U : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -(p / m) * deriv (fun q' => ρ q' p) q + deriv U q * deriv (fun p' => ρ q p') p

/-- The friction-plus-noise (Ornstein–Uhlenbeck in momentum) part of the Kramers operator,
`γ ∂_p (p ρ) + γ m β⁻¹ ∂_p² ρ`, with `β⁻¹ = k_B T`. -/
noncomputable def frictionNoiseOp (m γ β : ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  γ * deriv (fun p' => p' * ρ q p') p + γ * m * β⁻¹ * deriv (deriv (fun p' => ρ q p')) p

/-- The Kramers–Fokker–Planck operator of underdamped Langevin dynamics
`dq = (p/m) dt`, `dp = −U'(q) dt − γ p dt + √(2 γ m k_B T) dW`:
`L*ρ = −(p/m) ∂_q ρ + U'(q) ∂_p ρ + γ ∂_p (p ρ) + γ m k_B T ∂_p² ρ`, with `k_B T = β⁻¹`. -/
noncomputable def kramersOp (m γ β : ℝ) (U : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -(p / m) * deriv (fun q' => ρ q' p) q + deriv U q * deriv (fun p' => ρ q p') p +
    γ * deriv (fun p' => p' * ρ q p') p + γ * m * β⁻¹ * deriv (deriv (fun p' => ρ q p')) p

/-- The Kramers operator is the Liouville part plus the friction-plus-noise part. -/
theorem kramersOp_eq_add (m γ β : ℝ) (U : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) :
    kramersOp m γ β U ρ q p = liouvilleOp m U ρ q p + frictionNoiseOp m γ β ρ q p := by
  sorry

/-- **Liouville part annihilates functions of `H`.** For a differentiable potential, `m ≠ 0`, and
any differentiable `f`, the Liouville part of the Kramers operator vanishes on `f ∘ H`. -/
theorem liouvilleOp_comp_hamiltonian {m : ℝ} (hm : m ≠ 0) {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (q p : ℝ) :
    liouvilleOp m U (fun q' p' => f (langevinHamiltonian m U q' p')) q p = 0 := by
  sorry

/-- **Friction plus noise annihilates the Maxwell factor.** For `m ≠ 0`, `β ≠ 0` and any `γ`, the
friction-plus-noise part `γ ∂_p (p ρ) + γ m β⁻¹ ∂_p² ρ` vanishes on every density of the form
`g(q) · exp(−β p²/(2m))`. The diffusion coefficient `γ m k_B T` is exactly the one that makes this
true (fluctuation–dissipation relation). -/
theorem frictionNoiseOp_maxwell {m β : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0) (γ : ℝ) (g : ℝ → ℝ)
    (q p : ℝ) :
    frictionNoiseOp m γ β (fun q' p' => g q' * Real.exp (-β * (p' ^ 2 / (2 * m)))) q p = 0 := by
  sorry

/-- The Gibbs density factorizes as NE-03's configurational Boltzmann factor `exp(−βU(q))` times
the Maxwell momentum factor `exp(−βp²/(2m))`. -/
theorem langevinGibbs_eq_mul (m β : ℝ) (U : ℝ → ℝ) (q p : ℝ) :
    langevinGibbs m β U q p = gibbsDensity β U q * Real.exp (-β * (p ^ 2 / (2 * m))) := by
  sorry

/-- **The Gibbs density is stationary for Langevin dynamics.** For a differentiable potential `U`,
`m ≠ 0` and `β ≠ 0`, and any friction `γ`, the Kramers–Fokker–Planck operator annihilates
`exp(−β (p²/(2m) + U(q)))` at every phase-space point. -/
theorem kramersOp_langevinGibbs_eq_zero {m β : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0) (γ : ℝ)
    {U : ℝ → ℝ} (hU : Differentiable ℝ U) (q p : ℝ) :
    kramersOp m γ β U (langevinGibbs m β U) q p = 0 := by
  sorry

/-- **The momentum marginal is the Ornstein–Uhlenbeck stationary law.** For `γ, m, β > 0`, the
normalized Maxwell factor `exp(−βp²/(2m)) / √(2π m/β)` is NE-07's stationary
Ornstein–Uhlenbeck density with friction `γ` and diffusion coefficient `D = γ m β⁻¹`. -/
theorem maxwell_eq_ouStationaryDensity {γ m β : ℝ} (hγ : 0 < γ) (hm : 0 < m) (hβ : 0 < β)
    (p : ℝ) :
    Real.exp (-β * (p ^ 2 / (2 * m))) / Real.sqrt (2 * π * m / β) =
      ouStationaryDensity γ (γ * m * β⁻¹) p := by
  sorry

/-- **Equipartition.** For `m, β > 0` the normalized Maxwell momentum density has second moment
`⟨p²⟩ = m β⁻¹ = m k_B T`, i.e. `⟨p²/(2m)⟩ = k_B T / 2`. -/
theorem maxwell_second_moment {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    ∫ p, p ^ 2 * (Real.exp (-β * (p ^ 2 / (2 * m))) / Real.sqrt (2 * π * m / β)) = m * β⁻¹ := by
  sorry

/-! ### `n` degrees of freedom -/

/-- The Hamiltonian `H(q, p) = ‖p‖²/(2m) + U(q)` on `ℝⁿ × ℝⁿ` (all masses equal to `m`). -/
noncomputable def langevinHamiltonianEuclid {n : ℕ} (m : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p‖ ^ 2 / (2 * m) + U q

/-- The Gibbs phase-space density `exp(−β H(q, p))` on `ℝⁿ × ℝⁿ`, unnormalized. -/
noncomputable def langevinGibbsEuclid {n : ℕ} (m β : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-β * langevinHamiltonianEuclid m U q p)

/-- The Kramers–Fokker–Planck operator on `ℝⁿ × ℝⁿ`,
`L*ρ = ∑ᵢ [−(pᵢ/m) ∂_{qᵢ} ρ + ∂ᵢU ∂_{pᵢ} ρ + γ ∂_{pᵢ}(pᵢ ρ) + γ m β⁻¹ ∂²_{pᵢ} ρ]`; the partial
derivatives are Fréchet derivatives of the `q`- and `p`-slices along the standard basis vectors
`eᵢ = EuclideanSpace.single i 1`. -/
noncomputable def kramersOpEuclid {n : ℕ} (m γ β : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    (-(p i / m) * fderiv ℝ (fun q' => ρ q' p) q (EuclideanSpace.single i 1) +
      fderiv ℝ U q (EuclideanSpace.single i 1) *
        fderiv ℝ (fun p' => ρ q p') p (EuclideanSpace.single i 1) +
      γ * fderiv ℝ (fun p' => p' i * ρ q p') p (EuclideanSpace.single i 1) +
      γ * m * β⁻¹ * fderiv ℝ (fun p' => fderiv ℝ (fun p'' => ρ q p'') p'
        (EuclideanSpace.single i 1)) p (EuclideanSpace.single i 1))

/-- **The Gibbs density is stationary for Langevin dynamics on `ℝⁿ`.** For a differentiable
potential on `ℝⁿ`, `m ≠ 0`, `β ≠ 0` and any friction `γ`, the `n`-dimensional
Kramers–Fokker–Planck operator annihilates `exp(−β (‖p‖²/(2m) + U(q)))` at every phase-space
point. -/
theorem kramersOpEuclid_langevinGibbs_eq_zero {n : ℕ} {m β : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0)
    (γ : ℝ) {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U)
    (q p : EuclideanSpace ℝ (Fin n)) :
    kramersOpEuclid m γ β U (langevinGibbsEuclid m β U) q p = 0 := by
  sorry

end Coelestis.ClassicalDynamics

