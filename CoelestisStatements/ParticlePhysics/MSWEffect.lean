import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# PP-23 · MSW effect: matter-enhanced two-flavour mixing and the resonance condition (statement)

**Theory.** In matter, coherent forward scattering of `ν_e` on electrons through the charged
current adds the potential `V = √2 G_F N_e` to the `ν_e` diagonal entry of the flavour-basis
Hamiltonian (Wolfenstein; Mikheyev–Smirnov). For two flavours (`0 = e`, `1 = μ`) with vacuum
mixing angle `θ` (`ν_e = cos θ ν₁ + sin θ ν₂`, as in PP-05), `Δm² = m₂² - m₁²` and energy `E`,
the effective Hamiltonian, after dropping the multiple of the identity common to both flavours,
is
`H = (Δm²/(4E)) [[-cos 2θ, sin 2θ], [sin 2θ, cos 2θ]] + diag(√2 G_F N_e, 0)`.
With `A = 2√2 G_F N_e E` it is diagonalized by a rotation through the matter angle `θ_m`, with
`sin² 2θ_m = sin² 2θ / ((cos 2θ - A/Δm²)² + sin² 2θ)`, eigenvalues
`√2 G_F N_e / 2 ∓ Δm²_m / (4E)` and effective splitting
`Δm²_m = Δm² √((cos 2θ - A/Δm²)² + sin² 2θ)`. Mixing is maximal (`sin² 2θ_m = 1`) exactly at the
resonance `A = Δm² cos 2θ`, and `A = 0` gives back the vacuum quantities.

**Setting and conventions.** Real symmetric `2 × 2` matrices over `ℝ` indexed by `Fin 2`;
`ħ = c = 1`; all parameters `θ, Δm², E, G_F, N_e` are arbitrary reals, with the hypotheses stated
where they are used: `E ≠ 0` and `Δm² ≠ 0` (so `A/Δm²` is the physical ratio), and
`(cos 2θ - A/Δm²)² + sin² 2θ > 0` (the only case where `θ_m` is determined; it fails only for
`sin 2θ = 0` at `A = Δm² cos 2θ`, where the two levels cross). The dropped identity part is made
explicit in `mswHamiltonian_convention`: `R(θ) diag(m₁², m₂²)/(2E) R(θ)ᵀ + diag(V, 0)` equals `H`
plus `(m₁² + m₂²)/(4E)` times the identity (the neutral-current potential, common to `ν_e` and
`ν_μ`, would also only add a multiple of the identity and is omitted). The matter angle is defined
as `θ_m = ½ arg((cos 2θ - A/Δm²) + i sin 2θ) ∈ (-π/2, π/2]` with Mathlib's `Complex.arg`, and
`Δm²_m` is signed like `Δm²` (for `Δm² > 0` it is the positive level splitting times `2E`).

**Not covered here.** Varying electron density, adiabatic conversion and level crossing
(Landau–Zener, ES-09); three flavours, CP phases and the full PMNS matrix; the oscillation
probability in matter (the propagation step is PP-05 with `θ → θ_m`, `Δm² → Δm²_m`); the derivation
of `V = √2 G_F N_e` from the four-fermion interaction and the ultrarelativistic reduction to the
`2 × 2` Hamiltonian; antineutrinos (`V → -V`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ParticlePhysics/MSWEffect.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PP-23
(propositions PP-23.1–PP-23.9).
-/

namespace Coelestis.ParticlePhysics

open Matrix Real

/-- The real two-flavour rotation `R(φ) = [[cos φ, sin φ], [-sin φ, cos φ]]`. Its columns are the
eigenstates written in the flavour basis (`0 = e`, `1 = μ`): `ν₁ = cos φ ν_e - sin φ ν_μ`,
`ν₂ = sin φ ν_e + cos φ ν_μ`; equivalently `ν_e = cos φ ν₁ + sin φ ν₂` as in PP-05. -/
noncomputable def mswRotation (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ]

/-- The charged-current matter potential of the electron neutrino, `V = √2 G_F N_e`. -/
noncomputable def ccPotential (GF Ne : ℝ) : ℝ := √2 * GF * Ne

/-- The Wolfenstein matter term `A = 2√2 G_F N_e E` (same units as `Δm²`). -/
noncomputable def mswA (GF Ne E : ℝ) : ℝ := 2 * √2 * GF * Ne * E

/-- The two-flavour effective Hamiltonian in matter, in the flavour basis, with the part
proportional to the identity common to both flavours dropped:
`H = (Δm²/(4E)) [[-cos 2θ, sin 2θ], [sin 2θ, cos 2θ]] + diag(√2 G_F N_e, 0)`. -/
noncomputable def mswHamiltonian (θ Δm2 E GF Ne : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Δm2 / (4 * E)) • !![-Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), Real.cos (2 * θ)] +
    diagonal ![ccPotential GF Ne, 0]

/-- The resonance factor `D = √((cos 2θ - A/Δm²)² + sin² 2θ)`. -/
noncomputable def mswFactor (θ Δm2 A : ℝ) : ℝ :=
  √((Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2)

/-- The mixing angle in matter, `θ_m = ½ arg((cos 2θ - A/Δm²) + i sin 2θ)`. -/
noncomputable def mswAngle (θ Δm2 A : ℝ) : ℝ :=
  Complex.arg ⟨Real.cos (2 * θ) - A / Δm2, Real.sin (2 * θ)⟩ / 2

/-- The effective mass-squared splitting in matter, `Δm²_m = Δm² · D` (signed like `Δm²`). -/
noncomputable def mswSplitting (θ Δm2 A : ℝ) : ℝ := Δm2 * mswFactor θ Δm2 A

/-! ### Results -/

/-- PP-23.9. The convention: the full flavour-basis Hamiltonian `R(θ) diag(m₁², m₂²)/(2E) R(θ)ᵀ +
diag(V, 0)` equals `mswHamiltonian` plus `(m₁² + m₂²)/(4E)` times the identity, with
`Δm² = m₂² - m₁²`; the identity part only contributes a common phase. -/
theorem mswHamiltonian_convention (θ m1sq m2sq E GF Ne : ℝ) :
    mswRotation θ * diagonal ![m1sq / (2 * E), m2sq / (2 * E)] * (mswRotation θ)ᵀ +
        diagonal ![ccPotential GF Ne, 0] =
      mswHamiltonian θ (m2sq - m1sq) E GF Ne + ((m1sq + m2sq) / (4 * E)) • (1 : Matrix _ _ ℝ) := by
  sorry

/-- `A = 2E·V`: the matter term is twice the energy times the charged-current potential. -/
theorem mswA_eq (GF Ne E : ℝ) : mswA GF Ne E = 2 * E * ccPotential GF Ne := by
  sorry

/-- `R(φ)` is orthogonal. -/
theorem mswRotation_orthogonal (φ : ℝ) :
    mswRotation φ * (mswRotation φ)ᵀ = 1 ∧ (mswRotation φ)ᵀ * mswRotation φ = 1 := by
  sorry

/-- PP-23.1. The matter mixing angle: `cos 2θ_m = (cos 2θ - A/Δm²)/D` and
`sin 2θ_m = sin 2θ / D`, whenever `D² > 0`. -/
theorem mswAngle_cos_sin (θ Δm2 A : ℝ)
    (hDenom : 0 < (Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    Real.cos (2 * mswAngle θ Δm2 A) = (Real.cos (2 * θ) - A / Δm2) / mswFactor θ Δm2 A ∧
      Real.sin (2 * mswAngle θ Δm2 A) = Real.sin (2 * θ) / mswFactor θ Δm2 A := by
  sorry

/-- PP-23.2. Matter-enhanced mixing:
`sin² 2θ_m = sin² 2θ / ((cos 2θ - A/Δm²)² + sin² 2θ)`. -/
theorem msw_sin_sq_two_angle (θ Δm2 A : ℝ)
    (hDenom : 0 < (Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    Real.sin (2 * mswAngle θ Δm2 A) ^ 2 =
      Real.sin (2 * θ) ^ 2 / ((Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) := by
  sorry

/-- PP-23.3. Diagonalization: with `A = 2√2 G_F N_e E`, the matter Hamiltonian is
`R(θ_m) diag(λ₁, λ₂) R(θ_m)ᵀ` with `λ₁,₂ = √2 G_F N_e / 2 ∓ Δm²_m / (4E)`. -/
theorem mswHamiltonian_diagonalize (θ Δm2 E GF Ne : ℝ) (hE : E ≠ 0) (hΔm2 : Δm2 ≠ 0)
    (hDenom : 0 < (Real.cos (2 * θ) - mswA GF Ne E / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    mswHamiltonian θ Δm2 E GF Ne =
      mswRotation (mswAngle θ Δm2 (mswA GF Ne E)) *
        diagonal ![ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E),
          ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)] *
        (mswRotation (mswAngle θ Δm2 (mswA GF Ne E)))ᵀ := by
  sorry

/-- PP-23.4. The eigenvectors: `ν₁ᵐ = (cos θ_m, -sin θ_m)` and `ν₂ᵐ = (sin θ_m, cos θ_m)` (flavour
components) are eigenvectors of the matter Hamiltonian with eigenvalues
`√2 G_F N_e / 2 ∓ Δm²_m / (4E)`. -/
theorem mswHamiltonian_mulVec_eigen (θ Δm2 E GF Ne : ℝ) (hE : E ≠ 0) (hΔm2 : Δm2 ≠ 0)
    (hDenom : 0 < (Real.cos (2 * θ) - mswA GF Ne E / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) :
    mswHamiltonian θ Δm2 E GF Ne *ᵥ
        ![Real.cos (mswAngle θ Δm2 (mswA GF Ne E)), -Real.sin (mswAngle θ Δm2 (mswA GF Ne E))] =
      (ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) •
        ![Real.cos (mswAngle θ Δm2 (mswA GF Ne E)), -Real.sin (mswAngle θ Δm2 (mswA GF Ne E))] ∧
    mswHamiltonian θ Δm2 E GF Ne *ᵥ
        ![Real.sin (mswAngle θ Δm2 (mswA GF Ne E)), Real.cos (mswAngle θ Δm2 (mswA GF Ne E))] =
      (ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) •
        ![Real.sin (mswAngle θ Δm2 (mswA GF Ne E)), Real.cos (mswAngle θ Δm2 (mswA GF Ne E))] := by
  sorry

/-- PP-23.5. The effective splitting: `Δm²_m = Δm² √((cos 2θ - A/Δm²)² + sin² 2θ)` and
`(Δm²_m)² = (Δm² cos 2θ - A)² + (Δm² sin 2θ)²`. -/
theorem mswSplitting_eq (θ Δm2 A : ℝ) (hΔm2 : Δm2 ≠ 0) :
    mswSplitting θ Δm2 A =
        Δm2 * √((Real.cos (2 * θ) - A / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2) ∧
      mswSplitting θ Δm2 A ^ 2 =
        (Δm2 * Real.cos (2 * θ) - A) ^ 2 + (Δm2 * Real.sin (2 * θ)) ^ 2 := by
  sorry

/-- PP-23.6. Characteristic polynomial: `det(λ·1 - H) = (λ - λ₁)(λ - λ₂)`, so `λ₁,₂` are the only
eigenvalues, and their gap is `λ₂ - λ₁ = Δm²_m / (2E)`. -/
theorem mswHamiltonian_det_sub (θ Δm2 E GF Ne : ℝ) (hE : E ≠ 0) (hΔm2 : Δm2 ≠ 0) (l : ℝ) :
    Matrix.det (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - mswHamiltonian θ Δm2 E GF Ne) =
        (l - (ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E))) *
          (l - (ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E))) ∧
      (ccPotential GF Ne / 2 + mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) -
          (ccPotential GF Ne / 2 - mswSplitting θ Δm2 (mswA GF Ne E) / (4 * E)) =
        mswSplitting θ Δm2 (mswA GF Ne E) / (2 * E) := by
  sorry

/-- PP-23.7. Resonance: for `Δm² ≠ 0` and `sin 2θ ≠ 0`, mixing in matter is maximal,
`sin² 2θ_m = 1`, exactly when `A = Δm² cos 2θ`; at resonance `Δm²_m = Δm² |sin 2θ|`. -/
theorem msw_resonance (θ Δm2 A : ℝ) (hΔm2 : Δm2 ≠ 0) (hSin : Real.sin (2 * θ) ≠ 0) :
    (Real.sin (2 * mswAngle θ Δm2 A) ^ 2 = 1 ↔ A = Δm2 * Real.cos (2 * θ)) ∧
      (A = Δm2 * Real.cos (2 * θ) → mswSplitting θ Δm2 A = Δm2 * |Real.sin (2 * θ)|) := by
  sorry

/-- PP-23.8. Vacuum limit `A = 0`: `D = 1`, `Δm²_m = Δm²`, `sin² 2θ_m = sin² 2θ`, and
`θ_m = θ` for `θ ∈ (-π/2, π/2]`; the Hamiltonian with `N_e = 0` is
`R(θ) diag(-Δm²/(4E), Δm²/(4E)) R(θ)ᵀ`. -/
theorem msw_vacuum_limit (θ Δm2 E GF : ℝ) :
    mswFactor θ Δm2 0 = 1 ∧ mswSplitting θ Δm2 0 = Δm2 ∧
      Real.sin (2 * mswAngle θ Δm2 0) ^ 2 = Real.sin (2 * θ) ^ 2 ∧
      (θ ∈ Set.Ioc (-(π / 2)) (π / 2) → mswAngle θ Δm2 0 = θ) ∧
      mswHamiltonian θ Δm2 E GF 0 =
        mswRotation θ * diagonal ![-(Δm2 / (4 * E)), Δm2 / (4 * E)] * (mswRotation θ)ᵀ := by
  sorry

end Coelestis.ParticlePhysics
