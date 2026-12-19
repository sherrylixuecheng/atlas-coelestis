import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EL-26 · Skin depth in a good conductor (statement)

**Theory.** A time-harmonic plane wave enters a homogeneous ohmic conductor filling the half-space
`z > 0`. Convention: physical fields are `E(z, t) = Re(E(z) e^{−iωt}) x̂` and
`H(z, t) = Re(H(z) e^{−iωt}) ŷ` with complex amplitudes (phasors) `E(z)`, `H(z)`, so `∂_t ↦ −iω`.
For this ansatz Faraday's law `curl E = −μ ∂_t H` reads `E′ = iωμ H`, and Ampère's law with the
displacement current neglected (`σ ≫ ωε`), `curl H = σ E`, reads `−H′ = σ E`; together they give the
diffusion (quasi-static Helmholtz) equation `E″ = −iωμσ E`. With the skin depth
`δ = √(2/(μσω))` and `k = (1 + i)/δ` one has `k² = iμσω`, and

* `E(z) = E₀ e^{ikz} = E₀ e^{−(1−i)z/δ}` solves the diffusion equation; `|E(z)| = |E₀| e^{−z/δ}` and
  the real field at depth `z` is the surface field delayed by phase `z/δ`, attenuated by `e^{−z/δ}`;
* every solution in `z > 0` is `A e^{ikz} + B e^{−ikz}`, and boundedness in the conductor forces
  `B = 0`, so the penetrating wave is unique up to its amplitude;
* `H = E′/(iωμ)` satisfies both Maxwell equations, and the surface impedance is
  `Z_s = E(0)/H(0) = (1 − i)/(σδ)`. The catalogue's `(1 − i)` is the sign of the `e^{−iωt}`
  convention; with `e^{+iωt}` every phasor is conjugated and `Z_s = (1 + i)/(σδ)`;
* the real fields satisfy `∂_z e = −μ ∂_t h`, `−∂_z h = σ e` and `∂_z² e = μσ ∂_t e`;
* keeping the displacement current, `k² = μεω² + iμσω`; the root
  `k(ε) = ((1 + i)/δ)(1 − iωε/σ)^{1/2}` (principal square root) satisfies this relation and tends
  to `(1 + i)/δ` as `ε → 0`, i.e. in the good-conductor limit `ωε/σ → 0` at fixed `μ, σ, ω`.

**Setting and assumptions.** SI units; `μ, σ, ω > 0` real (constant, isotropic, ohmic `J = σE`),
phasors `ℂ`-valued functions of the depth `z ∈ ℝ`. Plane-wave geometry (fields depend on `z` only,
`E ∥ x̂`, `H ∥ ŷ`) is built into the one-dimensional equations, which are hypotheses (EL-26.7) or
are checked for the constructed solution (EL-26.8, EL-26.9); the uniqueness theorem EL-26.6 assumes
the diffusion equation and boundedness only on the open half-line `z > 0`. The quasi-static
approximation is the explicit omission of `−iωε E` from Ampère's law; EL-26.10 is the only place
where `ε` enters.

**Not covered here.** Derivation of the one-dimensional phasor equations from the three-dimensional
vector Maxwell equations (EL-05) and of `div E = 0` inside the conductor; the boundary-value problem
at `z = 0` (matching to the incident and reflected waves in vacuum, transmission coefficient,
reflectance `1 − R ≈ 2δ/λ`-type results); power dissipation per unit area `|H|² Re Z_s / 2`; that
the exact root has positive imaginary part and quantitative error bounds for `k(ε) − (1 + i)/δ`;
anomalous skin effect, non-ohmic or dispersive `σ(ω)`, curved conductors and finite thickness.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/SkinDepth.lean` under the same names. Catalogue id
EL-26 (propositions EL-26.1 – EL-26.10).
-/

namespace Coelestis.Electromagnetism

open Complex Filter Topology

/-- The skin depth `δ = √(2/(μσω))`. -/
noncomputable def skinDepth (μ σ ω : ℝ) : ℝ := Real.sqrt (2 / (μ * σ * ω))

/-- The quasi-static wavenumber `k = (1 + i)/δ` in the conductor. -/
noncomputable def skinWavenumber (δ : ℝ) : ℂ := (1 + I) / (δ : ℂ)

/-- The penetrating field amplitude `E(z) = E₀ e^{−(1−i)z/δ}`. -/
noncomputable def skinField (E₀ : ℂ) (δ z : ℝ) : ℂ := E₀ * cexp (-(1 - I) * (z : ℂ) / (δ : ℂ))

/-- The magnetic amplitude from Faraday's law `E′ = iωμ H`: `H(z) = E′(z)/(iωμ)`, where
`E′ = ik E` (EL-26.2). -/
noncomputable def skinMagnetic (μ ω : ℝ) (E₀ : ℂ) (δ z : ℝ) : ℂ :=
  I * skinWavenumber δ * skinField E₀ δ z / (I * (ω : ℂ) * (μ : ℂ))

/-- The surface impedance `Z_s = (1 − i)/(σδ)` (convention `e^{−iωt}`). -/
noncomputable def surfaceImpedance (σ δ : ℝ) : ℂ := (1 - I) / ((σ : ℂ) * (δ : ℂ))

/-- The real time-domain field of a phasor: `Re(F e^{−iωt})`. -/
noncomputable def realField (ω : ℝ) (F : ℂ) (t : ℝ) : ℝ := (F * cexp (-(I * (ω : ℂ) * (t : ℂ)))).re

/-- The root of the full dispersion relation `k² = μεω² + iμσω` (displacement current kept),
written as `k = ((1 + i)/δ) (1 − iωε/σ)^{1/2}` with the principal square root. -/
noncomputable def exactWavenumber (μ ε σ ω : ℝ) : ℂ :=
  skinWavenumber (skinDepth μ σ ω) * (1 - I * ((ω * ε / σ : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

/-- EL-26.1 · The wavenumber `k = (1 + i)/δ` satisfies `k² = iμσω`, the quasi-static dispersion
relation, and `δ > 0`. -/
theorem skinWavenumber_sq {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) :
    0 < skinDepth μ σ ω ∧
      skinWavenumber (skinDepth μ σ ω) ^ 2 = I * ((μ * σ * ω : ℝ) : ℂ) := by
  sorry

/-- EL-26.2 · The penetrating field `E(z) = E₀ e^{−(1−i)z/δ}` satisfies `E′ = ik E` and solves the
diffusion equation `E″ = −iμσω E` for `δ = √(2/(μσω))`. -/
theorem skinField_solves {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) (E₀ : ℂ) (z : ℝ) :
    HasDerivAt (skinField E₀ (skinDepth μ σ ω))
        (I * skinWavenumber (skinDepth μ σ ω) * skinField E₀ (skinDepth μ σ ω) z) z ∧
      HasDerivAt (fun y => I * skinWavenumber (skinDepth μ σ ω) * skinField E₀ (skinDepth μ σ ω) y)
        (-(I * ((μ * σ * ω : ℝ) : ℂ)) * skinField E₀ (skinDepth μ σ ω) z) z := by
  sorry

/-- EL-26.3 · Exponential decay: `|E(z)| = |E₀| e^{−z/δ}`. -/
theorem norm_skinField (E₀ : ℂ) (δ z : ℝ) :
    ‖skinField E₀ δ z‖ = ‖E₀‖ * Real.exp (-z / δ) := by
  sorry

/-- EL-26.4 · Attenuation with phase lag `z/δ`: the real field at depth `z` is the surface field,
damped by `e^{−z/δ}` and delayed by `z/(ωδ)` (phase `z/δ`):
`Re(E(z) e^{−iωt}) = e^{−z/δ} Re(E₀ e^{−iω(t − z/(ωδ))})`. -/
theorem realField_skinField (E₀ : ℂ) {δ ω : ℝ} (hω : ω ≠ 0) (z t : ℝ) :
    realField ω (skinField E₀ δ z) t =
      Real.exp (-z / δ) * realField ω E₀ (t - z / (ω * δ)) := by
  sorry

/-- EL-26.5 · General solution of `f″ = −k² f` (`k ≠ 0`, `f : ℝ → ℂ`) in the conductor `z > 0`:
`f(z) = A e^{ikz} + B e^{−ikz}`. -/
theorem helmholtz_general_solution {k : ℂ} (hk : k ≠ 0) {f f' : ℝ → ℂ}
    (hf : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hf' : ∀ z, 0 < z → HasDerivAt f' (-(k ^ 2) * f z) z) :
    ∃ A B : ℂ, ∀ z : ℝ, 0 < z → f z = A * cexp (I * k * z) + B * cexp (-(I * k) * z) := by
  sorry

/-- EL-26.6 · Uniqueness of the penetrating wave: a solution of `E″ = −iμσω E` in the conductor
`z > 0` that stays bounded there is `E(z) = E₀ e^{−(1−i)z/δ}` for some constant `E₀`, i.e. the
growing mode `e^{(1−i)z/δ}` is excluded. -/
theorem bounded_solution_eq_skinField {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω)
    {f f' : ℝ → ℂ} (hf : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hf' : ∀ z, 0 < z → HasDerivAt f' (-(I * ((μ * σ * ω : ℝ) : ℂ)) * f z) z)
    (hBounded : ∃ M, ∀ z, 0 < z → ‖f z‖ ≤ M) :
    ∃ E₀ : ℂ, ∀ z, 0 < z → f z = skinField E₀ (skinDepth μ σ ω) z := by
  sorry

/-- EL-26.7 · Maxwell equations reduce to the diffusion equation: if the phasors satisfy Faraday's
law `E′ = iωμ H` and, at `z`, the quasi-static Ampère law `−H′ = σ E` (displacement current
neglected), then `E″(z) = −iωμσ E(z)`. -/
theorem diffusion_of_maxwell {μ σ ω : ℝ} {E H : ℝ → ℂ} (z : ℝ)
    (hFaraday : ∀ y, HasDerivAt E (I * (ω : ℂ) * (μ : ℂ) * H y) y)
    {H' : ℂ} (hH : HasDerivAt H H' z) (hAmpere : -H' = (σ : ℂ) * E z) :
    HasDerivAt (deriv E) (-(I * ((μ * σ * ω : ℝ) : ℂ)) * E z) z := by
  sorry

/-- EL-26.8 · The magnetic field and the surface impedance: `H = E′/(iωμ)` satisfies Faraday's law
and the quasi-static Ampère law `−H′ = σ E`, and `Z_s = E(0)/H(0) = (1 − i)/(σδ)` for `E₀ ≠ 0`
(convention `e^{−iωt}`; with `e^{+iωt}` it is the conjugate `(1 + i)/(σδ)`). -/
theorem surfaceImpedance_eq {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) {E₀ : ℂ}
    (hE₀ : E₀ ≠ 0) :
    (∀ z, HasDerivAt (skinField E₀ (skinDepth μ σ ω))
        (I * (ω : ℂ) * (μ : ℂ) * skinMagnetic μ ω E₀ (skinDepth μ σ ω) z) z) ∧
      (∀ z, HasDerivAt (skinMagnetic μ ω E₀ (skinDepth μ σ ω))
        (-((σ : ℂ) * skinField E₀ (skinDepth μ σ ω) z)) z) ∧
      skinField E₀ (skinDepth μ σ ω) 0 / skinMagnetic μ ω E₀ (skinDepth μ σ ω) 0 =
        surfaceImpedance σ (skinDepth μ σ ω) := by
  sorry

/-- The real electric field `e(z, t) = Re(E(z) e^{−iωt})` (along `x̂`) of the skin-effect wave. -/
noncomputable def skinE (μ σ ω : ℝ) (E₀ : ℂ) (z t : ℝ) : ℝ :=
  realField ω (skinField E₀ (skinDepth μ σ ω) z) t

/-- The real magnetic field `h(z, t) = Re(H(z) e^{−iωt})` (along `ŷ`) of the skin-effect wave. -/
noncomputable def skinH (μ σ ω : ℝ) (E₀ : ℂ) (z t : ℝ) : ℝ :=
  realField ω (skinMagnetic μ ω E₀ (skinDepth μ σ ω) z) t

/-- EL-26.9 · Time domain: the real fields `e(z,t) = Re(E(z) e^{−iωt})`, `h(z,t) = Re(H(z) e^{−iωt})`
of the skin-effect solution satisfy Faraday's law `∂_z e = −μ ∂_t h`, the quasi-static Ampère law
`−∂_z h = σ e`, and the diffusion equation `∂_z² e = μσ ∂_t e`. -/
theorem realField_maxwell {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) (E₀ : ℂ)
    (z t : ℝ) :
    (∃ ez ht, HasDerivAt (fun y => skinE μ σ ω E₀ y t) ez z ∧
        HasDerivAt (skinH μ σ ω E₀ z) ht t ∧ ez = -(μ * ht)) ∧
      (∃ hz, HasDerivAt (fun y => skinH μ σ ω E₀ y t) hz z ∧ -hz = σ * skinE μ σ ω E₀ z t) ∧
      (∃ ez : ℝ → ℝ, (∀ y, HasDerivAt (fun y => skinE μ σ ω E₀ y t) (ez y) y) ∧
        ∃ ezz et, HasDerivAt ez ezz z ∧ HasDerivAt (skinE μ σ ω E₀ z) et t ∧
          ezz = μ * σ * et) := by
  sorry

/-- EL-26.10 · Displacement current restored: `k(ε) = ((1 + i)/δ) (1 − iωε/σ)^{1/2}` satisfies the
exact dispersion relation `k² = μεω² + iμσω`, and `k(ε) → (1 + i)/δ` as `ε → 0` (the good-conductor
limit `ωε/σ → 0` at fixed `μ, σ, ω`). -/
theorem exactWavenumber_sq_and_tendsto {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω)
    (ε : ℝ) :
    exactWavenumber μ ε σ ω ^ 2 = ((μ * ε * ω ^ 2 : ℝ) : ℂ) + I * ((μ * σ * ω : ℝ) : ℂ) ∧
      Tendsto (fun ε => exactWavenumber μ ε σ ω) (𝓝 0)
        (𝓝 (skinWavenumber (skinDepth μ σ ω))) := by
  sorry

end Coelestis.Electromagnetism
