import Mathlib
import Stoodfast.Physics.StatMech.Oscillator

/-!
# Grüneisen relation for a finite-mode quasi-harmonic solid (new SS entry, statement)

**Theory.** A solid is modelled by finitely many independent quantum harmonic modes whose
frequencies depend on the volume. Its Helmholtz free energy is the quasi-harmonic sum

  F(T, V) = F₀(V) + Σᵢ [ħωᵢ(V)/2 + k T log(1 − exp(−ħωᵢ(V)/(kT)))],

with static (lattice) energy F₀. The pressure is P = −(∂F/∂V)_T. With per-mode heat capacities
cᵢ = k x² eˣ/(eˣ − 1)², x = ħωᵢ/(kT) (Einstein function), total heat capacity C_V = Σ cᵢ, mode
Grüneisen parameters γᵢ = −V ωᵢ'(V)/ωᵢ(V) and the heat-capacity-weighted mean
Γ = Σ γᵢ cᵢ / Σ cᵢ:

* `thermalPressure_eq_gruneisen_mul_heatCapacity`: (∂P/∂T)_V = −∂²F/∂T∂V = Γ C_V / V;
* `expansion_mul_bulkModulus_eq`: on an equilibrium branch V(T) with P(T, V(T)) = p,
  α_V K_T = Γ C_V / V, where α_V = V'(T)/V and K_T = V ∂²F/∂V²;
* `gruneisen_relation`: if moreover K_T > 0 (mechanical stability), α_V = Γ C_V / (V K_T).

**Conventions.** Following gap audit E §3.5(d): C_V is the total (extensive) heat capacity of the
modes, P and K_T are derived from the same extensive F, so the relation carries the explicit
factor 1/V; γᵢ is positive when a mode softens on expansion. The physical constants ħ and k are
explicit positive reals. The model is the quasi-harmonic approximation: frequencies depend on V
only, not on T, and there is no anharmonic or electronic contribution.

**Assumptions (explicit hypotheses).** `hħ`, `hk`: positive constants; `hT`/`hT₀`: positive
temperature; `hV`/`hV₀`: positive volume; `hωPos`: positive mode frequencies; `hωDiff`,
`hF₀Diff`: differentiable frequencies and static energy (at the volume, or on an open set `U`
around the branch volume for the branch theorems); `hω₂`, `hF₀₂`: the derivatives ωᵢ' and F₀'
are differentiable at the branch volume; `hBranch`: the branch V(T) is differentiable at T₀;
`hEquil`: P(T, V(T)) = p for T near T₀; `hStable`: K_T > 0. The implicit-function step is not
proved: existence and differentiability of the branch are hypotheses, and stability is not used
for the division-free identity.

**Proof sketch.** Differentiating the log term gives (∂F/∂V)_T = F₀' + Σ (ωᵢ'/ωᵢ) Eᵢ with
Eᵢ = ħωᵢ(1/2 + 1/(e^{x} − 1)) Planck's mean oscillator energy; its temperature derivative is
cᵢ (Stoodfast's `hasDerivAt_meanEnergy_T`). Hence (∂P/∂T)_V = −Σ (ωᵢ'/ωᵢ) cᵢ = Σ γᵢ cᵢ / V.
For the branch, ∂F/∂V is jointly differentiable in (T, V), so the chain rule along
T ↦ (T, V(T)) applied to the constant −p gives F_VT + V' F_VV = 0, i.e. V' F_VV = Γ C_V / V.

**Reused.** `Stoodfast.Physics.StatMech.Oscillator.einsteinFn`, `planckOcc`, `meanEnergy_eq`,
`hasDerivAt_meanEnergy_T` (SM-07 Einstein oscillator).

**Not covered.** The thermodynamic limit or a phonon continuum (Debye model), anharmonic
corrections, temperature-dependent frequencies, the implicit-function construction of the
branch, the reference result Γ = α_V K_T / C_V as an upstream import, and the numerical
known answer 3.746577 of gap audit E §3.5(d) (the tests use exact single-mode answers).

Source: Grüneisen 1912, Ann. Phys. 344, 257, doi 10.1002/andp.19123441202 (recorded as
Crossref-verified in gap audit E; catalogue `ref` still to be added).
Catalogue id: SS-46. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open Stoodfast.Physics.StatMech.Oscillator (einsteinFn planckOcc)

namespace Coelestis.SolidState

variable {n : ℕ}

/-- Quasi-harmonic Helmholtz free energy
`F(T, V) = F₀(V) + Σᵢ [ħωᵢ(V)/2 + k T log(1 − exp(−ħωᵢ(V)/(kT)))]`. -/
def qhFreeEnergy (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  F₀ V + ∑ i, (ħ * ω i V / 2 + k * T * Real.log (1 - Real.exp (-(ħ * ω i V) / (k * T))))

/-- Pressure `P(T, V) = −(∂F/∂V)_T`. -/
def qhPressure (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  -deriv (qhFreeEnergy ħ k F₀ ω T) V

/-- Heat capacity of mode `i`: `cᵢ = k x² eˣ/(eˣ − 1)²` with `x = ħωᵢ(V)/(kT)`. -/
def modeHeatCapacity (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) (i : Fin n) : ℝ :=
  k * einsteinFn (ħ * ω i V / (k * T))

/-- Total (extensive) heat capacity at constant volume, `C_V = Σᵢ cᵢ`. -/
def qhHeatCapacity (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  ∑ i, modeHeatCapacity ħ k ω T V i

/-- Mode Grüneisen parameter `γᵢ = −V ωᵢ'(V)/ωᵢ(V) = −d log ωᵢ / d log V`. -/
def modeGruneisen (ω : Fin n → ℝ → ℝ) (V : ℝ) (i : Fin n) : ℝ :=
  -V * deriv (ω i) V / ω i V

/-- Heat-capacity-weighted Grüneisen parameter `Γ = Σᵢ γᵢ cᵢ / Σᵢ cᵢ`. -/
def qhGruneisen (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  (∑ i, modeGruneisen ω V i * modeHeatCapacity ħ k ω T V i) / qhHeatCapacity ħ k ω T V

/-- Isothermal bulk modulus `K_T = −V (∂P/∂V)_T = V (∂²F/∂V²)_T`. -/
def qhBulkModulus (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  V * deriv (deriv (qhFreeEnergy ħ k F₀ ω T)) V

/-- Volumetric thermal expansion coefficient `α_V = V'(T)/V(T)` along a branch `V(T)`. -/
def volumetricExpansion (Vb : ℝ → ℝ) (T : ℝ) : ℝ :=
  deriv Vb T / Vb T

/-- **Thermal-pressure coefficient.** At fixed volume, `(∂P/∂T)_V = −∂²F/∂T∂V = Γ C_V / V`. -/
theorem thermalPressure_eq_gruneisen_mul_heatCapacity {ħ k T V : ℝ} {F₀ : ℝ → ℝ}
    {ω : Fin n → ℝ → ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hT : 0 < T) (hV : 0 < V)
    (hωPos : ∀ i, 0 < ω i V) (hωDiff : ∀ i, DifferentiableAt ℝ (ω i) V)
    (hF₀Diff : DifferentiableAt ℝ F₀ V) :
    HasDerivAt (fun T' => qhPressure ħ k F₀ ω T' V)
      (qhGruneisen ħ k ω T V * qhHeatCapacity ħ k ω T V / V) T := by
  sorry

/-- **Grüneisen relation, division-free form.** On an equilibrium branch `V(T)` with
`P(T, V(T)) = p` near `T₀`, `α_V K_T = Γ C_V / V` at `T₀`. -/
theorem expansion_mul_bulkModulus_eq {ħ k p T₀ : ℝ} {F₀ : ℝ → ℝ} {ω : Fin n → ℝ → ℝ}
    {Vb : ℝ → ℝ} {U : Set ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hT₀ : 0 < T₀) (hV₀ : 0 < Vb T₀)
    (hU : IsOpen U) (hVbU : Vb T₀ ∈ U) (hωPos : ∀ i, ∀ V ∈ U, 0 < ω i V)
    (hωDiff : ∀ i, ∀ V ∈ U, DifferentiableAt ℝ (ω i) V)
    (hF₀Diff : ∀ V ∈ U, DifferentiableAt ℝ F₀ V)
    (hω₂ : ∀ i, DifferentiableAt ℝ (deriv (ω i)) (Vb T₀))
    (hF₀₂ : DifferentiableAt ℝ (deriv F₀) (Vb T₀)) (hBranch : DifferentiableAt ℝ Vb T₀)
    (hEquil : ∀ᶠ T in 𝓝 T₀, qhPressure ħ k F₀ ω T (Vb T) = p) :
    volumetricExpansion Vb T₀ * qhBulkModulus ħ k F₀ ω T₀ (Vb T₀) =
      qhGruneisen ħ k ω T₀ (Vb T₀) * qhHeatCapacity ħ k ω T₀ (Vb T₀) / Vb T₀ := by
  sorry

/-- **Grüneisen relation.** On a mechanically stable equilibrium branch (`K_T > 0`),
`α_V = Γ C_V / (V K_T)`. -/
theorem gruneisen_relation {ħ k p T₀ : ℝ} {F₀ : ℝ → ℝ} {ω : Fin n → ℝ → ℝ}
    {Vb : ℝ → ℝ} {U : Set ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hT₀ : 0 < T₀) (hV₀ : 0 < Vb T₀)
    (hU : IsOpen U) (hVbU : Vb T₀ ∈ U) (hωPos : ∀ i, ∀ V ∈ U, 0 < ω i V)
    (hωDiff : ∀ i, ∀ V ∈ U, DifferentiableAt ℝ (ω i) V)
    (hF₀Diff : ∀ V ∈ U, DifferentiableAt ℝ F₀ V)
    (hω₂ : ∀ i, DifferentiableAt ℝ (deriv (ω i)) (Vb T₀))
    (hF₀₂ : DifferentiableAt ℝ (deriv F₀) (Vb T₀)) (hBranch : DifferentiableAt ℝ Vb T₀)
    (hEquil : ∀ᶠ T in 𝓝 T₀, qhPressure ħ k F₀ ω T (Vb T) = p)
    (hStable : 0 < qhBulkModulus ħ k F₀ ω T₀ (Vb T₀)) :
    volumetricExpansion Vb T₀ =
      qhGruneisen ħ k ω T₀ (Vb T₀) * qhHeatCapacity ħ k ω T₀ (Vb T₀) /
        (Vb T₀ * qhBulkModulus ħ k F₀ ω T₀ (Vb T₀)) := by
  sorry

end Coelestis.SolidState
