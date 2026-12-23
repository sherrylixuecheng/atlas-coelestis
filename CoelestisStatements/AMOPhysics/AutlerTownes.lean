import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# AM-18 · AC Stark shift and Autler–Townes splitting of a driven transition (statement)

**Theory.** An atomic transition `|g⟩ ↔ |e⟩` of frequency `ω₀` driven by a classical
monochromatic field of frequency `ω_L` and Rabi frequency `Ω` is described, in the rotating-wave
approximation and in the frame rotating at `ω_L`, by the time-independent Hamiltonian
`H = [[0, Ω/2], [Ω/2, -Δ]]` (`ħ = 1`, basis `0 = |g⟩`, `1 = |e⟩`, detuning `Δ = ω_L - ω₀`).
Its dressed energies are `λ± = (-Δ ± √(Δ² + Ω²))/2`, with dressed states
`|+⟩ = cos θ |g⟩ + sin θ |e⟩`, `|-⟩ = -sin θ |g⟩ + cos θ |e⟩`, with `2θ = arg(Δ + iΩ)`.
For `Δ ≠ 0` the level connected to `|g⟩` as `Ω → 0` is shifted by the AC Stark shift, which equals
`Ω²/(4Δ)` to leading order when `|Δ| ≫ |Ω|` (Autler–Townes 1955). Here "≫" is replaced by the
explicit, everywhere-valid bound `|shift - Ω²/(4Δ)| ≤ Ω⁴/(16|Δ|³)` for `Δ ≠ 0`.
A weak probe from a third level `|a⟩` to the driven level sees the dressed pair as a doublet for `Ω ≠ 0`
(Autler–Townes splitting): the probe absorbs at the two dressed energies, separated by
`√(Δ² + Ω²)` (equal to `|Ω|` on resonance), with weights `cos²θ` and `sin²θ`.

**Setting and conventions.** Real matrices over `ℝ` (the drive phase is absorbed into the basis, so
`Ω` is real; its sign is allowed). `Δ = ω_L - ω₀ > 0` is blue detuning; with this sign the ground
state is pushed up for `Δ > 0` and down for `Δ < 0`. The mixing angle is defined as
`θ = ½ arg(Δ + iΩ)` with Mathlib's `Complex.arg`. The light shift `lightShift Δ Ω` is defined as
`λ₊` for `Δ ≥ 0` and `λ₋` for `Δ < 0` (the dressed energy nearer the bare ground energy `0`;
`lightShift_dressed` proves this). Three-level model (`autlerTownesHamiltonian`): ladder
`|a⟩ (0) – |b⟩ (1) – |c⟩ (2)`, the strong coupling field (detuning `Δ = ω_c - ω_cb`, Rabi
frequency `Ω`) drives `|b⟩ ↔ |c⟩` and is treated in the rotating-wave approximation in the frame
rotating at `ω_c`; `|a⟩` (energy `0`) and `|b⟩` (energy `ω₀`, so `ω₀` is the bare probe transition
frequency) are untouched by that frame change. The same matrix describes a Λ system (probe
`|a⟩ → |b⟩`, coupling `|c⟩ → |b⟩` with `|c⟩` below `|b⟩`) with `Δ` replaced by `-Δ_c`,
`Δ_c = ω_c - ω_bc`; the splitting `√(Δ² + Ω²)` is the same. "Probed" is the definition
`IsProbeLine`: a weak probe coupling `|a⟩ ↔ |b⟩`, treated to first order (Fermi golden rule),
has a line at signed energy difference `ω` from the eigenstate `|a⟩` when some eigenvector `v` of the
probe-free Hamiltonian has energy `H 0 0 + ω` and a nonzero probe matrix element, its `|b⟩`
component `v 1`. Positive-frequency absorption additionally requires `ω > 0`. At `Δ = 0`
and nonzero drive the two dressed states are equal mixtures and choosing `λ₊` for the
light shift is a convention.

**Relation to AM-09.** The imported AM-09 block `detunedBlock δ g = [[-δ, g], [g, δ]]` is the
traceless part: over `ℂ`, `H = -(Δ/2)·1 + detunedBlock (-Δ/2) (Ω/2)` (checked in the tests), so
both describe the same rotating-frame dynamics.

**Not covered here.** Counter-rotating terms and the Bloch–Siegert shift; the derivation of the
rotating-frame Hamiltonian from the laboratory-frame drive (the RWA itself); spontaneous decay,
linewidths and line shapes (the probe lines are defined as positions with nonzero weight, not as
absorption profiles); multi-level light shifts summed over several transitions, tensor light
shifts, and quantized-field (Jaynes–Cummings, AM-11) dressed states; strong probes.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/AutlerTownes.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id AM-18
(propositions AM-18.1–AM-18.8).
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- The rotating-wave Hamiltonian of a two-level atom driven by a classical monochromatic field,
in the frame rotating at the drive frequency, `ħ = 1`, basis `0 = |g⟩`, `1 = |e⟩`:
`H = [[0, Ω/2], [Ω/2, -Δ]]` with detuning `Δ = ω_L - ω₀` and real Rabi frequency `Ω`. -/
noncomputable def drivenHamiltonian (Δ Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Ω / 2; Ω / 2, -Δ]

/-- The generalized Rabi frequency `s = √(Δ² + Ω²)`. -/
noncomputable def generalizedRabi (Δ Ω : ℝ) : ℝ := √(Δ ^ 2 + Ω ^ 2)

/-- The upper dressed energy `λ₊ = (-Δ + √(Δ² + Ω²))/2`. -/
noncomputable def dressedPlus (Δ Ω : ℝ) : ℝ := (-Δ + generalizedRabi Δ Ω) / 2

/-- The lower dressed energy `λ₋ = (-Δ - √(Δ² + Ω²))/2`. -/
noncomputable def dressedMinus (Δ Ω : ℝ) : ℝ := (-Δ - generalizedRabi Δ Ω) / 2

/-- The dressed-state mixing angle `θ = ½ arg(Δ + iΩ)`. -/
noncomputable def drivenMixingAngle (Δ Ω : ℝ) : ℝ := Complex.arg ⟨Δ, Ω⟩ / 2

/-- The AC Stark (light) shift of the ground state: for `Δ ≠ 0` the dressed energy that tends to
the bare ground energy `0` as `Ω → 0`, namely `λ₊` for `Δ > 0` and `λ₋` for `Δ < 0`. At `Δ = 0`
and nonzero drive the states are equal mixtures and the choice `λ₊` is a convention. -/
noncomputable def lightShift (Δ Ω : ℝ) : ℝ :=
  if 0 ≤ Δ then dressedPlus Δ Ω else dressedMinus Δ Ω

/-- The three-level Autler–Townes Hamiltonian (ladder), `ħ = 1`, basis `0 = |a⟩` (probe lower level,
energy `0`), `1 = |b⟩` (probed level, energy `ω₀`), `2 = |c⟩` (coupled to `|b⟩` by the strong field,
in the frame rotating at the coupling frequency, energy `ω₀ - Δ`), coupling `Ω/2` between
`|b⟩` and `|c⟩`; the weak probe is not part of `H`. -/
noncomputable def autlerTownesHamiltonian (ω₀ Δ Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, ω₀, Ω / 2; 0, Ω / 2, ω₀ - Δ]

/-- A weak probe coupling `|0⟩ ↔ |1⟩` has a line at signed energy difference `ω` from
`|0⟩` (energy `H 0 0`) when some eigenvector `v` of `H` has energy `H 0 0 + ω` and a
nonzero probe matrix element `v 1`. For absorption at positive frequency require `ω > 0`;
the first-order line weight for a normalized vector is proportional to `|v 1|²`. -/
def IsProbeLine (H : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ) : Prop :=
  ∃ v : Fin 3 → ℝ, H *ᵥ v = (H 0 0 + ω) • v ∧ v 1 ≠ 0

/-! ### Results -/

/-- AM-18.1. Dressed energies: `det(λ·1 - H) = (λ - λ₊)(λ - λ₋)` with
`λ± = (-Δ ± √(Δ² + Ω²))/2`; their sum is `-Δ`, their product `-Ω²/4` and their difference
the generalized Rabi frequency `√(Δ² + Ω²)`. -/
theorem drivenHamiltonian_det_sub (Δ Ω l : ℝ) :
    Matrix.det (l • (1 : Matrix (Fin 2) (Fin 2) ℝ) - drivenHamiltonian Δ Ω) =
        (l - dressedPlus Δ Ω) * (l - dressedMinus Δ Ω) ∧
      dressedPlus Δ Ω + dressedMinus Δ Ω = -Δ ∧
      dressedPlus Δ Ω * dressedMinus Δ Ω = -(Ω ^ 2 / 4) ∧
      dressedPlus Δ Ω - dressedMinus Δ Ω = generalizedRabi Δ Ω := by
  sorry

/-- AM-18.2. The mixing angle: for `(Δ, Ω) ≠ 0`, `cos 2θ = Δ/s`, `sin 2θ = Ω/s`, and the bare-state
populations of the upper dressed state are `cos²θ = (1 + Δ/s)/2` (ground) and
`sin²θ = (1 - Δ/s)/2` (excited), `s = √(Δ² + Ω²)`. -/
theorem drivenMixingAngle_cos_sin (Δ Ω : ℝ) (hNonzero : 0 < Δ ^ 2 + Ω ^ 2) :
    Real.cos (2 * drivenMixingAngle Δ Ω) = Δ / generalizedRabi Δ Ω ∧
      Real.sin (2 * drivenMixingAngle Δ Ω) = Ω / generalizedRabi Δ Ω ∧
      Real.cos (drivenMixingAngle Δ Ω) ^ 2 = (1 + Δ / generalizedRabi Δ Ω) / 2 ∧
      Real.sin (drivenMixingAngle Δ Ω) ^ 2 = (1 - Δ / generalizedRabi Δ Ω) / 2 := by
  sorry

/-- AM-18.3. Dressed eigenvectors: `|+⟩ = cos θ |g⟩ + sin θ |e⟩` and `|-⟩ = -sin θ |g⟩ + cos θ |e⟩`,
with `θ = ½ arg(Δ + iΩ)`, are eigenvectors of `H` with energies `λ₊` and `λ₋`. -/
theorem drivenHamiltonian_mulVec_eigen (Δ Ω : ℝ) :
    drivenHamiltonian Δ Ω *ᵥ
        ![Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] =
      dressedPlus Δ Ω •
        ![Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] ∧
    drivenHamiltonian Δ Ω *ᵥ
        ![-Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] =
      dressedMinus Δ Ω •
        ![-Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] := by
  sorry

/-- AM-18.4. Resonance `Δ = 0`: the dressed energies are `±|Ω|/2`, the splitting is `|Ω|`, and for
`Ω > 0` the mixing angle is `π/4` (equal superpositions). Off resonance the splitting
`√(Δ² + Ω²)` is never smaller than `|Ω|`, with equality only at `Δ = 0`. -/
theorem driven_resonance (Δ Ω : ℝ) :
    dressedPlus 0 Ω = |Ω| / 2 ∧ dressedMinus 0 Ω = -(|Ω| / 2) ∧ generalizedRabi 0 Ω = |Ω| ∧
      (0 < Ω → drivenMixingAngle 0 Ω = Real.pi / 4) ∧
      |Ω| ≤ generalizedRabi Δ Ω ∧ (generalizedRabi Δ Ω = |Ω| ↔ Δ = 0) := by
  sorry

/-- AM-18.5. The ground-state light shift is a dressed energy, the one closer to the bare ground
energy `0`; the excited level is shifted by the opposite amount, its dressed energy being
`-Δ - lightShift`. -/
theorem lightShift_dressed (Δ Ω : ℝ) :
    Matrix.det (lightShift Δ Ω • (1 : Matrix (Fin 2) (Fin 2) ℝ) - drivenHamiltonian Δ Ω) = 0 ∧
      Matrix.det ((-Δ - lightShift Δ Ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        drivenHamiltonian Δ Ω) = 0 ∧
      |lightShift Δ Ω| ≤ |-Δ - lightShift Δ Ω| := by
  sorry

/-- AM-18.6. AC Stark shift with an explicit error bound: for every `Δ ≠ 0` and every `Ω`,
`|lightShift - Ω²/(4Δ)| ≤ Ω⁴/(16|Δ|³)` and `|lightShift| ≤ Ω²/(4|Δ|)`. Hence the light shift is
`Ω²/(4Δ)` to leading order in `Ω/Δ` (positive for blue detuning `Δ > 0`, negative for red). -/
theorem lightShift_approx (Δ Ω : ℝ) (hΔ : Δ ≠ 0) :
    |lightShift Δ Ω - Ω ^ 2 / (4 * Δ)| ≤ Ω ^ 4 / (16 * |Δ| ^ 3) ∧
      |lightShift Δ Ω| ≤ Ω ^ 2 / (4 * |Δ|) := by
  sorry

/-- AM-18.7. With `Ω ≠ 0`, the weak probe has lines at signed energy differences
`ω₀ + λ₊` and `ω₀ + λ₋` (`λ± = (-Δ ± √(Δ² + Ω²))/2`). Positive-frequency absorption requires
the corresponding difference to be positive. The splitting is `√(Δ² + Ω²)`, equal to `|Ω|` on
resonance. The probe level `|a⟩` is an eigenstate of energy `0`. -/
theorem autlerTownes_probeLine_iff (ω₀ Δ Ω : ℝ) (hΩ : Ω ≠ 0) (ω : ℝ) :
    (autlerTownesHamiltonian ω₀ Δ Ω *ᵥ Pi.single 0 1 = 0) ∧
      (IsProbeLine (autlerTownesHamiltonian ω₀ Δ Ω) ω ↔
        ω = ω₀ + dressedPlus Δ Ω ∨ ω = ω₀ + dressedMinus Δ Ω) ∧
      (ω₀ + dressedPlus Δ Ω) - (ω₀ + dressedMinus Δ Ω) = generalizedRabi Δ Ω := by
  sorry

/-- AM-18.8. Line strengths of the doublet: `(0, cos θ, sin θ)` and `(0, -sin θ, cos θ)` are
normalized eigenvectors of the Autler–Townes Hamiltonian with energies `ω₀ + λ₊` and `ω₀ + λ₋`;
their probe matrix elements are `cos θ` and `-sin θ`, so the two lines have relative weights
`cos²θ = (1 + Δ/s)/2` and `sin²θ = (1 - Δ/s)/2` when `(Δ, Ω) ≠ 0`. -/
theorem autlerTownes_mulVec_eigen (ω₀ Δ Ω : ℝ) :
    autlerTownesHamiltonian ω₀ Δ Ω *ᵥ
        ![0, Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] =
      (ω₀ + dressedPlus Δ Ω) •
        ![0, Real.cos (drivenMixingAngle Δ Ω), Real.sin (drivenMixingAngle Δ Ω)] ∧
    autlerTownesHamiltonian ω₀ Δ Ω *ᵥ
        ![0, -Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] =
      (ω₀ + dressedMinus Δ Ω) •
        ![0, -Real.sin (drivenMixingAngle Δ Ω), Real.cos (drivenMixingAngle Δ Ω)] := by
  sorry

end Coelestis.AMOPhysics
