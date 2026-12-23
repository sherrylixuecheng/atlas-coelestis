import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import CoelestisStatements.ParticlePhysics.JarlskogRealRephasing

/-!
# PP-05 extension · Three-flavour (PMNS) neutrino oscillation probability

**Theory.** Three neutrino flavours `α ∈ {e, μ, τ}` (indices `0, 1, 2`) mix with three mass
eigenstates `i = 0, 1, 2` of energies `E_i` through a `3 × 3` unitary matrix `U` (rows: flavours,
columns: mass states). The flavour state is `|ν_α⟩ = Σ_i conj(U_{αi}) |ν_i⟩` and the Hamiltonian
is `diag(E_i)` in the mass basis, i.e. `H = U diag(E_i) Uᴴ` in the flavour basis. The amplitude
and probability for `ν_α → ν_β` after time `t` are

`A(α → β; t) = Σ_i U_{βi} conj(U_{αi}) e^{-iE_i t}`, `P(α → β; t) = |A(α → β; t)|²`.

**Conventions fixed here.** `Δ_ij = E_i − E_j` and the mixing quartet is
`W^{ij}_{αβ} = U_{βi} conj(U_{αi}) conj(U_{βj}) U_{αj}`. With these,

`P(α → β; t) = δ_{αβ} − 4 Σ_{i<j} Re W^{ij}_{αβ} sin²(Δ_ij t / 2)
              + 2 Σ_{i<j} Im W^{ij}_{αβ} sin(Δ_ij t)`.

`Σ_{i<j}` is written `∑ i, ∑ j, if i < j then … else 0`. Units with `ħ = 1`.

**Setting and assumptions.** `U : Matrix (Fin 3) (Fin 3) ℂ` with the explicit hypothesis
`hUnitary : U ∈ Matrix.unitaryGroup (Fin 3) ℂ` where unitarity is used; `E : Fin 3 → ℝ`, `t : ℝ`
arbitrary. The reciprocity theorem assumes `U` real up to rephasing, in the form
`U = rephase φ ψ O` of PP-47 (`U_{αi} = e^{i(φ_α − ψ_i)} O_{αi}` with `O` real); unitarity is not
needed there. The column phases `ψ` include Majorana phases.

**Results.**
1. `pmnsAmplitude_eq_evolution`, `pmnsEvolution_eq_exp`: the amplitude is the `(β, α)` entry of
   `U diag(e^{-iE_i t}) Uᴴ`, which equals `exp(−i t H)` for unitary `U`.
2. `pmnsProb_eq`: the oscillation formula above.
3. `pmnsProb_sum_eq_one`: probability conservation `Σ_β P(α → β; t) = 1`.
4. `pmnsProb_symm_of_rephase`, `pmnsProb_symm_of_real`: for `U` real up to rephasing (or real),
   `P(α → β; t) = P(β → α; t)` (no T or CP violation in vacuum).

**Proof sketch.** Write `a_i = U_{βi} conj(U_{αi})`; then `W^{ij} = a_i conj(a_j)` and
`|Σ a_i e^{-iE_i t}|² = Σ|a_i|² + 2 Σ_{i<j} Re(W^{ij} e^{-iΔ_ij t})`. Row orthonormality of `U`
gives `Σ a_i = δ_{αβ}`, hence `Σ|a_i|² = δ_{αβ} − 2 Σ_{i<j} Re W^{ij}`; finally
`1 − cos x = 2 sin²(x/2)`. Conservation is unitarity of the evolution matrix. Under rephasing the
amplitude gains the phase `e^{i(φ_β − φ_α)}` and the real amplitude is symmetric in `α, β`.

**Not covered.** The ultrarelativistic and baseline forms (`E_i − E_j ≈ Δm²_ij / 2E`,
`t ≈ L`), the standard three-angle one-phase parameterization of `U`, the converse of reciprocity
(CP violation when `Im W ≠ 0`), the relation of `Im W` to the Jarlskog invariant, matter effects
(MSW) and wave-packet decoherence. Sources to be checked.

Catalogue id: PP-49 (extension of PP-05). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix Complex ComplexConjugate

/-- The mixing quartet `W^{ij}_{αβ} = U_{βi} conj(U_{αi}) conj(U_{βj}) U_{αj}`. -/
noncomputable def pmnsQuartet (U : Matrix (Fin 3) (Fin 3) ℂ) (α β i j : Fin 3) : ℂ :=
  U β i * conj (U α i) * conj (U β j) * U α j

/-- The flavour-basis Hamiltonian `H = U diag(E_i) Uᴴ`. -/
noncomputable def pmnsHamiltonian (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  U * diagonal (fun i => (E i : ℂ)) * Uᴴ

/-- The flavour-basis evolution matrix `U diag(e^{-iE_i t}) Uᴴ`. -/
noncomputable def pmnsEvolution (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  U * diagonal (fun i => cexp (-((E i * t : ℝ) : ℂ) * I)) * Uᴴ

/-- The oscillation amplitude `A(α → β; t) = Σ_i U_{βi} conj(U_{αi}) e^{-iE_i t}`. -/
noncomputable def pmnsAmplitude (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) : ℂ :=
  ∑ i, U β i * conj (U α i) * cexp (-((E i * t : ℝ) : ℂ) * I)

/-- The oscillation probability `P(α → β; t) = |A(α → β; t)|²`. -/
noncomputable def pmnsProb (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) : ℝ :=
  Complex.normSq (pmnsAmplitude U E t α β)

/-- The amplitude is the `(β, α)` entry of the flavour-basis evolution matrix. -/
theorem pmnsAmplitude_eq_evolution (U : Matrix (Fin 3) (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) : pmnsAmplitude U E t α β = pmnsEvolution U E t β α := by
  sorry

/-- For unitary `U` the evolution matrix is `exp(−i t H)` with `H = U diag(E_i) Uᴴ`. -/
theorem pmnsEvolution_eq_exp (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    pmnsEvolution U E t = NormedSpace.exp ((-(t : ℂ) * I) • pmnsHamiltonian U E) := by
  sorry

/-- The evolution matrix of a unitary mixing matrix is unitary. -/
theorem pmnsEvolution_mem_unitaryGroup (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) :
    pmnsEvolution U E t ∈ unitaryGroup (Fin 3) ℂ := by
  sorry

/-- **Three-flavour oscillation formula.** For unitary `U`, with `Δ_ij = E_i − E_j` and
`W^{ij}_{αβ} = U_{βi} conj(U_{αi}) conj(U_{βj}) U_{αj}`,
`P(α → β; t) = δ_{αβ} − 4 Σ_{i<j} Re W^{ij}_{αβ} sin²(Δ_ij t/2)
  + 2 Σ_{i<j} Im W^{ij}_{αβ} sin(Δ_ij t)`. -/
theorem pmnsProb_eq (U : Matrix (Fin 3) (Fin 3) ℂ) (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    pmnsProb U E t α β =
      (if α = β then 1 else 0)
        - 4 * ∑ i, ∑ j, (if i < j then
            (pmnsQuartet U α β i j).re * Real.sin ((E i - E j) * t / 2) ^ 2 else 0)
        + 2 * ∑ i, ∑ j, (if i < j then
            (pmnsQuartet U α β i j).im * Real.sin ((E i - E j) * t) else 0) := by
  sorry

/-- **Probability conservation.** For unitary `U`, `Σ_β P(α → β; t) = 1`. -/
theorem pmnsProb_sum_eq_one (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hUnitary : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) (t : ℝ) (α : Fin 3) :
    ∑ β, pmnsProb U E t α β = 1 := by
  sorry

/-- **Reciprocity for a real mixing matrix.** `P(α → β; t) = P(β → α; t)`. -/
theorem pmnsProb_symm_of_real (O : Matrix (Fin 3) (Fin 3) ℝ) (E : Fin 3 → ℝ) (t : ℝ)
    (α β : Fin 3) :
    pmnsProb (O.map ((↑) : ℝ → ℂ)) E t α β = pmnsProb (O.map ((↑) : ℝ → ℂ)) E t β α := by
  sorry

/-- **Reciprocity for a mixing matrix real up to rephasing.** If
`U_{αi} = e^{i(φ_α − ψ_i)} O_{αi}` with `O` real (PP-47's `rephase`), then
`P(α → β; t) = P(β → α; t)`. -/
theorem pmnsProb_symm_of_rephase (φ ψ : Fin 3 → ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    pmnsProb (rephase φ ψ (O.map ((↑) : ℝ → ℂ))) E t α β =
      pmnsProb (rephase φ ψ (O.map ((↑) : ℝ → ℂ))) E t β α := by
  sorry

end Coelestis.ParticlePhysics
