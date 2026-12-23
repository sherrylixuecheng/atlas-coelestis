import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Physlib.Mathematics.LeviCivita.Basic

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports Physlib.Mathematics.LeviCivita.Basic. -/
/-!
# PP-07 · Colour-singlet states: SU(3) singlets in `q q̄` and `qqq` (statement)

**Theory.** In the colour model of Greenberg and of Han and Nambu each quark carries a colour
index `i ∈ {0, 1, 2}` on which a colour transformation acts by a `3 × 3` matrix `U`; an antiquark
carries the complex-conjugate index. Observed hadrons are colour singlets, i.e. their colour
wavefunction is unchanged by every colour transformation. The two basic singlets are

* the meson `δ_{ij} q^i q̄^j = Σᵢ qⁱ q̄ⁱ`, invariant under every unitary `U` (all of `U(3)`), and it
  is the only invariant `q q̄` colour tensor;
* the baryon `ε_{ijk} q^i q^j q^k`, which picks up the factor `det U`, so it is invariant exactly
  when `det U = 1`: among unitary matrices, exactly for `SU(3)`. Up to a scalar it is the only
  `SU(3)`-invariant tensor in `3 ⊗ 3 ⊗ 3`, so the invariant space is one-dimensional.

**Setting.** Finite-dimensional linear algebra over `ℂ` with colour labels `Fin 3`. A colour
transformation is a matrix `U : Matrix (Fin 3) (Fin 3) ℂ`; "unitary" is
`U ∈ Matrix.unitaryGroup (Fin 3) ℂ` (`U(3)`) and "special unitary" is
`U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ` (`SU(3)`), both from Mathlib, always explicit
hypotheses. Quark amplitudes are vectors `q : Fin 3 → ℂ` transforming as `q ↦ U q`; the `q q̄`
pairing is written with the conjugate amplitude, `Σᵢ qⁱ conj(q̄ⁱ)`, so both vectors transform by
the same `U`. A `q q̄` colour tensor is a matrix `M` (fundamental ⊗ antifundamental) transforming as
`M ↦ U M Uᴴ`, and the identity matrix is `δ`. A three-quark colour tensor is
`T : Fin 3 → Fin 3 → Fin 3 → ℂ` transforming by `colourTripleAct U` (`U ⊗ U ⊗ U`). The symbol
`colourEpsilon` is physlib's `leviCivitaSymbol` on `Fin 3`.

**Not covered.** Spin, flavour and spatial wavefunctions and the overall antisymmetry of the baryon
(the original spin-statistics motivation of colour), the dynamics of confinement and the claim that
only singlets are observed, gluons and QCD, multiquark (tetraquark, pentaquark) singlets, the full
decompositions `3 ⊗ 3̄ = 8 ⊕ 1` and `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1` (entry PP-03), and invariance under
the Lie algebra rather than the group.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ParticlePhysics/ColourSinglet.lean` under the same names.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-- The colour Levi-Civita symbol `ε_{ijk}` on three colour labels, as a complex number:
`ε_{012} = 1`, it changes sign under exchange of two labels and vanishes when two labels agree.
It is physlib's `leviCivitaSymbol` of the index triple `(i, j, k)`, cast from `ℤ` to `ℂ`. -/
def colourEpsilon (i j k : Fin 3) : ℂ := ((leviCivitaSymbol ![i, j, k] : ℤ) : ℂ)

/-- The action `U ⊗ U ⊗ U` of a `3 × 3` colour matrix on a three-quark colour tensor `T_{ijk}`
(the colour amplitude of `q^i q^j q^k`): `(U·T)_{abc} = Σ_{ijk} U_{ai} U_{bj} U_{ck} T_{ijk}`. -/
def colourTripleAct (U : Matrix (Fin 3) (Fin 3) ℂ) (T : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun a b c => ∑ i, ∑ j, ∑ k, U a i * U b j * U c k * T i j k

/-- **`q q̄` singlet, `U(3)` invariance.** The colour pairing `δ_{ij} qⁱ conj(q̄ʲ)` is unchanged
when both colour vectors are transformed by the same unitary `U`. -/
theorem colourPairing_unitary {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) (q qbar : Fin 3 → ℂ) :
    ∑ i, (U *ᵥ q) i * star ((U *ᵥ qbar) i) = ∑ i, q i * star (qbar i) := by
  sorry

/-- **`q q̄` singlet, uniqueness.** A `q q̄` colour tensor `M` (transforming as `M ↦ U M Uᴴ`) is
invariant under every `SU(3)` transformation exactly when it is a multiple of `δ`. -/
theorem colourMeson_invariant_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, U * M * star U = M) ↔ ∃ z : ℂ, M = z • 1 := by
  sorry

/-- **`ε` is an invariant tensor of weight `det`.** For every `3 × 3` matrix `U`,
`Σ_{ijk} U_{ai} U_{bj} U_{ck} ε_{ijk} = det U · ε_{abc}`. -/
theorem colourTripleAct_epsilon (U : Matrix (Fin 3) (Fin 3) ℂ) :
    colourTripleAct U colourEpsilon = U.det • colourEpsilon := by
  sorry

/-- A signed permutation matrix: row `a` has the single entry `s a` in column `π a`. -/
def colourSignedPerm (s : Fin 3 → ℂ) (π : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a i => if i = π a then s a else 0

/-- Swap of colours `0 ↔ 1` with colour `2` negated, so that `det = 1`. -/
def colourSwap01 : Matrix (Fin 3) (Fin 3) ℂ := colourSignedPerm ![1, 1, -1] ![1, 0, 2]

/-- The same identity contracted on columns:
`Σ_{ijk} ε_{ijk} U_{ia} U_{jb} U_{kc} = det U · ε_{abc}`. -/
theorem colourEpsilon_contract_columns (U : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3) :
    ∑ i, ∑ j, ∑ k, colourEpsilon i j k * U i a * U j b * U k c = U.det * colourEpsilon a b c := by
  sorry

/-- **The `qqq` singlet is invariant exactly for `det U = 1`.** -/
theorem colourTripleAct_epsilon_eq_self_iff (U : Matrix (Fin 3) (Fin 3) ℂ) :
    colourTripleAct U colourEpsilon = colourEpsilon ↔ U.det = 1 := by
  sorry

/-- **Among unitary colour transformations, `ε` is invariant exactly under `SU(3)`.** -/
theorem colourEpsilon_invariant_iff_special {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) :
    colourTripleAct U colourEpsilon = colourEpsilon ↔ U ∈ specialUnitaryGroup (Fin 3) ℂ := by
  sorry

/-- **`qqq` singlet, uniqueness.** A three-quark colour tensor is invariant under every `SU(3)`
transformation exactly when it is a multiple of `ε`. -/
theorem colourTriple_invariant_iff (T : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T) ↔
      ∃ z : ℂ, T = z • colourEpsilon := by
  sorry

/-- The set of `SU(3)`-invariant tensors in `3 ⊗ 3 ⊗ 3` is exactly the line spanned by `ε`. -/
theorem colourInvariants_eq_span :
    {T : Fin 3 → Fin 3 → Fin 3 → ℂ |
        ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T}
      = (Submodule.span ℂ {colourEpsilon} : Set (Fin 3 → Fin 3 → Fin 3 → ℂ)) := by
  sorry

/-- **The space of `SU(3)`-invariant tensors in `3 ⊗ 3 ⊗ 3` is one-dimensional.** -/
theorem finrank_colourInvariants :
    Module.finrank ℂ (Submodule.span ℂ {T : Fin 3 → Fin 3 → Fin 3 → ℂ |
        ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T}) = 1 := by
  sorry

/-- Proof auxiliary · The colour antisymmetric tensor is nonzero. -/
theorem colourEpsilon_ne_zero : colourEpsilon ≠ 0 := by
  sorry

end Coelestis.ParticlePhysics
