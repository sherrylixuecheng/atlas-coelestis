import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# CD-13 · AKLT model: exact valence-bond ground state (statement)

**Theory.** Affleck, Kennedy, Lieb and Tasaki (1987) wrote the spin-1 chain Hamiltonian as a sum
of projectors onto total spin 2 of neighbouring pairs, `H = Σ_i P₂(i, i + 1)`. Equivalently,
`Σ_i [S_i·S_{i+1} + (1/3)(S_i·S_{i+1})²] = 2H − 2L/3`. Each `P₂` is positive, so `H ≥ 0`. The
valence-bond-solid (VBS) state puts a spin-½ singlet on every bond and projects each site onto
spin 1. Every pair of neighbours then has total spin at most 1, so every `P₂(i, i + 1)` annihilates
it: it is an exact ground state with energy `0`. Here the VBS state is used in its standard
matrix-product form.

**Setting.** One spin-1 site is `ℂ³` with basis `|m = +1⟩, |0⟩, |−1⟩` (indices `0, 1, 2`). The
spin matrices `S^x, S^y, S^z` are the standard ones (`ħ = 1`), with `S^x, S^y` carrying `1/√2`.
Two sites form `ℂ³ ⊗ ℂ³`, indexed by `Fin 3 × Fin 3`, with `S·S = Σ_a S^a ⊗ S^a`. `P₂` is defined
as `Σ_M |2, M⟩⟨2, M|` from the explicit Clebsch–Gordan vectors `|2, 2⟩ = |+1, +1⟩`,
`|2, 1⟩ = (|+1, 0⟩ + |0, +1⟩)/√2`, `|2, 0⟩ = (|+1, −1⟩ + 2|0, 0⟩ + |−1, +1⟩)/√6`, and their mirror
images. Two theorems check that it is the projector onto total spin 2: it is Hermitian and
idempotent, and `P₂ v = v` exactly when `(S₁ + S₂)² v = 6 v`. The chain is a periodic ring of `L`
sites, with state space `(Fin L → Fin 3) → ℂ` of dimension `3^L`. A two-site matrix `O` acts on
sites `i, j` through `akltBondOp i j O`, and the neighbour of `i` is `finRotate L i = i + 1 mod L`.
The quadratic form is `⟨ψ, Hψ⟩ = Σ_s conj(ψ s) (Hψ)(s)`; `0 ≤ z` in `ℂ` means that `z` is real
and nonnegative. The VBS state is `ψ(s) = Tr(A^{s_0} ⋯ A^{s_{L−1}})` with
`A^{+1} = √(2/3) σ⁺`, `A^0 = −√(1/3) σᶻ`, `A^{−1} = −√(2/3) σ⁻`. It is unnormalised: the scale
does not matter for `Hψ = 0`. The hypothesis `L ≥ 2` is explicit. For `L = 1` the "bond" `(0, 0)`
is not a pair of distinct sites.

**Statements.**
* `spinTwoProj_eq`: `P₂ = ½ S·S + (1/6)(S·S)² + 1/3` as 9 × 9 matrices.
* `spinTwoProj_isOrthProj`, `spinTwoProj_mulVec_eq_iff`: `P₂` is the orthogonal projector onto
  the total-spin-2 eigenspace of two spin-1 sites.
* `akltHam_eq_spinDot`: `H = Σ_i [½ S_i·S_{i+1} + (1/6)(S_i·S_{i+1})²] + L/3`.
* `akltHam_expect_nonneg`: `⟨ψ, Hψ⟩ ≥ 0` for every `ψ`.
* `akltBondOp_akltState`: every `P₂(i, i + 1)` annihilates the VBS state.
* `akltHam_akltState`, `akltState_ne_zero`, `akltState_groundState`: the VBS state is nonzero,
  has `Hψ = 0`, and so is a ground state with energy `0`.

**Not covered here.** The headline claims of the catalogue entry beyond existence:
*uniqueness* of the ground state on the ring and the *spectral gap* above it, uniform in `L`
(the Haldane gap of this model). Neither is stated or proved. Also not covered: the
fourfold-degenerate ground space of the open chain and its spin-½ edge states; exponential
decay of correlations and string order; that the matrix-product form equals the singlet-bond
construction (the identification is the standard one, but it is not a Lean theorem); SU(2)
invariance of `H`; the thermodynamic limit; and higher-dimensional AKLT models. Equation numbers
of the source were not checked.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CondensedMatter/AKLT.lean` under the same names.
-/

namespace Coelestis.CondensedMatter

open Matrix Finset Function
open scoped Kronecker ComplexOrder

/-- Spin-1 matrices `S^x, S^y, S^z` (indices `0, 1, 2`, `ħ = 1`) in the basis `|m = +1⟩, |0⟩, |−1⟩`
(basis indices `0, 1, 2`). -/
noncomputable def spinOne : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![((Real.sqrt 2 : ℂ))⁻¹ • !![0, 1, 0; 1, 0, 1; 0, 1, 0],
    ((Real.sqrt 2 : ℂ))⁻¹ • !![0, -Complex.I, 0; Complex.I, 0, -Complex.I; 0, Complex.I, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, -1]]

/-- The two-site coupling `S₁ · S₂ = Σ_a S^a ⊗ S^a` on `ℂ³ ⊗ ℂ³`, indexed by `Fin 3 × Fin 3`. -/
noncomputable def spinOneDot : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ a, spinOne a ⊗ₖ spinOne a

/-- The Clebsch–Gordan basis `|2, M⟩`, `M = 2, 1, 0, −1, −2` (indices `0, …, 4`), of total spin 2 in
`ℂ³ ⊗ ℂ³`. -/
noncomputable def spinTwoVec : Fin 5 → (Fin 3 × Fin 3 → ℂ) :=
  ![Pi.single (0, 0) 1,
    ((Real.sqrt 2 : ℂ))⁻¹ • (Pi.single (0, 1) 1 + Pi.single (1, 0) 1),
    ((Real.sqrt 6 : ℂ))⁻¹ • (Pi.single (0, 2) 1 + (2 : ℂ) • Pi.single (1, 1) 1 + Pi.single (2, 0) 1),
    ((Real.sqrt 2 : ℂ))⁻¹ • (Pi.single (1, 2) 1 + Pi.single (2, 1) 1),
    Pi.single (2, 2) 1]

/-- `P₂ = Σ_M |2, M⟩⟨2, M|`, the projector onto total spin 2 of two spin-1 sites. -/
noncomputable def spinTwoProj : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ m, vecMulVec (spinTwoVec m) (star (spinTwoVec m))

/-- Total spin squared `(S₁ + S₂)² = Σ_a (S^a ⊗ 1 + 1 ⊗ S^a)²` of two spin-1 sites. -/
noncomputable def spinOnePairSq : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ a, (spinOne a ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinOne a) *
    (spinOne a ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinOne a)

/-- Basis configurations of `L` spin-1 sites: `s i = 0, 1, 2` means `m_i = +1, 0, −1`. -/
abbrev SpinOneConfig (L : ℕ) := Fin L → Fin 3

/-- A two-site operator `O` on `ℂ³ ⊗ ℂ³` acting on sites `i` and `j` of the `3^L`-dimensional space:
`(O_{ij} ψ)(s) = Σ_{b,c} O_{(s_i, s_j), (b, c)} ψ(s with s_i := b, s_j := c)`. -/
noncomputable def akltBondOp {L : ℕ} (i j : Fin L) (O : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Module.End ℂ (SpinOneConfig L → ℂ) where
  toFun ψ s := ∑ b, ∑ c, O (s i, s j) (b, c) * ψ (update (update s i b) j c)
  map_add' ψ φ := by funext s; simp [mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The AKLT Hamiltonian on the periodic ring `H = Σ_i P₂(i, i + 1)`, with `i + 1` taken mod `L`. -/
noncomputable def akltHam (L : ℕ) : Module.End ℂ (SpinOneConfig L → ℂ) :=
  ∑ i, akltBondOp i (finRotate L i) spinTwoProj

/-- The AKLT matrix-product tensors `A^{+1} = √(2/3) σ⁺`, `A^0 = −√(1/3) σᶻ`, `A^{−1} = −√(2/3) σ⁻`. -/
noncomputable def akltA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(Real.sqrt (2 / 3) : ℂ) • !![0, 1; 0, 0], -(Real.sqrt (1 / 3) : ℂ) • !![1, 0; 0, -1],
    -(Real.sqrt (2 / 3) : ℂ) • !![0, 0; 1, 0]]

/-- The valence-bond-solid state on the ring as a periodic matrix-product state:
`ψ(s) = Tr(A^{s_0} A^{s_1} ⋯ A^{s_{L−1}})`. -/
noncomputable def akltState (L : ℕ) : SpinOneConfig L → ℂ :=
  fun s => trace (List.ofFn fun i => akltA (s i)).prod

/-- **Two-site AKLT identity.** On `ℂ³ ⊗ ℂ³`, `P₂ = ½ S·S + (1/6)(S·S)² + 1/3` as 9 × 9 matrices. -/
theorem spinTwoProj_eq : spinTwoProj =
    (1 / 2 : ℂ) • spinOneDot + (1 / 6 : ℂ) • (spinOneDot * spinOneDot) + (1 / 3 : ℂ) • 1 := by
  sorry

/-- `P₂` is an orthogonal projector: Hermitian and idempotent. -/
theorem spinTwoProj_isOrthProj :
    spinTwoProjᴴ = spinTwoProj ∧ spinTwoProj * spinTwoProj = spinTwoProj := by
  sorry

/-- `P₂` fixes exactly the total-spin-2 states: `(S₁ + S₂)² v = 6 v ↔ P₂ v = v`, where `6 = S(S + 1)` at `S = 2`. -/
theorem spinTwoProj_mulVec_eq_iff (v : Fin 3 × Fin 3 → ℂ) :
    spinOnePairSq *ᵥ v = (6 : ℂ) • v ↔ spinTwoProj *ᵥ v = v := by
  sorry

/-- **Positivity.** For `L ≥ 2`, `⟨ψ, H ψ⟩ ≥ 0` for every state (in particular it is real). -/
theorem akltHam_expect_nonneg {L : ℕ} (hL : 2 ≤ L) (ψ : SpinOneConfig L → ℂ) :
    0 ≤ ∑ s, star (ψ s) * akltHam L ψ s := by
  sorry

/-- **Spin form of the Hamiltonian.** For `L ≥ 2`,
`H = Σ_i [½ S_i·S_{i+1} + (1/6)(S_i·S_{i+1})²] + L/3`. -/
theorem akltHam_eq_spinDot {L : ℕ} (hL : 2 ≤ L) :
    akltHam L = ∑ i, ((1 / 2 : ℂ) • akltBondOp i (finRotate L i) spinOneDot +
      (1 / 6 : ℂ) • (akltBondOp i (finRotate L i) spinOneDot *
        akltBondOp i (finRotate L i) spinOneDot)) + ((L : ℂ) / 3) • 1 := by
  sorry

/-- **Local annihilation.** For `L ≥ 2`, every bond projector `P₂(i, i + 1)` annihilates the
valence-bond-solid state. -/
theorem akltBondOp_akltState {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    akltBondOp i (finRotate L i) spinTwoProj (akltState L) = 0 := by
  sorry

/-- For `L ≥ 2`, the valence-bond-solid state has `H ψ = 0`. -/
theorem akltHam_akltState {L : ℕ} (hL : 2 ≤ L) : akltHam L (akltState L) = 0 := by
  sorry

/-- For `L ≥ 2`, the valence-bond-solid state is not the zero vector. -/
theorem akltState_ne_zero {L : ℕ} (hL : 2 ≤ L) : akltState L ≠ 0 := by
  sorry

/-- **Exact ground state.** For `L ≥ 2`, the valence-bond-solid state is a nonzero zero-energy
eigenvector of `H`, and `0` is the minimum of the quadratic form of `H`. -/
theorem akltState_groundState {L : ℕ} (hL : 2 ≤ L) :
    akltState L ≠ 0 ∧ akltHam L (akltState L) = 0 ∧
      ∀ ψ : SpinOneConfig L → ℂ, 0 ≤ ∑ s, star (ψ s) * akltHam L ψ s := by
  sorry


-- ==== appended: R-CD10-CD13 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-13 restore: uniqueness of the AKLT ground state on the ring

For `L ≥ 3` every zero-energy vector of the periodic AKLT Hamiltonian, equivalently every vector
with `⟨ψ, H ψ⟩ = 0` (the minimum), is a multiple of the valence-bond-solid state. At `L = 2` the
two bonds coincide and the statement fails (the kernel of one `P₂` is four-dimensional; not formalized), so
`L ≥ 3` is needed. The spectral gap above the ground state, uniform in `L`, is not covered.

*Proof.* `⟨ψ, H ψ⟩ = Σ_i ‖P₂(i, i + 1) ψ‖²`, so every bond projector annihilates `ψ`. A two-site
amplitude `φ` with `P₂ φ = 0` has vanishing overlaps with the five vectors `|2, M⟩`
(`NoSpinTwo`), and then `φ(p, q) = Σ_ij C_ij (A^p A^q)_ij` for an explicit `C`
(`two_site_rep`). Induction along the open chain `0, 1, …, L − 1` (`PrefixRep`): if
`ψ(s) = Σ_ij X(s)_ij (A^{s_0} ⋯ A^{s_{k−1}})_ij` with `X` depending only on the sites `≥ k`, the
bond `(k − 1, k)` evaluated on configurations whose first `k − 1` sites read `0, …, 0, ±1`
(prefix products `∝ A^{+1}` and `∝ A^{−1}`) forces `X(s)` to be `Y (A^{s_k})ᵀ` with
`Y = Σ_y X(s[k ↦ y]) A^y` (`step_local`), so the representation extends to `k + 1`. At `k = L`
the boundary matrix `X` is constant, and the closing bond `(L − 1, 0)` on configurations whose
middle sites read `0, …, 0, +1` forces `X` to be a multiple of the identity (`close_local`), so
`ψ(s) = X₀₀ Tr(A^{s_0} ⋯ A^{s_{L−1}})`. The three local statements are finite linear algebra in
`a = √(2/3)`, `c = √(1/3)`, closed by explicit linear combinations of the `NoSpinTwo`
equations and of `a² = 2/3`, `c² = 1/3`.
-/

/-- **Uniqueness of the AKLT ground state.** On the periodic ring of `L ≥ 3` spin-1 sites, every
vector with zero energy expectation `⟨ψ, H ψ⟩ = 0` (the minimum, by `akltHam_expect_nonneg`) is a
multiple of the valence-bond-solid state. -/
theorem akltState_unique {L : ℕ} (hL : 3 ≤ L) (ψ : SpinOneConfig L → ℂ)
    (hψ : ∑ s, star (ψ s) * akltHam L ψ s = 0) : ∃ c : ℂ, ψ = c • akltState L := by
  sorry

/-- **Kernel of the AKLT Hamiltonian.** For `L ≥ 3`, `H ψ = 0` if and only if `ψ` is a multiple of
the valence-bond-solid state: the zero-energy ground state of the ring is unique. -/
theorem akltHam_eq_zero_iff {L : ℕ} (hL : 3 ≤ L) (ψ : SpinOneConfig L → ℂ) :
    akltHam L ψ = 0 ↔ ∃ c : ℂ, ψ = c • akltState L := by
  sorry

end Coelestis.CondensedMatter
