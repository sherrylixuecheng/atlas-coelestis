import CoelestisStatements.NuclearPhysics.Isospin
import QM.ManyBody.OneBody
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# NP-19 · Fermi and Gamow–Teller (Ikeda) sum rules (statement)

**Theory.** For a nucleus with `N` neutrons and `Z` protons, the total `β⁻` and `β⁺` transition
strengths of the Fermi operator `T_± = Σ_{nucleons} t_±` and of the Gamow–Teller operator
`Σ_{nucleons} σ_μ t_±` obey the model-independent sum rules
`S_F(β⁻) − S_F(β⁺) = N − Z` and `S_GT(β⁻) − S_GT(β⁺) = 3 (N − Z)` (Ikeda–Fujii–Fujita).
They follow from `S(O) = ⟨ψ|O† O|ψ⟩` (closure over the final states), the one-body commutator
`[T₋, T₊] = N̂ − Ẑ`, and `σ_μ² = 1` for each of the three spin components.

**Setting.** Nucleons occupy a finite single-particle basis `NucleonLabel K = Fin K × Fin 2 × Fin 2`
(orbital, spin, isospin), identified with the `M` fermionic modes by an equivalence
`e : Fin M ≃ NucleonLabel K`. The many-body space is the fermionic Fock space `Fock M` of the
vendored `lean_dft` library (`QM.ManyBody.Fock`), with creation and annihilation matrices
`cre`, `ann` in the Jordan–Wigner representation satisfying the CAR, and one-body operators
`oneBody m = Σ_{ab} m_ab c_a† c_b` (`QM.ManyBody.OneBody`). A single-particle operator
`1 ⊗ s ⊗ t` (identity on orbitals, `s` on spin, `t` on isospin) is second-quantized by
`nucleonOneBody e s t`. The Pauli matrices and isospin generators are those of NP-03
(`pauli`, `isospinOp`).

**Sign convention.** As in NP-03 the proton is isospin index `0` (`T₃ = +½`) and the neutron is
index `1`. Then `t₊ = T₁ + i T₂ = |p⟩⟨n|` turns a neutron into a proton: `T₊` (`fermiRaise`) and
`G₊^μ` (`gamowTellerRaise`) are the `β⁻` operators, and `T₋`, `G₋^μ` are the `β⁺` operators.
(Texts that give the neutron `T₃ = +½` call the `β⁻` operator `t₋`; the sum rule
`S(β⁻) − S(β⁺) = N − Z` is the same.)

**Assumptions.** The initial state `ψ` is normalized (`hNorm`) and has definite neutron and
proton numbers: `N̂ ψ = N ψ` (`hNeutron`) and `Ẑ ψ = Z ψ` (`hProton`). The strength
`transitionStrength b O ψ = Σ_f |⟨f|O ψ⟩|²` sums over the final states of an arbitrary
orthonormal basis `b` of the whole Fock space; the Gamow–Teller strength is also summed over the
three spin components `μ`. No Hamiltonian, no shell-model or isospin-symmetry assumption enters.

**Not covered.** Quenching of the axial coupling `g_A`, Δ-isobar and meson-exchange-current
contributions, the strength distribution over individual final states (only the totals),
forbidden transitions, continuum (infinite-basis) single-particle spaces, and the experimental
extraction of strengths from charge-exchange reactions.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/IkedaSumRule.lean` under the same names.
-/

namespace Coelestis.NuclearPhysics

open Matrix Complex QM.ManyBody
open scoped Kronecker InnerProductSpace

/-- Single-particle labels of a nucleon: orbital `k : Fin K`, spin `s : Fin 2` (`0` = up) and
isospin `τ : Fin 2` (`0` = proton, `1` = neutron, as `protonState`, `neutronState` of NP-03). -/
abbrev NucleonLabel (K : ℕ) := Fin K × Fin 2 × Fin 2

/-- The single-nucleon isospin raising operator `t₊ = T₁ + i T₂ = |p⟩⟨n|`. In the NP-03 convention
(proton `T₃ = +½`) it turns a neutron into a proton: it is the `β⁻` operator. -/
noncomputable def isospinRaise : Matrix (Fin 2) (Fin 2) ℂ := isospinOp 0 + I • isospinOp 1

/-- The single-nucleon isospin lowering operator `t₋ = T₁ − i T₂ = |n⟩⟨p|`, turning a proton into
a neutron: the `β⁺` operator. -/
noncomputable def isospinLower : Matrix (Fin 2) (Fin 2) ℂ := isospinOp 0 - I • isospinOp 1

/-- The projector `|p⟩⟨p|` onto the proton isospin state. -/
def protonProjector : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- The projector `|n⟩⟨n|` onto the neutron isospin state. -/
def neutronProjector : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- The second-quantized one-body operator `Σ_{ab} (1 ⊗ s ⊗ t)_{e a, e b} c_a† c_b` on the
fermionic Fock space of `M` modes, where the modes are labelled by `e : Fin M ≃ NucleonLabel K`
and the single-particle operator is the identity on orbitals, `s` on spin and `t` on isospin. -/
noncomputable def nucleonOneBody {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t : Matrix (Fin 2) (Fin 2) ℂ) : FockOp M :=
  oneBody (((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (s ⊗ₖ t)).submatrix e e)

/-- The Fermi operator `T₊ = Σ_{nucleons} t₊ = Σ_{k,s} c_{k s p}† c_{k s n}` (`β⁻`, n → p). -/
noncomputable def fermiRaise {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 isospinRaise

/-- The Fermi operator `T₋ = Σ_{nucleons} t₋ = Σ_{k,s} c_{k s n}† c_{k s p}` (`β⁺`, p → n). -/
noncomputable def fermiLower {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 isospinLower

/-- The Gamow–Teller operator component `G₊^μ = Σ_{nucleons} σ_μ t₊` (`β⁻`). -/
noncomputable def gamowTellerRaise {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (μ : Fin 3) :
    FockOp M :=
  nucleonOneBody e (pauli μ) isospinRaise

/-- The Gamow–Teller operator component `G₋^μ = Σ_{nucleons} σ_μ t₋` (`β⁺`). -/
noncomputable def gamowTellerLower {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (μ : Fin 3) :
    FockOp M :=
  nucleonOneBody e (pauli μ) isospinLower

/-- The neutron number operator `N̂ = Σ_{k,s} c_{k s n}† c_{k s n}`. -/
noncomputable def neutronNumber {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 neutronProjector

/-- The proton number operator `Ẑ = Σ_{k,s} c_{k s p}† c_{k s p}`. -/
noncomputable def protonNumber {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 protonProjector

/-- The total transition strength `S(O; ψ) = Σ_f |⟨f | O ψ⟩|²` of the operator `O` from the state
`ψ`, summed over the final states `f` of an orthonormal basis `b` of the Fock space. -/
noncomputable def transitionStrength {M : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (O : FockOp M) (ψ : Fock M) : ℝ :=
  ∑ f, ‖⟪b f, toFockCLM O ψ⟫_ℂ‖ ^ 2

/-- **Convention.** `t₊ = |p⟩⟨n|` and `t₋ = |n⟩⟨p|` (proton index `0`, neutron index `1`). -/
theorem isospinRaise_lower_eq :
    isospinRaise = !![0, 1; 0, 0] ∧ isospinLower = !![0, 0; 1, 0] := by
  sorry

/-- **Total strength as an expectation value.** For every orthonormal basis `b` of final states,
`Σ_f |⟨f | O ψ⟩|² = Re ⟨ψ, O† O ψ⟩`. -/
theorem transitionStrength_eq {M : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (O : FockOp M) (ψ : Fock M) :
    transitionStrength b O ψ = (⟪ψ, toFockCLM (Oᴴ * O) ψ⟫_ℂ).re := by
  sorry

/-- The CAR commutator of two hopping terms:
`[c_a† c_b, c_c† c_d] = δ_bc c_a† c_d − δ_da c_c† c_b`. -/
theorem hop_commutator {M : ℕ} (a b c d : Fin M) :
    cre a * ann b * (cre c * ann d) - cre c * ann d * (cre a * ann b) =
      (if b = c then (1 : ℂ) else 0) • (cre a * ann d) -
        (if d = a then (1 : ℂ) else 0) • (cre c * ann b) := by
  sorry

/-- **One-body commutator from the CAR.** `[A(m), A(n)] = A([m, n])` for the second-quantized
one-body operators `A(m) = Σ_{ab} m_ab c_a† c_b`. -/
theorem oneBody_commutator {M : ℕ} (m n : Matrix (Fin M) (Fin M) ℂ) :
    oneBody m * oneBody n - oneBody n * oneBody m = oneBody (m * n - n * m) := by
  sorry

/-- `T₊† = T₋`. -/
theorem fermiRaise_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    (fermiRaise e)ᴴ = fermiLower e := by
  sorry

/-- `(G₊^μ)† = G₋^μ`. -/
theorem gamowTellerRaise_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (μ : Fin 3) :
    (gamowTellerRaise e μ)ᴴ = gamowTellerLower e μ := by
  sorry

/-- **Fermi commutator.** `[T₋, T₊] = N̂ − Ẑ` on the Fock space. -/
theorem fermi_commutator {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    fermiLower e * fermiRaise e - fermiRaise e * fermiLower e =
      neutronNumber e - protonNumber e := by
  sorry

/-- **Gamow–Teller commutator.** `Σ_μ [G₋^μ, G₊^μ] = 3 (N̂ − Ẑ)` on the Fock space. -/
theorem gamowTeller_commutator {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    ∑ μ, (gamowTellerLower e μ * gamowTellerRaise e μ -
        gamowTellerRaise e μ * gamowTellerLower e μ) =
      (3 : ℂ) • (neutronNumber e - protonNumber e) := by
  sorry

/-- **Fermi sum rule.** For a normalized state `ψ` with `N` neutrons and `Z` protons
(eigenvector of `N̂` and `Ẑ`), the total `β⁻` (n → p, operator `T₊`) and `β⁺` (p → n,
operator `T₋`) Fermi strengths, summed over any orthonormal basis of final states, satisfy
`S_F(β⁻) − S_F(β⁺) = N − Z`. -/
theorem fermi_sum_rule {K M : ℕ} (e : Fin M ≃ NucleonLabel K) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (ψ : Fock M) (N Z : ℕ) (hNorm : ‖ψ‖ = 1)
    (hNeutron : toFockCLM (neutronNumber e) ψ = (N : ℂ) • ψ)
    (hProton : toFockCLM (protonNumber e) ψ = (Z : ℂ) • ψ) :
    transitionStrength b (fermiRaise e) ψ - transitionStrength b (fermiLower e) ψ =
      (N : ℝ) - Z := by
  sorry

/-- **Ikeda (Gamow–Teller) sum rule.** For a normalized state `ψ` with `N` neutrons and `Z`
protons, the total Gamow–Teller strengths of the operators `Σ_{nucleons} σ_μ t_±`, summed over the
three spin components `μ` and over any orthonormal basis of final states, satisfy
`S_GT(β⁻) − S_GT(β⁺) = 3 (N − Z)`. -/
theorem ikeda_sum_rule {K M : ℕ} (e : Fin M ≃ NucleonLabel K) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (ψ : Fock M) (N Z : ℕ) (hNorm : ‖ψ‖ = 1)
    (hNeutron : toFockCLM (neutronNumber e) ψ = (N : ℂ) • ψ)
    (hProton : toFockCLM (protonNumber e) ψ = (Z : ℂ) • ψ) :
    ∑ μ, transitionStrength b (gamowTellerRaise e μ) ψ -
        ∑ μ, transitionStrength b (gamowTellerLower e μ) ψ = 3 * ((N : ℝ) - Z) := by
  sorry

/-- Formalization result · Subtraction under the one-body lift. -/
theorem oneBody_sub {M : ℕ} (m n : Matrix (Fin M) (Fin M) ℂ) :
    oneBody (m - n) = oneBody m - oneBody n := by
  sorry

/-- Proof auxiliary · Creation and annihilation expansion for a product of one-body lifts. -/
theorem oneBody_mul_oneBody {M : ℕ} (m n : Matrix (Fin M) (Fin M) ℂ) :
    oneBody m * oneBody n =
      ∑ a, ∑ b, ∑ c, ∑ d, (m a b * n c d) • (cre a * ann b * (cre c * ann d)) := by
  sorry

/-- Formalization result · The one-body lift preserves the adjoint. -/
theorem conjTranspose_oneBody' {M : ℕ} (m : Matrix (Fin M) (Fin M) ℂ) :
    (oneBody m)ᴴ = oneBody mᴴ := by
  sorry

/-- Proof auxiliary · Subtraction in the isospin argument of a nucleon one-body operator. -/
theorem nucleonOneBody_sub_right {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t t' : Matrix (Fin 2) (Fin 2) ℂ) :
    nucleonOneBody e s (t - t') = nucleonOneBody e s t - nucleonOneBody e s t' := by
  sorry

/-- Formalization result · Commutator of lifted spin and isospin operators. -/
theorem nucleonOneBody_commutator {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t s' t' : Matrix (Fin 2) (Fin 2) ℂ) :
    nucleonOneBody e s t * nucleonOneBody e s' t' - nucleonOneBody e s' t' * nucleonOneBody e s t =
      nucleonOneBody e (s * s') (t * t') - nucleonOneBody e (s' * s) (t' * t) := by
  sorry

/-- Formalization result · Adjoint of a lifted spin and isospin operator. -/
theorem nucleonOneBody_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t : Matrix (Fin 2) (Fin 2) ℂ) :
    (nucleonOneBody e s t)ᴴ = nucleonOneBody e sᴴ tᴴ := by
  sorry

/-- Proof auxiliary · Hermiticity of the three Pauli matrices. -/
theorem pauli_conjTranspose (μ : Fin 3) : (pauli μ)ᴴ = pauli μ := by
  sorry

/-- Proof auxiliary · Each Pauli matrix squares to the identity. -/
theorem pauli_mul_self (μ : Fin 3) : pauli μ * pauli μ = 1 := by
  sorry

/-- Proof auxiliary · Isospin raising and lowering matrices are adjoints. -/
theorem isospinRaise_conjTranspose : isospinRaiseᴴ = isospinLower := by
  sorry

theorem isospinLower_conjTranspose : isospinLowerᴴ = isospinRaise := by
  sorry

/-- Isospin lowering-raising commutator equals neutron minus proton projection. -/
theorem isospinLower_raise_commutator :
    isospinLower * isospinRaise - isospinRaise * isospinLower =
      neutronProjector - protonProjector := by
  sorry

/-- Proof auxiliary · Fermi lowering and raising are adjoints. -/
theorem fermiLower_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    (fermiLower e)ᴴ = fermiRaise e := by
  sorry

/-- Formalization result · Difference of total transition strengths as a real expectation value. -/
theorem transitionStrength_sub {M : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (O O' : FockOp M) (ψ : Fock M) :
    transitionStrength b O ψ - transitionStrength b O' ψ =
      (⟪ψ, toFockCLM (Oᴴ * O - O'ᴴ * O') ψ⟫_ℂ).re := by
  sorry

/-- Formalization result · Expectation of neutron minus proton number in a normalized joint eigenstate. -/
theorem expect_neutron_sub_proton {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (ψ : Fock M)
    (N Z : ℕ) (hNorm : ‖ψ‖ = 1)
    (hNeutron : toFockCLM (neutronNumber e) ψ = (N : ℂ) • ψ)
    (hProton : toFockCLM (protonNumber e) ψ = (Z : ℂ) • ψ) :
    ⟪ψ, toFockCLM (neutronNumber e - protonNumber e) ψ⟫_ℂ = (N : ℂ) - Z := by
  sorry

theorem oneBody_single {M : ℕ} (m : Matrix (Fin M) (Fin M) ℂ) (a : Fin M) :
    toFockCLM (oneBody m) (EuclideanSpace.single ({a} : Finset (Fin M)) (1 : ℂ)) =
      ∑ b, m b a • EuclideanSpace.single ({b} : Finset (Fin M)) (1 : ℂ) := by
  sorry

end Coelestis.NuclearPhysics
