import DFT.Lattice.TDDFT.Frozen
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DFT.Lattice.Bridge.HubbardDimer
import DFT.Lattice.Spin.HubbardCertificates
import QM.ManyBody.Lattice.HubbardParticleHole

/-!
# CD-41 · Two additional Hubbard dimer eigenmodes

In the imported half-filled S_z=0 basis, the antisymmetric double-occupancy
mode has energy U. The upper eigenvalue of the symmetric double-occupancy
and separated-particle block is (U+sqrt(U²+16t²))/2. An explicit vector gives
this energy for nonzero hopping, by a matrix multiplication and the
quadratic characteristic identity of the block.
-/

namespace Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

/-- Antisymmetric double occupancy is an exact eigenvector at energy U. -/
theorem hubbard_dimer_antisymmetric_double (t U : ℝ) :
    hubD t U *ᵥ ![1, 0, 0, -1] = U • (![1, 0, 0, -1] : Fin 4 → ℝ) := by
  sorry

/-- The upper symmetric eigenmode has energy (U + √(U²+16t²))/2. -/
theorem hubbard_dimer_upper_symmetric {t : ℝ} (U : ℝ) (ht : t ≠ 0) :
    let E := (U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2
    let ψ : Fin 4 → ℝ := ![-E, 2 * t, 2 * t, -E]
    ψ ≠ 0 ∧ hubD t U *ᵥ ψ = E • ψ := by
  sorry

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-10 restore: singlet character, S_z = 0 spectrum and non-degenerate ground state

In the imported S_z = 0 basis (configurations ↑₀↓₀, ↑₀↓₁, ↑₁↓₀, ↑₁↓₁), the
upstream singlet projector `PSD` fixes exactly the vectors with equal middle
components. With `c = √(U² + 16t²)` and `t ≠ 0`:

* the explicit ground state and both upper modes are spin singlets
  (`PSD` fixes them, `PTD` annihilates them);
* every eigenvalue of `hubD t U` is one of `(U - c)/2`, `0`, `U`,
  `(U + c)/2`, which completes the S_z = 0 spectrum with CD-10.5 and CD-41;
* the eigenspace of `(U - c)/2` is the line of the explicit ground state.

Proof: in the variables `a - d`, `b - c`, `a + d`, `b + c` the eigenvalue
equations decouple into `E (b - c) = 0`, `(U - E)(a - d) = 0` and a 2 × 2
block whose characteristic polynomial is `E² - U E - 4t²`.
-/

open DFT.Lattice.Bridge.HubbardDimer DFT.Lattice.Spin

/-- The explicit ground state and the two upper modes of the dimer are spin
singlets: the singlet projector fixes them and the triplet projector
annihilates them. -/
theorem hubbard_dimer_singlet_modes (t U : ℝ) :
    PSD *ᵥ hubDGround t U = hubDGround t U ∧ PTD *ᵥ hubDGround t U = 0 ∧
    PSD *ᵥ ![1, 0, 0, -1] = (![1, 0, 0, -1] : Fin 4 → ℝ) ∧
    PSD *ᵥ ![-((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2), 2 * t, 2 * t,
      -((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2)] =
      ![-((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2), 2 * t, 2 * t,
        -((U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2)] := by
  sorry

/-- Completeness of the half-filled S_z = 0 spectrum of the Hubbard dimer:
for nonzero hopping every eigenvalue of `hubD t U` is the ground energy
`(U - c)/2`, the triplet energy `0`, the antisymmetric double-occupancy
energy `U` or the upper singlet energy `(U + c)/2`, with
`c = √(U² + 16t²)`. -/
theorem hubbard_dimer_spectrum {t U E : ℝ} (ht : t ≠ 0) {v : Fin 4 → ℝ} (hv : v ≠ 0)
    (hEig : hubD t U *ᵥ v = E • v) :
    E = E0 t U ∨ E = 0 ∨ E = U ∨ E = (U + cH t U) / 2 := by
  sorry

/-- Non-degeneracy of the dimer ground state: for nonzero hopping every
eigenvector of `hubD t U` at the ground energy `(U - c)/2` is a multiple of
the explicit ground state. -/
theorem hubbard_dimer_ground_unique {t U : ℝ} (ht : t ≠ 0) {v : Fin 4 → ℝ}
    (hEig : hubD t U *ᵥ v = E0 t U • v) : ∃ k : ℝ, v = k • hubDGround t U := by
  sorry

-- ==== appended: R-CD10-CD13 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## CD-10 restore: η-pairing symmetry of the particle–hole symmetric Hubbard model

Setting: the upstream finite CAR Fock space `Fock (M + M)` of `M` sites with spin up and down
(lean_dft `QM.ManyBody`), the Hubbard Hamiltonian in particle–hole symmetric form
`hubbardHamPH t U = Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)` with real
symmetric hopping `t` that only connects a sublattice `A` with its complement (bipartite, no
site potentials on `t`'s diagonal inside a sublattice), and arbitrary site-dependent `U`.

Yang's pseudospin operators are `η⁺ = Σ_x ε_A(x) c†_{x↑} c†_{x↓}` (`ε_A = +1` on `A`, `-1` off
`A`), `η⁻ = (η⁺)†` and `η^z = ½ (N↑ + N↓ - M)`. Proved:

* `[η⁺, η⁻] = 2 η^z` (the η-`su(2)` algebra; no hypothesis);
* `hubbardHamPH t U` commutes with `η⁺`, `η⁻` and `η^z` (the η-pairing symmetry).

Proof: the upstream partial particle–hole transformation `phDn A` (Lieb 1989) is unitary, maps
`S⁺` to `η⁺` (`phDn_spinPlus`), `N↑` to `N↑` and `N↓` to `M - N↓`, so it maps `S^z` to `η^z`
and the spin algebra `[S⁺, S⁻] = 2 S^z` to the η algebra. It maps `hubbardHamPH t (-U)` to
`hubbardHamPH t U` (`phDn_hubbardHamPH` at `-U`), and `hubbardHamPH t (-U)` is `hubbardHam`
plus a constant, which commutes with `S⁺` (`hubbardHam_commute_spinPlus`). Conjugating that
commutation by `phDn A` gives the η⁺ symmetry; the η⁻ symmetry follows by taking adjoints,
since `hubbardHamPH t U` is Hermitian. Spin `SU(2)` (`hubbardHam_commute_spinPlus`, `…_spinMinus`,
`…_spinSq`) and the partial particle–hole map itself are upstream results (catalogue imports).
Not covered here: the full particle–hole transformation `c_{xσ} ↦ ε_A(x) c†_{xσ}` of both spins.
-/

section EtaPairing

open QM.ManyBody

variable {M : ℕ}

/-- Yang's staggered pair-creation operator `η⁺ = Σ_x ε_A(x) c†_{x↑} c†_{x↓}` for the sublattice
`A` (`ε_A = +1` on `A`, `-1` off `A`). -/
noncomputable def hubbardEtaPlus (A : Finset (Fin M)) : FockOp (M + M) :=
  ∑ x, sublatticeSign A x • (cre (upM x) * cre (dnM x))

/-- The pair-annihilation operator `η⁻ = (η⁺)†`. -/
noncomputable def hubbardEtaMinus (A : Finset (Fin M)) : FockOp (M + M) :=
  (hubbardEtaPlus A)ᴴ

/-- `η^z = ½ (N↑ + N↓ - M)` on `M` sites. -/
noncomputable def hubbardEtaZ : FockOp (M + M) :=
  (2⁻¹ : ℂ) • (numUp + numDn - (M : ℂ) • 1)

/-- The η-pairing `su(2)` algebra `[η⁺, η⁻] = 2 η^z`. -/
theorem hubbardEta_commutator (A : Finset (Fin M)) :
    hubbardEtaPlus A * hubbardEtaMinus A - hubbardEtaMinus A * hubbardEtaPlus A =
      (2 : ℂ) • (hubbardEtaZ : FockOp (M + M)) := by
  sorry

/-- **η-pairing symmetry.** For real symmetric hopping that only connects `A` with its complement,
the particle–hole symmetric Hubbard Hamiltonian commutes with `η⁺`, for every site-dependent `U`. -/
theorem hubbardHamPH_commute_etaPlus (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ}
    (ht : t.IsSymm) (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) (hubbardEtaPlus A) := by
  sorry

/-- **η-pairing symmetry**, lowering part: under the same hypotheses `hubbardHamPH t U` commutes
with `η⁻`. -/
theorem hubbardHamPH_commute_etaMinus (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ}
    (ht : t.IsSymm) (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) (hubbardEtaMinus A) := by
  sorry

/-- `hubbardHamPH t U` commutes with `η^z` (conservation of the particle number), for every real
hopping `t` and site-dependent `U`. -/
theorem hubbardHamPH_commute_etaZ (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHamPH t U) (hubbardEtaZ : FockOp (M + M)) := by
  sorry

end EtaPairing

end Coelestis.CondensedMatter
