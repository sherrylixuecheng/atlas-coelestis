import QM.ManyBody.Wavefunction.Brillouin
import CoelestisStatements.Correlation.MollerPlesset

/-!
# MB-32 · Slater–Condon discharge of the Møller–Plesset hypotheses (statement)

**Theory.** For the second-quantized Hamiltonian with one- and two-body parts,
`H = Σ_pq h_pq c†_p c_q + ½ Σ V_{pq,rs} c†_p c†_q c_s c_r`, the matrix element between two Slater
determinants depends only on how many spin-orbitals they differ by. There are four cases:
* no difference: `Σ_{i ∈ occ} h_ii + ½ Σ_{i,j ∈ occ} (V_{ij,ij} − V_{ij,ji})`;
* one substitution `i → a`: `± F_ai`, the Fock matrix of the reference;
* two substitutions `ij → ab`: `± ⟨ab||ij⟩`;
* three or more: zero.

**Setting (which version).** Finite basis of `M` spin-orbitals and the lean_dft finite Fock space
(`QM.ManyBody.Fock`, Jordan–Wigner signs). `h` and `V` are arbitrary complex tensors, and `V` is not
assumed antisymmetric, so the integrals take the direct-minus-exchange form
`⟨ab||ij⟩ = ½ (V_{ab,ij} − V_{ab,ji} − V_{ba,ij} + V_{ba,ji})` (`antisymmetrizedIntegral`).
The determinants are the `N`-electron occupied sets `Determinant (Fin M) N` of CR-04, and `hamDet`
is `H` restricted to them. The signs are the explicit CAR signs `singleSign` and `doubleSign`
of lean_dft.

**Upstream.** lean_dft `QM.ManyBody.Wavefunction.SlaterCondon` already proves the four rules on all
of Fock space (`ham_apply_diag`, `ham_apply_single`, `ham_apply_double`, `ham_apply_eq_zero`;
`slaterCondon_*` in inner-product form). This entry restates them on CR-04's `N`-electron
determinants. Items 6–8 are exactly the hypotheses `hBrillouin`, `hTwoBody` and `hDoubles` of
CR-04.8/.9 (`Coelestis.Correlation.mp2_spinOrbital`, `moller_plesset`). Items 9 and 10 are CR-04.8/.9
with those hypotheses discharged, for the lean_dft Hamiltonian and the fluctuation potential
`W = H − diagonal (Σ_{p ∈ s} ε_p)` (`mpFluctuation`).

**Assumptions.** The physical assumptions are explicit hypotheses:
* `hFockBlock`: the Fock matrix of the reference has no occupied–virtual block. lean_dft
  `fockMatrix_eq_zero` derives this for a determinant stationary under orbital rotations (MF-04).
* `hHerm`: `H` is Hermitian.
* `haufbau`: occupied orbital energies lie below virtual ones.

The orbital energies `ε` are otherwise arbitrary. For the identities they need not be the
diagonal of the Fock matrix.

**Not covered.** Determinants in a non-orthonormal or rotated orbital basis; a general
`u ∈ U(M)` reduces to this case by rotating `h` and `V`, but that reduction is not stated here.
Also not covered: the derivation of `h`, `V` from real-space one- and two-electron integrals,
spin integration (spatial-orbital forms), and matrix elements between determinants with different
particle numbers (zero by lean_dft `ham_apply_eq_zero_of_card_ne`, not restated).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ManyBody/SlaterCondon.lean` under the same names. Catalogue id MB-32;
the upstream lean_dft rules are MB-31.
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody Coelestis.Correlation Coelestis.QuantumFoundations

variable {M N : ℕ}

/-- The second-quantized Hamiltonian `H = Σ h_pq c†_p c_q + ½ Σ V_{pq,rs} c†_p c†_q c_s c_r`
(lean_dft `ham h V`) restricted to the `N`-electron determinants: `⟨Φ_s|H|Φ_t⟩`. -/
noncomputable def hamDet (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    Matrix (Determinant (Fin M) N) (Determinant (Fin M) N) ℂ :=
  (ham h V).submatrix Subtype.val Subtype.val

/-- The Møller–Plesset fluctuation potential `W = H − F` in the determinant basis, with
`F = diagonal (Σ_{p ∈ s} ε_p)` the unperturbed operator `Σ_p ε_p c†_p c_p`. -/
noncomputable def mpFluctuation (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) :
    Matrix (Determinant (Fin M) N) (Determinant (Fin M) N) ℂ :=
  hamDet h V - Matrix.diagonal (fun s => (detEnergy ε s : ℂ))

/-- The antisymmetrized two-electron integral of a double substitution `ij → ab`,
`½ (V_{ab,ij} − V_{ab,ji} − V_{ba,ij} + V_{ba,ji})`. For a tensor with the pair symmetry
`V_{ab,ij} = V_{ba,ji}` this is `⟨ab||ij⟩ = V_{ab,ij} − V_{ab,ji}`. -/
noncomputable def antisymmetrizedIntegral (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) : ℂ :=
  2⁻¹ * (V (a, b) (i, j) - V (a, b) (j, i) - V (b, a) (i, j) + V (b, a) (j, i))

/-! ### The Slater–Condon rules on `N`-electron determinants -/

/-- **MB-32.1 · Diagonal rule.**
`⟨Φ_g|H|Φ_g⟩ = Σ_{i ∈ g} h_ii + ½ Σ_{i,j ∈ g} (V_{ij,ij} − V_{ij,ji})`. -/
theorem hamDet_diag (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g : Determinant (Fin M) N) :
    hamDet h V g g =
      ∑ i ∈ g.val, h i i + 2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) := by
  sorry

/-- **MB-32.2 · Single-substitution rule.** If `s` replaces `i ∈ g` by `a ∉ g`
(`g \ s = {i}`, `s \ g = {a}`), then `⟨Φ_s|H|Φ_g⟩ = ± F_ai`, with `F` the Fock matrix of `Φ_g`
(lean_dft `fockMatrix`) and the CAR sign `singleSign g i a`. -/
theorem hamDet_single (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g s : Determinant (Fin M) N) (i a : Fin M)
    (hocc : g.val \ s.val = {i}) (hvirt : s.val \ g.val = {a}) :
    hamDet h V s g = singleSign g.val i a * fockMatrix h V g.val a i := by
  sorry

/-- **MB-32.3 · Double-substitution rule.** If `s` replaces `i, j ∈ g` by `a, b ∉ g`
(`g \ s = {i, j}`, `s \ g = {a, b}`), then `⟨Φ_s|H|Φ_g⟩ = ± ⟨ab||ij⟩`, with the CAR sign
`doubleSign g i j a b`. -/
theorem hamDet_double (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g s : Determinant (Fin M) N)
    (i j a b : Fin M) (hij : i ≠ j) (hab : a ≠ b)
    (hocc : g.val \ s.val = {i, j}) (hvirt : s.val \ g.val = {a, b}) :
    hamDet h V s g = doubleSign g.val i j a b * antisymmetrizedIntegral V i j a b := by
  sorry

/-- **MB-32.4 · Three or more substitutions.** If `s` differs from `g` by more than two
orbitals, `⟨Φ_s|H|Φ_g⟩ = 0`. -/
theorem hamDet_eq_zero_of_two_lt (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (g s : Determinant (Fin M) N)
    (hrank : 2 < excitationRank g s) :
    hamDet h V s g = 0 := by
  sorry

/-- **MB-32.5 · Antisymmetry of `⟨ab||ij⟩` in the occupied pair.** -/
theorem antisymmetrizedIntegral_swap_occ (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) :
    antisymmetrizedIntegral V j i a b = -antisymmetrizedIntegral V i j a b := by
  sorry

/-- **MB-32.6 · Antisymmetry of `⟨ab||ij⟩` in the virtual pair.** -/
theorem antisymmetrizedIntegral_swap_virt (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) :
    antisymmetrizedIntegral V i j b a = -antisymmetrizedIntegral V i j a b := by
  sorry

/-! ### Discharging the hypotheses of CR-04.8 and CR-04.9 -/

/-- The Møller–Plesset split `F + W` of the determinant Hamiltonian returns `H`. -/
theorem mpHamiltonian_mpFluctuation (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) :
    mpHamiltonian (detEnergy ε) (mpFluctuation (N := N) h V ε) = hamDet h V := by
  sorry

/-- The fluctuation potential is Hermitian when `H` is. -/
theorem mpFluctuation_isHermitian (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ)
    (hHerm : (ham h V).IsHermitian) :
    (mpFluctuation (N := N) h V ε).IsHermitian := by
  sorry

/-- **MB-32.7 · Brillouin hypothesis of CR-04.8/.9.** If the Fock matrix of `Φ_g` has no
occupied–virtual block (`F_ai = 0`, which lean_dft `fockMatrix_eq_zero` derives for a
Hartree–Fock stationary determinant), `H` does not couple `Φ_g` to single substitutions. -/
theorem brillouin_singles (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0) :
    ∀ s, excitationRank g s = 1 → mpHamiltonian (detEnergy ε) (mpFluctuation h V ε) s g = 0 := by
  sorry

/-- **MB-32.8 · Two-body truncation hypothesis of CR-04.8/.9.** -/
theorem twoBody_truncation (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N) :
    ∀ s, 2 < excitationRank g s → mpHamiltonian (detEnergy ε) (mpFluctuation h V ε) s g = 0 := by
  sorry

/-- **MB-32.9 · Slater–Condon doubles hypothesis of CR-04.8/.9.**
`|⟨Φ_{ij}^{ab}|W|Φ_g⟩|² = |⟨ab||ij⟩|²`. -/
theorem doubles_normSq (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N) :
    ∀ (s : Determinant (Fin M) N) (i j a b : Fin M), i ≠ j → a ≠ b →
      g.val \ s.val = {i, j} → s.val \ g.val = {a, b} →
      Complex.normSq (mpFluctuation h V ε s g) =
        Complex.normSq (antisymmetrizedIntegral V i j a b) := by
  sorry

/-- **MB-32.12 · Spin-orbital MP2 from the second-quantized Hamiltonian.** For the lean_dft
one- plus two-body Hamiltonian, any orbital energies `ε` and a reference determinant whose Fock
matrix has no occupied–virtual block, the MP2 sum of CR-04 equals
`¼ Σ_{i,j ∈ occ} Σ_{a,b ∉ occ} |⟨ab||ij⟩|² / (ε_i + ε_j − ε_a − ε_b)`. -/
theorem mp2_spinOrbital_of_slaterCondon (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0) :
    mp2Energy (detEnergy ε) (mpFluctuation h V ε) g =
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) := by
  sorry

/-- **MB-32.13 · Møller–Plesset through second order from the second-quantized Hamiltonian.**
For a Hermitian lean_dft Hamiltonian, an aufbau reference whose Fock matrix has no
occupied–virtual block, and any solution of the Rayleigh–Schrödinger equations for `F + W`:
`E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`; `E⁽⁰⁾ + E⁽¹⁾` is the Slater–Condon diagonal element (the Hartree–Fock
energy); `E⁽²⁾` is the spin-orbital MP2 formula; and it is `≤ 0`. -/
theorem moller_plesset_of_slaterCondon (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (ε : Fin M → ℝ) (g : Determinant (Fin M) N)
    (hHerm : (ham h V).IsHermitian)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0)
    (ψ : ℕ → Determinant (Fin M) N → ℂ) (E : ℕ → ℂ)
    (hRS : RSEquations (detEnergy ε) (mpFluctuation h V ε) g ψ E) :
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      E 2 = (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 := by
  sorry

end Coelestis.ManyBody
