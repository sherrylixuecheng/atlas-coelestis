import QM.ManyBody.RDM2
import QM.ManyBody.QuasiFree
import Mathlib.Analysis.Complex.Order

/-!
# Sum rule of the exchange–correlation hole (finite orbital basis)

Second quantization on `M` spin orbitals (lean_dft's `Fock M`, vendored). For a state `Ψ` the
one-body reduced density matrix is `γ_ij = ⟨c_i† c_j⟩` (`rdm1`) with orbital occupations
`n_i = γ_ii`, and the two-body matrix is `D_{ij,kl} = ⟨c_i† c_j† c_l c_k⟩` (`rdm2`). The pair
density is `P(i, j) = D_{ij,ij} = ⟨c_i† c_j† c_j c_i⟩` (`pairDensity`; no factor `1/2`), and the
exchange–correlation hole around a reference electron in orbital `i` is
`n_xc(i, j) = P(i, j)/n_i − n_j` (`xcHole`), the conditional density of the other electrons
minus the unconditional density.

Results:
* `xcHole_sum`: for an `N`-particle state (`IsNState N Ψ`) and `n_i ≠ 0`,
  `∑_j n_xc(i, j) = −1`: the hole contains exactly one electron.
* `xcHole_slater`: for a Slater determinant `slaterState u s` (unitary `u`), the hole is pure
  exchange, `n_xc(i, j) = −|γ_ij|² / γ_ii`.
* `xcHole_slater_nonpos`: for a Slater determinant the hole is nonpositive everywhere,
  `n_xc(i, j) ≤ 0` (in the order of `ℂ`, i.e. a real number `≤ 0`).

Version: finite orthonormal spin-orbital basis, pure `N`-particle states, pair density without
the conventional factor `1/2` (so `∑_j P(i, j) = (N − 1) n_i`), hole defined only where
`n_i ≠ 0`. Assumptions are explicit: `hΨ` (normalized eigenstate of the particle number), `hu`
(unitary orbital rotation), `hn` (`n_i ≠ 0`).

Upstream: the contraction `∑_k D_{ik,jk} = (N − 1) γ_ij` (`sum_rdm2_contract`), the trace
`tr γ = N` (`trace_rdm1`), the Slater two-body formula `D_{ij,kl} = γ_ik γ_jl − γ_il γ_jk`
(`rdm2_slater`), Hermiticity and positivity of `γ` (`rdm1_isHermitian`, `rdm1_posSemidef`) are
lean_dft results (`QM.ManyBody.RDM2`, `QM.ManyBody.QuasiFree`, `QM.ManyBody.RDM`), used as they
are. This file adds only the definitions of the pair density and the hole and the two corollaries.

Proof sketch. `∑_j P(i,j)/n_i − ∑_j n_j = (N − 1) n_i/n_i − N = −1`. For a determinant
`P(i, j) = n_i n_j − γ_ij γ_ji` and `γ_ji = γ_ij*`, so `n_xc(i, j) = −|γ_ij|²/n_i`, with
`n_i ≥ 0` real from positivity of `γ`.

Not covered: the continuum (real-space) hole `n_xc(r, r')`, spin-resolved holes and the
separate exchange and correlation sum rules (`∫ n_x = −1`, `∫ n_c = 0`) for correlated states,
ensembles, and the coupling-constant-averaged hole of density-functional theory.

Sources (pending verification): Slater, *Phys. Rev.* 81, 385 (1951); Gunnarsson & Lundqvist,
*Phys. Rev. B* 13, 4274 (1976); Parr & Yang, *Density-Functional Theory of Atoms and Molecules*,
§2.4 and §3.4.

Catalogue id: MB-38. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open QM.ManyBody Matrix
open scoped ComplexOrder

variable {M : ℕ}

/-- Pair density `P(i, j) = ⟨c_i† c_j† c_j c_i⟩ = D_{ij,ij}` (no factor `1/2`). -/
noncomputable def pairDensity (Ψ : Fock M) (i j : Fin M) : ℂ :=
  rdm2 Ψ (i, j) (i, j)

/-- Exchange–correlation hole `n_xc(i, j) = P(i, j)/n_i − n_j` around an electron in orbital
`i`. -/
noncomputable def xcHole (Ψ : Fock M) (i j : Fin M) : ℂ :=
  pairDensity Ψ i j / rdm1 Ψ i i - rdm1 Ψ j j

/-- **Sum rule of the exchange–correlation hole.** For an `N`-particle state and an occupied
reference orbital (`n_i ≠ 0`), `∑_j n_xc(i, j) = −1`. -/
theorem xcHole_sum {N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ) (i : Fin M)
    (hn : rdm1 Ψ i i ≠ 0) :
    ∑ j, xcHole Ψ i j = -1 := by
  have htr : ∑ j, rdm1 Ψ j j = (N : ℂ) := by
    rw [← trace_rdm1 hΨ]
    rfl
  unfold xcHole pairDensity
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_rdm2_contract hΨ.2 i i, htr,
    mul_div_assoc, div_self hn, mul_one]
  ring

/-- **Exchange hole of a Slater determinant.** For `Ψ = slaterState u s` with `u` unitary and
`n_i ≠ 0`, `n_xc(i, j) = −|γ_ij|² / γ_ii`. -/
theorem xcHole_slater {u : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (s : Finset (Fin M)) (i j : Fin M) (hn : rdm1 (slaterState u s) i i ≠ 0) :
    xcHole (slaterState u s) i j =
      -((Complex.normSq (rdm1 (slaterState u s) i j) : ℝ) : ℂ) / rdm1 (slaterState u s) i i := by
  have hji : rdm1 (slaterState u s) j i = star (rdm1 (slaterState u s) i j) :=
    ((rdm1_isHermitian (slaterState u s)).apply j i).symm
  have hns : rdm1 (slaterState u s) i j * star (rdm1 (slaterState u s) i j) =
      ((Complex.normSq (rdm1 (slaterState u s) i j) : ℝ) : ℂ) :=
    Complex.mul_conj _
  unfold xcHole pairDensity
  rw [rdm2_slater hu s i j i j, hji, hns]
  field_simp <;> ring

/-- **The Slater exchange hole is nonpositive:** `n_xc(i, j) ≤ 0` (a real number `≤ 0`) for
every `j`, whenever `n_i ≠ 0`. -/
theorem xcHole_slater_nonpos {u : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (s : Finset (Fin M)) (i j : Fin M) (hn : rdm1 (slaterState u s) i i ≠ 0) :
    xcHole (slaterState u s) i j ≤ 0 := by
  have hγ : 0 ≤ rdm1 (slaterState u s) i i := (rdm1_posSemidef (slaterState u s)).diag_nonneg
  rw [Complex.nonneg_iff] at hγ
  have hγeq : rdm1 (slaterState u s) i i = (((rdm1 (slaterState u s) i i).re : ℝ) : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; linarith [hγ.2])
  rw [xcHole_slater hu s i j hn, hγeq]
  have hval : -((Complex.normSq (rdm1 (slaterState u s) i j) : ℝ) : ℂ) /
      (((rdm1 (slaterState u s) i i).re : ℝ) : ℂ) =
      ((-(Complex.normSq (rdm1 (slaterState u s) i j) / (rdm1 (slaterState u s) i i).re) : ℝ) :
        ℂ) := by
    push_cast <;> ring
  rw [hval, ← Complex.ofReal_zero, Complex.real_le_real, neg_nonpos]
  exact div_nonneg (Complex.normSq_nonneg _) hγ.1

end Coelestis.ManyBody
