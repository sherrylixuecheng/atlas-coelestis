import CoelestisStatements.Response.EnergyDerivatives

/-!
# BS-08 · k·p perturbation theory: effective-mass tensor from interband momentum matrix elements (statement)

**Theory.** Near a band extremum at `k = 0` a Bloch state `e^{ik·r} u_{nk}` has a periodic part
obeying `H(k) u = E u` with `H(k) = H(0) + ħ k·p̂/m + ħ²k²/2m`. Expanding in the band basis at
`k = 0` (Bardeen 1938; Seitz; Luttinger–Kohn), second-order perturbation theory gives, in units
`ħ = m = 1`,

  `E_n(k) = E_n + k·P_nn + ½ Σ_ab k_a (1/m*)_ab k_b + …`,
  `(1/m*)_ab = δ_ab + 2 Σ_{m≠n} Re(P^a_nm P^b_mn) / (E_n − E_m)`:

the effective-mass tensor of band `n` is fixed by the interband momentum matrix elements and the
band gaps.

**Setting.** Finite band basis (a finite type `ι`, e.g. `Fin N`), in the orthonormal eigenbasis of
`H(0) = diagonal E` with real band energies `e : ι → ℝ`; band `n`; momentum components indexed by
a finite type `κ` (`Fin 3` in a crystal) with Hermitian matrices `P a` (the matrix elements
`P^a_mn = ⟨m|p̂_a|n⟩` in that basis); wavevector `k : κ → ℝ`, `|k|² = k ⬝ᵥ k`.

* `kpCoupling P k = Σ_a k_a P_a + (|k|²/2) 1` and `kpHamiltonian e P k = diagonal e + kpCoupling P k`
  (equal to fqchem's `perturbedHamiltonian e (kpCoupling P k) 1`).
* `kpSecondOrderEnergy e P n k = E_n + Re V(k)_nn + Σ_{m≠n} |V(k)_mn|² / (E_n − E_m)`, the band
  energy through second order in Rayleigh–Schrödinger perturbation theory (QM-06, fqchem
  `quadraticShift`), with `V = kpCoupling P k`. At zero gaps Lean divides by zero as zero; the
  non-degeneracy hypothesis is stated where it is needed.
* `bandMomentum P n a = Re P^a_nn` (real for Hermitian `P_a`).
* `inverseEffectiveMass e P n`, the tensor `(1/m*)_ab` above.
* `lowestBandEnergy e P k`, the exact lowest eigenvalue of `H(k)` (lean_dft `QM.Finite.groundEnergy`).

**Statements.**
* BS-08.1 `kpSecondOrderEnergy_eq_sum`: the explicit sum over states,
  `E_n⁽²⁾(k) = E_n + Σ_a k_a Re P^a_nn + |k|²/2 + Σ_{m≠n} |Σ_a k_a P^a_mn|² / (E_n − E_m)`.
* BS-08.2 `kpSecondOrderEnergy_eq`: for Hermitian `P`, `E_n⁽²⁾(k) = E_n + p·k + ½ kᵀ (1/m*) k`.
* BS-08.3 `inverseEffectiveMass_isSymm`: `(1/m*)` is symmetric.
* BS-08.4 `isInverseEffectiveMass_iff`: a symmetric `M` reproduces the second-order energy for all
  `k` iff `M = 1/m*` (the tensor is the quadratic coefficient, uniquely).
* BS-08.5 `coefficientEquations_kp`: for a non-degenerate band, fqchem's second-order coefficient
  equations for `H(k)` are solvable and every solution has `E_n + E₁ + E₂ = E_n + p·k + ½ kᵀ (1/m*) k`.
* BS-08.6 `lowestBandEnergy_isBigO`: if band `n` is the strict lowest band at `k = 0`, the exact
  lowest eigenvalue obeys `E(k) = E_n + p·k + ½ kᵀ (1/m*) k + O(‖k‖³)`.
* BS-08.7 `tendsto_secondDifference_lowestBand`: under the same hypothesis, along every direction
  `k` the second difference `[E(hk) − 2E(0) + E(−hk)] / h²` tends to `kᵀ (1/m*) k`.

**Not covered.** For a band that is not the lowest one, the identification of `1/m*` with the
second derivative of the exact eigenvalue branch through `E_n` (analytic perturbation theory,
Rellich–Kato) is not proved: there the result is the Rayleigh–Schrödinger second-order statement
(BS-08.1–BS-08.5) only. For the lowest band the second derivative is given as a Taylor coefficient
with cubic remainder and as a second-difference limit, not as Mathlib's iterated derivative.
Not covered either: degenerate bands (valence-band tops of cubic semiconductors, Luttinger
parameters, Kane model), spin–orbit coupling, the truncation error of a finite band basis, the
continuum Bloch Hamiltonian and the derivation of `P` from it (Bloch theorem SS-04 is only a
conceptual dependency), and the effective-mass theorem for envelope functions (BS-09).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/KdotP.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id BS-08
(propositions BS-08.1–BS-08.7).
-/

namespace Coelestis.SolidElectronic

open Matrix Filter Asymptotics FQChem.StatePrep.PerturbationTheory Coelestis.Response
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The k·p perturbation `V(k) = Σ_a k_a P_a + (|k|²/2) 1` (units `ħ = m = 1`). -/
noncomputable def kpCoupling (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) : Matrix ι ι ℂ :=
  ∑ a, (k a : ℂ) • P a + (((k ⬝ᵥ k) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- The k·p Hamiltonian in the band basis at `k = 0`:
`H(k) = diagonal E + Σ_a k_a P_a + (|k|²/2) 1`. -/
noncomputable def kpHamiltonian (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal (fun m => (e m : ℂ)) + kpCoupling P k

/-- The band energy of band `n` through second order in Rayleigh–Schrödinger perturbation theory
(QM-06): `E_n + Re V(k)_nn + E⁽²⁾`, with fqchem's `quadraticShift`
`E⁽²⁾ = Σ_{m≠n} |V(k)_mn|² / (E_n − E_m)`. -/
noncomputable def kpSecondOrderEnergy (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι) (k : κ → ℝ) :
    ℝ :=
  e n + (kpCoupling P k n n).re + quadraticShift e (kpCoupling P k) n

/-- The intraband momentum of band `n`, `p_a = Re P^a_nn`. -/
def bandMomentum (P : κ → Matrix ι ι ℂ) (n : ι) : κ → ℝ :=
  fun a => (P a n n).re

/-- The k·p inverse effective-mass tensor of band `n` (units `ħ = m = 1`),
`(1/m*)_ab = δ_ab + 2 Σ_{m≠n} Re(P^a_nm P^b_mn) / (E_n − E_m)`. -/
noncomputable def inverseEffectiveMass [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ)
    (n : ι) : Matrix κ κ ℝ :=
  Matrix.of fun a b => (1 : Matrix κ κ ℝ) a b +
    2 * ∑ m ∈ Finset.univ.erase n, (P a n m * P b m n).re / (e n - e m)

/-- The exact lowest eigenvalue of `H(k)`: lean_dft's `QM.Finite.groundEnergy`. -/
noncomputable def lowestBandEnergy (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) : ℝ :=
  QM.Finite.groundEnergy (kpHamiltonian e P k)

/-! ### BS-08 -/

/-- **BS-08.1 · Second-order k·p band energy as a sum over states.** For any matrices `P_a`,
`E_n⁽²⁾(k) = E_n + Σ_a k_a Re P^a_nn + |k|²/2 + Σ_{m≠n} |Σ_a k_a P^a_mn|² / (E_n − E_m)`. -/
theorem kpSecondOrderEnergy_eq_sum (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι) (k : κ → ℝ) :
    kpSecondOrderEnergy e P n k = e n + bandMomentum P n ⬝ᵥ k + (k ⬝ᵥ k) / 2 +
      ∑ m ∈ Finset.univ.erase n,
        Complex.normSq (∑ a, (k a : ℂ) * P a m n) / (e n - e m) := by
  sorry

/-- **BS-08.2 · Effective-mass form of the second-order band energy.** For Hermitian `P_a`,
`E_n⁽²⁾(k) = E_n + p·k + ½ Σ_ab k_a (1/m*)_ab k_b` with `p_a = Re P^a_nn` and the k·p inverse
effective-mass tensor `(1/m*)_ab = δ_ab + 2 Σ_{m≠n} Re(P^a_nm P^b_mn) / (E_n − E_m)`. -/
theorem kpSecondOrderEnergy_eq [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (k : κ → ℝ) :
    kpSecondOrderEnergy e P n k =
      e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k) := by
  sorry

omit [Fintype κ] in
/-- **BS-08.3 · Symmetry of the inverse effective-mass tensor.** For Hermitian `P_a`,
`(1/m*)_ab = (1/m*)_ba`. -/
theorem inverseEffectiveMass_isSymm [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) : (inverseEffectiveMass e P n).IsSymm := by
  sorry

/-- **BS-08.4 · The effective-mass tensor is determined by the second-order band energy.** For
Hermitian `P_a`, a real symmetric matrix `M` satisfies
`E_n⁽²⁾(k) = E_n + p·k + ½ kᵀ M k` for every `k` iff `M` is the k·p inverse effective-mass
tensor. -/
theorem isInverseEffectiveMass_iff [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (M : Matrix κ κ ℝ) :
    (M.IsSymm ∧ ∀ k : κ → ℝ,
        kpSecondOrderEnergy e P n k = e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ M *ᵥ k)) ↔
      M = inverseEffectiveMass e P n := by
  sorry

/-- **BS-08.5 · Link to the Rayleigh–Schrödinger coefficient equations (QM-06).** For a
non-degenerate band `n` (`E_m ≠ E_n` for `m ≠ n`) and Hermitian `P_a`, fqchem's second-order
coefficient equations for `H(k) = diagonal E + V(k)` have a solution, and for every solution
`E_n + E₁ + E₂ = E_n + p·k + ½ kᵀ (1/m*) k`. -/
theorem coefficientEquations_kp [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (hNondeg : Nondegenerate e n) (k : κ → ℝ) :
    (∃ c₁ c₂ E₁ E₂, CoefficientEquations e (kpCoupling P k) n c₁ c₂ E₁ E₂) ∧
    ∀ c₁ c₂ E₁ E₂, CoefficientEquations e (kpCoupling P k) n c₁ c₂ E₁ E₂ →
      (e n : ℂ) + E₁ + E₂ =
        ((e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k) : ℝ) :
          ℂ) := by
  sorry

/-- **BS-08.6 · Exact lowest band near `k = 0`.** If band `n` is the strict lowest band at
`k = 0` and the `P_a` are Hermitian, the exact lowest eigenvalue of `H(k)` satisfies
`E(k) = E_n + p·k + ½ kᵀ (1/m*) k + O(‖k‖³)` as `k → 0`. -/
theorem lowestBandEnergy_isBigO [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (hGround : IsSimpleGround e n) :
    (fun k => lowestBandEnergy e P k - (e n + bandMomentum P n ⬝ᵥ k +
        (1 / 2) * (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k))) =O[𝓝 0] fun k => ‖k‖ ^ 3 := by
  sorry

/-- **BS-08.7 · Effective mass as the second derivative of the exact lowest band along each
direction.** Under the hypotheses of BS-08.6, for every direction `k`,
`[E(hk) − 2E(0) + E(−hk)] / h² → kᵀ (1/m*) k` as `h → 0`, `h ≠ 0`. -/
theorem tendsto_secondDifference_lowestBand [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ)
    (n : ι) (hHerm : ∀ a, (P a).IsHermitian) (hGround : IsSimpleGround e n) (k : κ → ℝ) :
    Tendsto (fun h : ℝ =>
        (lowestBandEnergy e P (h • k) - 2 * lowestBandEnergy e P 0 +
          lowestBandEnergy e P ((-h) • k)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k)) := by
  sorry

/-- Two bands with energies `0` and `Δ` at `k = 0`. -/
def twoBandEnergies (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- One direction; interband momentum `⟨0|p̂|1⟩ = p`, no intraband momentum. -/
def twoBandMomentum (p : ℂ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![0, p; (starRingEnd ℂ) p, 0]

theorem twoBand_ground {Δ : ℝ} (hΔ : 0 < Δ) :
    Coelestis.Response.IsSimpleGround (twoBandEnergies Δ) 0 := by
  sorry

theorem twoBand_hermitian (p : ℂ) (a : Fin 1) : (twoBandMomentum p a).IsHermitian := by
  sorry

/-- Inverse effective mass of band 0 (the lower band when `Δ > 0`), `1/m* = 1 − 2|p|²/Δ`. -/
theorem twoBand_lower (Δ : ℝ) (p : ℂ) (a b : Fin 1) :
    inverseEffectiveMass (twoBandEnergies Δ) (twoBandMomentum p) 0 a b =
      1 - 2 * Complex.normSq p / Δ := by
  sorry

/-- Inverse effective mass of band 1 (the upper band when `Δ > 0`), `1/m* = 1 + 2|p|²/Δ`. -/
theorem twoBand_upper (Δ : ℝ) (p : ℂ) (a b : Fin 1) :
    inverseEffectiveMass (twoBandEnergies Δ) (twoBandMomentum p) 1 a b =
      1 + 2 * Complex.normSq p / Δ := by
  sorry

/-- at `k = 0` the k·p Hamiltonian is `diagonal E`. -/
@[simp]
theorem kpHamiltonian_zero (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) :
    kpHamiltonian e P 0 = Matrix.diagonal (fun m => (e m : ℂ)) := by
  sorry

/-- at `k = 0` the second-order energy is the band energy `E_n`. -/
@[simp]
theorem kpSecondOrderEnergy_zero (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) (n : ι) :
    kpSecondOrderEnergy e P n 0 = e n := by
  sorry

end Coelestis.SolidElectronic
