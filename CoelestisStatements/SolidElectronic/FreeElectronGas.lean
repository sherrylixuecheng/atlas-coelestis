import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Stoodfast.Physics.StatMech.FermiGas

/-!
# BS-02 · Sommerfeld free-electron gas (statement)

**Theory.** In Sommerfeld's model of a metal (1928) the conduction electrons are independent
spin-1/2 fermions of mass `m` moving freely in a box of volume `V`. A one-electron plane wave
`e^{i k·r}` has energy `ε(k) = ħ²|k|²/(2m)`. Periodic (Born–von Kármán) boundary conditions in a
cube of side `ℓ` allow exactly the wavevectors `k = (2π/ℓ) m` with `m ∈ ℤ³`, one per volume
`(2π)³/V` of `k`-space. In the ground state the `N` electrons fill, two per wavevector (spin up
and spin down), all states inside the Fermi sphere `|k| ≤ k_F`. Counting the states gives

* electron density `n = N/V = k_F³/(3π²)`, i.e. `k_F = (3π² n)^{1/3}`;
* Fermi energy `E_F = ħ² k_F²/(2m) = (ħ²/(2m)) (3π² n)^{2/3}`;
* number of states with energy at most `E`: `𝒩(E) = (V/(3π²)) (2mE/ħ²)^{3/2}`;
* density of states `g(E) = d𝒩/dE = (V/(2π²)) (2m/ħ²)^{3/2} √E`;
* and `∫₀^{E_F} g(E) dE = N`.

**Setting.** Three dimensions; `k`-space is `EuclideanSpace ℝ (Fin 3)` with Mathlib's Lebesgue
measure, whose ball volume `4π r³/3` (`EuclideanSpace.volume_closedBall_fin_three`) is the only
geometric input. `V`, `m`, `ħ` are real parameters with `0 < m`, `0 < ħ` (and `0 ≤ V`).
The prefactor of `g` is Stoodfast's `dosPrefactor m ħ = (2m/ħ²)^{3/2}/(2π²)` (density of states
per unit volume; Stoodfast takes it as a cited definition, and here it is derived).

**Two levels of counting.**
1. `planeWaveCount ℓ k_F` counts the integer vectors `m ∈ ℤ³` with `|(2π/ℓ) m| ≤ k_F`, i.e. the
   allowed Born–von Kármán wavevectors in the Fermi sphere. `tendsto_two_mul_planeWaveCount_div`
   proves that `2 · planeWaveCount ℓ k_F / ℓ³ → k_F³/(3π²)` as `ℓ → ∞` (thermodynamic limit at
   fixed `k_F`): the exact lattice count becomes the density `n`. This is the step that justifies
   replacing the sum over `k` by `V/(2π)³ ∫ d³k`.
2. In the continuum, `stateCount V m ħ E = 2 · V/(2π)³ · vol{k : ħ²|k|²/(2m) ≤ E}`; its closed
   form, derivative (the density of states) and integral are exact identities.

**Assumptions.** Non-interacting electrons (no Coulomb repulsion, no ionic potential), parabolic
dispersion `ħ²k²/(2m)`, spin degeneracy 2, zero temperature (sharp Fermi sphere), periodic
boundary conditions in a cube.

**Not covered here.** Finite temperature and the Sommerfeld expansion (Stoodfast's Fermi–Dirac
integrals cover those, see the note in the catalogue); other box shapes or hard-wall boundary
conditions; the rate of convergence of the lattice count (Gauss sphere problem); dimensions other
than three; interacting electrons (Fermi-liquid theory, Luttinger's theorem BS-11); band structure
(BS-01, BS-03); the identification of `k_F` with the ground state of a many-body Hamiltonian.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/FreeElectronGas.lean` under the same names.
Catalogue id BS-02 (propositions BS-02.1 to BS-02.7).
-/

noncomputable section

namespace Coelestis.SolidElectronic

open Real MeasureTheory Filter Topology

/-- Number of Born–von Kármán wavevectors `k = (2π/ℓ) m`, `m ∈ ℤ³`, of a cube of side `ℓ` that lie
in the closed Fermi sphere `|k| ≤ k_F`: the integer vectors with `(2π/ℓ)² (m₁² + m₂² + m₃²) ≤ k_F²`.
Each such wavevector carries two electron states (spin up and down). -/
def planeWaveCount (ℓ kF : ℝ) : ℕ :=
  Nat.card {m : Fin 3 → ℤ // (2 * π / ℓ) ^ 2 * ∑ i, ((m i : ℤ) : ℝ) ^ 2 ≤ kF ^ 2}

/-- Continuum number of one-electron states (spin included) with energy `ħ²|k|²/(2m) ≤ E` in a box
of volume `V`: two spin states times `V/(2π)³` states per unit `k`-space volume times the volume of
the region `{k : ħ²|k|²/(2m) ≤ E}` (Lebesgue measure on `ℝ³`). -/
def stateCount (V m hbar E : ℝ) : ℝ :=
  2 * V / (2 * π) ^ 3 *
    (volume {k : EuclideanSpace ℝ (Fin 3) | hbar ^ 2 * ‖k‖ ^ 2 / (2 * m) ≤ E}).toReal

/-- Free-electron density of states of a box of volume `V`,
`g(E) = V (2m/ħ²)^{3/2} √E / (2π²)`, using Stoodfast's per-volume prefactor `dosPrefactor`. -/
def densityOfStates (V m hbar E : ℝ) : ℝ :=
  V * Stoodfast.Physics.StatMech.FermiGas.dosPrefactor m hbar * Real.sqrt E

/-- Fermi wavevector of a free-electron gas of density `n`: `k_F = (3π² n)^{1/3}`. -/
def fermiWavevector (n : ℝ) : ℝ := (3 * π ^ 2 * n) ^ (1 / 3 : ℝ)

/-- **BS-02.1 · Thermodynamic limit of the plane-wave count.** For a Fermi wavevector `k_F > 0`,
twice the number of Born–von Kármán wavevectors of a cube of side `ℓ` inside the Fermi sphere,
divided by the volume `ℓ³`, tends to `k_F³/(3π²)` as `ℓ → ∞`. -/
theorem tendsto_two_mul_planeWaveCount_div {kF : ℝ} (hkF : 0 < kF) :
    Tendsto (fun ℓ : ℝ => 2 * (planeWaveCount ℓ kF : ℝ) / ℓ ^ 3) atTop
      (𝓝 (kF ^ 3 / (3 * π ^ 2))) := by
  sorry

/-- **BS-02.2 · Electron number of a filled Fermi sphere.** Two spin states times `V/(2π)³` times
the volume `4π k_F³/3` of the Fermi sphere (Mathlib's ball volume) is `N = V k_F³/(3π²)`. -/
theorem two_mul_volume_fermiSphere {V kF : ℝ} (hkF : 0 ≤ kF) :
    2 * V / (2 * π) ^ 3 *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) kF)).toReal =
      V * kF ^ 3 / (3 * π ^ 2) := by
  sorry

/-- **BS-02.3 · Fermi wavevector from the density.** For `k_F ≥ 0` and `n ≥ 0`,
`n = k_F³/(3π²)` holds exactly when `k_F = (3π² n)^{1/3}`. -/
theorem density_eq_iff_fermiWavevector {n kF : ℝ} (hn : 0 ≤ n) (hkF : 0 ≤ kF) :
    n = kF ^ 3 / (3 * π ^ 2) ↔ kF = fermiWavevector n := by
  sorry

/-- **BS-02.4 · Fermi energy from the density.** With `k_F = (3π² n)^{1/3}`, the Fermi energy is
`ħ² k_F²/(2m) = (ħ²/(2m)) (3π² n)^{2/3}`. -/
theorem fermiEnergy_eq (m hbar : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    hbar ^ 2 * fermiWavevector n ^ 2 / (2 * m) =
      hbar ^ 2 / (2 * m) * (3 * π ^ 2 * n) ^ (2 / 3 : ℝ) := by
  sorry

/-- **BS-02.5 · Integrated density of states.** For `E ≥ 0` the number of one-electron states
(spin included) with energy at most `E` is `(V/(3π²)) (2mE/ħ²)^{3/2}`. -/
theorem stateCount_eq (V : ℝ) {m hbar E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hE : 0 ≤ E) :
    stateCount V m hbar E = V / (3 * π ^ 2) * (2 * m * E / hbar ^ 2) ^ (3 / 2 : ℝ) := by
  sorry

/-- **BS-02.6 · Density of states.** For `E > 0` the derivative in `E` of the state count is
`g(E) = V (2m/ħ²)^{3/2} √E/(2π²)`. -/
theorem hasDerivAt_stateCount (V : ℝ) {m hbar E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hE : 0 < E) :
    HasDerivAt (stateCount V m hbar) (densityOfStates V m hbar E) E := by
  sorry

/-- **BS-02.7 · The density of states integrates to the electron number.** With
`E_F = ħ² k_F²/(2m)`, `∫₀^{E_F} g(E) dE = V k_F³/(3π²) = N`. -/
theorem integral_densityOfStates_fermiEnergy (V : ℝ) {m hbar kF : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (hkF : 0 ≤ kF) :
    ∫ E in (0 : ℝ)..(hbar ^ 2 * kF ^ 2 / (2 * m)), densityOfStates V m hbar E =
      V * kF ^ 3 / (3 * π ^ 2) := by
  sorry

end Coelestis.SolidElectronic
