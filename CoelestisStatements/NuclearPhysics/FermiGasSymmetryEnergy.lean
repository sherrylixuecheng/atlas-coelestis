import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# NP-13 · Fermi-gas model of the nucleus: Fermi momentum and kinetic symmetry energy (statement)

**Theory.** In the Fermi-gas model the nucleons of one kind (neutrons, or protons) are free
spin-½ fermions of mass `m` in a volume `V`, filling all plane-wave states up to the Fermi
momentum `k_F` (wave number; momentum `ħk_F`). Counting states in the continuum (Thomas–Fermi)
approximation, a shell `[k, k + dk]` holds `2 · V · 4πk² dk/(2π)³ = (V/π²) k² dk` states (factor
2 for spin), so `N = (V/π²)∫₀^{k_F} k² dk = V k_F³/(3π²)` and `k_F = (3π² N/V)^{1/3}`. The kinetic
energy is `E = (V/π²)∫₀^{k_F} (ħ²k²/2m) k² dk = (3/5) N E_F` with `E_F = ħ²k_F²/(2m)`, i.e.
`E = (3/5)(ħ²/2m)(3π²)^{2/3} N^{5/3}/V^{2/3}`.

For a nucleus of `N` neutrons and `Z` protons, `A = N + Z`, in the volume `V = V₀ A` (constant
density), put `x = (N − Z)/A`. With `ε_F` the Fermi energy of symmetric matter (density `1/(2V₀)`
per species), the total kinetic energy is `E = (3/10) ε_F A [(1 + x)^{5/3} + (1 − x)^{5/3}]`, and
`(1 + x)^{5/3} + (1 − x)^{5/3} = 2 + (10/9) x² + R(x)` with `0 ≤ R(x) ≤ x⁴/10` for `|x| ≤ 1`. Hence
`E = (3/5) ε_F A + (ε_F/3)(N − Z)²/A + O((N − Z)⁴/A³)`, with explicit remainder between `0` and
`(3/100) ε_F (N − Z)⁴/A³`: the kinetic symmetry-energy coefficient is `b = ε_F/3` (the kinetic
part of the asymmetry term of the semi-empirical mass formula).

**Setting and assumptions.** Assumption-based model (catalogue id NP-13). The continuum counting
of states (the radial integrals above, with spin degeneracy 2 and the density `V/(2π)³` of plane
waves) is the model input, written into the definitions `fermiStateCount` and
`fermiKineticEnergy`; it is not derived from a box spectrum. Real numbers throughout; `V > 0`,
`N ≥ 0` (particle numbers are real, as in the model), and for the nucleus `V₀ > 0`, `N, Z ≥ 0`,
`A > 0`, mass `m > 0` for the bound (only its sign is used). Neutrons and protons have the same
mass `m` and share the volume `V₀ A`; they do not interact.

**Not covered here.** The counting of box or lattice states and its large-volume limit, finite
temperature, the potential-energy (interaction) part of the symmetry energy, the Coulomb energy, the
neutron–proton mass difference, surface and shell corrections, relativistic kinematics, and the
numerical values of `V₀ = 4πr₀³/3` and `ε_F`. `who`/`year` are not set: the result is textbook
material (Bohr–Mottelson, vol. I) with no single original paper checked.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/FermiGasSymmetryEnergy.lean` under the same names.
-/

namespace Coelestis.NuclearPhysics

open Real Filter Asymptotics

/-- Number of states of one spin-½ species with wave number `|k| ≤ k_F` in volume `V`, by
continuum counting: `(V/π²) ∫₀^{k_F} k² dk` (spin degeneracy 2 included; model input). The
physical count inside a sphere assumes `0 ≤ k_F`; for other real `k_F`, this is the oriented
interval integral. -/
noncomputable def fermiStateCount (V kF : ℝ) : ℝ := V / π ^ 2 * ∫ k in (0 : ℝ)..kF, k ^ 2

/-- Fermi energy `E_F = ħ² k_F² / (2m)`. -/
noncomputable def fermiEnergy (m ħ kF : ℝ) : ℝ := ħ ^ 2 * kF ^ 2 / (2 * m)

/-- Kinetic energy of the filled Fermi sphere, `(V/π²) ∫₀^{k_F} (ħ²k²/2m) k² dk`
(continuum counting, spin degeneracy 2; model input). The sphere interpretation assumes
`0 ≤ k_F`; the oriented interval integral is defined for every real `k_F`. -/
noncomputable def fermiKineticEnergy (m ħ V kF : ℝ) : ℝ :=
  V / π ^ 2 * ∫ k in (0 : ℝ)..kF, ħ ^ 2 * k ^ 2 / (2 * m) * k ^ 2

/-- Fermi wave number `k_F = (3π² N/V)^{1/3}` of `N` spin-½ fermions in volume `V`. -/
noncomputable def fermiMomentum (V N : ℝ) : ℝ := (3 * π ^ 2 * N / V) ^ (1 / 3 : ℝ)

/-- Ground-state kinetic energy of `N` free spin-½ fermions of mass `m` in volume `V`. -/
noncomputable def fermiGasEnergy (m ħ V N : ℝ) : ℝ := fermiKineticEnergy m ħ V (fermiMomentum V N)

/-- Kinetic energy of a Fermi-gas nucleus: `N` neutrons and `Z` protons, both of mass `m`, each
a separate Fermi gas in the common volume `V₀ (N + Z)` (constant density). -/
noncomputable def nucleusKineticEnergy (m ħ V₀ N Z : ℝ) : ℝ :=
  fermiGasEnergy m ħ (V₀ * (N + Z)) N + fermiGasEnergy m ħ (V₀ * (N + Z)) Z

/-- Fermi energy `ε_F = (ħ²/2m)(3π²/(2V₀))^{2/3}` of symmetric nuclear matter (density `1/(2V₀)`
per species, i.e. `N = Z = A/2` in volume `V₀ A`). -/
noncomputable def symmetricFermiEnergy (m ħ V₀ : ℝ) : ℝ := fermiEnergy m ħ (fermiMomentum (2 * V₀) 1)

/-- Remainder `R(x) = (1 + x)^{5/3} + (1 − x)^{5/3} − 2 − (10/9) x²`. -/
noncomputable def fiveThirdsRemainder (x : ℝ) : ℝ :=
  (1 + x) ^ (5 / 3 : ℝ) + (1 - x) ^ (5 / 3 : ℝ) - 2 - 10 / 9 * x ^ 2

/-- **State counting.** `N = V k_F³/(3π²)`. -/
theorem fermiStateCount_eq (V kF : ℝ) : fermiStateCount V kF = V * kF ^ 3 / (3 * π ^ 2) := by
  sorry

/-- **Fermi momentum.** For `V > 0`, `N ≥ 0`, a wave number `k_F ≥ 0` holds exactly `N` states iff
`k_F = (3π² N/V)^{1/3}`. -/
theorem fermiStateCount_eq_iff {V N kF : ℝ} (hV : 0 < V) (hN : 0 ≤ N) (hk : 0 ≤ kF) :
    fermiStateCount V kF = N ↔ kF = fermiMomentum V N := by
  sorry

/-- **Mean kinetic energy.** The filled Fermi sphere has kinetic energy `(3/5) N E_F`, where
`N` is its number of states. -/
theorem fermiKineticEnergy_eq (m ħ V kF : ℝ) :
    fermiKineticEnergy m ħ V kF = 3 / 5 * fermiStateCount V kF * fermiEnergy m ħ kF := by
  sorry

/-- `E = (3/5) N E_F` with `E_F = ħ² k_F²/(2m)` and `k_F = (3π² N/V)^{1/3}`. -/
theorem fermiGasEnergy_eq {V N : ℝ} (m ħ : ℝ) (hV : 0 < V) (hN : 0 ≤ N) :
    fermiGasEnergy m ħ V N = 3 / 5 * N * fermiEnergy m ħ (fermiMomentum V N) := by
  sorry

/-- `E = (3/5)(ħ²/2m)(3π²)^{2/3} N^{5/3} / V^{2/3}`. -/
theorem fermiGasEnergy_eq_rpow {V N : ℝ} (m ħ : ℝ) (hV : 0 < V) (hN : 0 ≤ N) :
    fermiGasEnergy m ħ V N =
      3 / 5 * (ħ ^ 2 / (2 * m)) * (3 * π ^ 2) ^ (2 / 3 : ℝ) * N ^ (5 / 3 : ℝ) / V ^ (2 / 3 : ℝ) := by
  sorry

/-- **Expansion with explicit remainder.** For `|x| ≤ 1`,
`(1 + x)^{5/3} + (1 − x)^{5/3} = 2 + (10/9) x² + R(x)` with `0 ≤ R(x) ≤ x⁴/10`. -/
theorem fiveThirdsRemainder_bounds {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ fiveThirdsRemainder x ∧ fiveThirdsRemainder x ≤ x ^ 4 / 10 := by
  sorry

/-- `R(x) = O(x⁴)` as `x → 0`. -/
theorem fiveThirdsRemainder_isBigO :
    fiveThirdsRemainder =O[nhds 0] fun x => x ^ 4 := by
  sorry

/-- **Nucleus in terms of the asymmetry.** With `A = N + Z > 0` and `x = (N − Z)/A`,
`E = (3/10) ε_F A [(1 + x)^{5/3} + (1 − x)^{5/3}]`. -/
theorem nucleusKineticEnergy_eq {V₀ N Z : ℝ} (m ħ : ℝ) (hV₀ : 0 < V₀) (hN : 0 ≤ N) (hZ : 0 ≤ Z)
    (hA : 0 < N + Z) :
    nucleusKineticEnergy m ħ V₀ N Z =
      3 / 10 * symmetricFermiEnergy m ħ V₀ * (N + Z) *
        ((1 + (N - Z) / (N + Z)) ^ (5 / 3 : ℝ) + (1 - (N - Z) / (N + Z)) ^ (5 / 3 : ℝ)) := by
  sorry

/-- **Kinetic symmetry energy.** For `m > 0`, `V₀ > 0`, `N, Z ≥ 0`, `A = N + Z > 0`,
`E(N, Z) = (3/5) ε_F A + (ε_F/3)(N − Z)²/A + r` with `0 ≤ r ≤ (3/100) ε_F (N − Z)⁴/A³`;
the symmetry-energy coefficient is `ε_F/3`. -/
theorem symmetryEnergy_bounds {m V₀ N Z : ℝ} (ħ : ℝ) (hm : 0 < m) (hV₀ : 0 < V₀) (hN : 0 ≤ N)
    (hZ : 0 ≤ Z) (hA : 0 < N + Z) :
    0 ≤ nucleusKineticEnergy m ħ V₀ N Z - 3 / 5 * symmetricFermiEnergy m ħ V₀ * (N + Z)
        - symmetricFermiEnergy m ħ V₀ / 3 * (N - Z) ^ 2 / (N + Z) ∧
    nucleusKineticEnergy m ħ V₀ N Z - 3 / 5 * symmetricFermiEnergy m ħ V₀ * (N + Z)
        - symmetricFermiEnergy m ħ V₀ / 3 * (N - Z) ^ 2 / (N + Z) ≤
      3 / 100 * symmetricFermiEnergy m ħ V₀ * (N - Z) ^ 4 / (N + Z) ^ 3 := by
  sorry

end Coelestis.NuclearPhysics

