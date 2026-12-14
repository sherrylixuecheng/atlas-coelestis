import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# NP-13 · Fermi-gas model of the nucleus: Fermi momentum and kinetic symmetry energy (proof)

Proofs of the statements in `CoelestisStatements/NuclearPhysics/FermiGasSymmetryEnergy.lean`,
under the same names. Catalogue id NP-13.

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

**Proof sketch.** `∫₀^{k_F} k² dk = k_F³/3` and `∫₀^{k_F} k⁴ dk = k_F⁵/5` (Mathlib `integral_pow`).
Inverting `V k³/(3π²) = N` uses `(k³)^{1/3} = k` for `k ≥ 0`. For the expansion, set
`a = y^{1/3}` (`y = 1 ± x ≥ 0`): `y^{5/3} = a⁵`, `y = a³`, and the remainder of `a⁵` after the
cubic Taylor polynomial of `y^{5/3}` at `y = 1` factors as `(a − 1)⁴ · p(a)/81`, while
`(a³ − 1)⁴/20` minus it is `(a − 1)⁴ · q(a)/1620`, with `p`, `q` polynomials with positive
coefficients. The odd Taylor terms cancel between `1 + x` and `1 − x`.

Only Mathlib is used.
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
  rw [fermiStateCount, integral_pow]; ring

private lemma rpow_third_cube {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
  rw [← rpow_natCast, ← rpow_mul hy]; norm_num

private lemma cube_rpow_third {k : ℝ} (hk : 0 ≤ k) : (k ^ 3) ^ (1 / 3 : ℝ) = k := by
  rw [← rpow_natCast, ← rpow_mul hk]; norm_num

/-- **Fermi momentum.** For `V > 0`, `N ≥ 0`, a wave number `k_F ≥ 0` holds exactly `N` states iff
`k_F = (3π² N/V)^{1/3}`. -/
theorem fermiStateCount_eq_iff {V N kF : ℝ} (hV : 0 < V) (hN : 0 ≤ N) (hk : 0 ≤ kF) :
    fermiStateCount V kF = N ↔ kF = fermiMomentum V N := by
  have hπ : 0 < π ^ 2 := by positivity
  rw [fermiStateCount_eq, fermiMomentum]
  constructor
  · intro h
    have : 3 * π ^ 2 * N / V = kF ^ 3 := by rw [← h]; field_simp
    rw [this, cube_rpow_third hk]
  · intro h
    rw [h, rpow_third_cube (by positivity)]
    field_simp

/-- **Mean kinetic energy.** The filled Fermi sphere has kinetic energy `(3/5) N E_F`, where
`N` is its number of states. -/
theorem fermiKineticEnergy_eq (m ħ V kF : ℝ) :
    fermiKineticEnergy m ħ V kF = 3 / 5 * fermiStateCount V kF * fermiEnergy m ħ kF := by
  have : (fun k : ℝ => ħ ^ 2 * k ^ 2 / (2 * m) * k ^ 2) = fun k => ħ ^ 2 / (2 * m) * k ^ 4 := by
    funext k; ring
  rw [fermiKineticEnergy, this, intervalIntegral.integral_const_mul, integral_pow,
    fermiStateCount_eq, fermiEnergy]
  ring

/-- `E = (3/5) N E_F` with `E_F = ħ² k_F²/(2m)` and `k_F = (3π² N/V)^{1/3}`. -/
theorem fermiGasEnergy_eq {V N : ℝ} (m ħ : ℝ) (hV : 0 < V) (hN : 0 ≤ N) :
    fermiGasEnergy m ħ V N = 3 / 5 * N * fermiEnergy m ħ (fermiMomentum V N) := by
  rw [fermiGasEnergy, fermiKineticEnergy_eq,
    (fermiStateCount_eq_iff hV hN (by unfold fermiMomentum; positivity)).2 rfl]

private lemma mul_rpow_two_thirds {y : ℝ} (hy : 0 ≤ y) : y * y ^ (2 / 3 : ℝ) = y ^ (5 / 3 : ℝ) := by
  rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, rpow_add' hy (by norm_num), rpow_one]

private lemma rpow_third_sq {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 2 = y ^ (2 / 3 : ℝ) := by
  rw [← rpow_natCast, ← rpow_mul hy]; norm_num

/-- `E = (3/5)(ħ²/2m)(3π²)^{2/3} N^{5/3} / V^{2/3}`. -/
theorem fermiGasEnergy_eq_rpow {V N : ℝ} (m ħ : ℝ) (hV : 0 < V) (hN : 0 ≤ N) :
    fermiGasEnergy m ħ V N =
      3 / 5 * (ħ ^ 2 / (2 * m)) * (3 * π ^ 2) ^ (2 / 3 : ℝ) * N ^ (5 / 3 : ℝ) / V ^ (2 / 3 : ℝ) := by
  rw [fermiGasEnergy_eq m ħ hV hN, fermiEnergy, fermiMomentum, rpow_third_sq (by positivity),
    div_rpow (by positivity) hV.le, mul_rpow (by positivity) hN, ← mul_rpow_two_thirds hN]
  have : 0 < V ^ (2 / 3 : ℝ) := by positivity
  field_simp

/-- One-variable polynomial identity behind the remainder bound. -/
private lemma poly_bounds {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a ^ 5 - (1 + 5 / 3 * (a ^ 3 - 1) + 5 / 9 * (a ^ 3 - 1) ^ 2 - 5 / 81 * (a ^ 3 - 1) ^ 3) ∧
    a ^ 5 - (1 + 5 / 3 * (a ^ 3 - 1) + 5 / 9 * (a ^ 3 - 1) ^ 2 - 5 / 81 * (a ^ 3 - 1) ^ 3) ≤
      (a ^ 3 - 1) ^ 4 / 20 := by
  constructor
  · have : a ^ 5 - (1 + 5 / 3 * (a ^ 3 - 1) + 5 / 9 * (a ^ 3 - 1) ^ 2 - 5 / 81 * (a ^ 3 - 1) ^ 3)
        = (a - 1) ^ 4 * (5 * a ^ 5 + 20 * a ^ 4 + 50 * a ^ 3 + 40 * a ^ 2 + 16 * a + 4) / 81 := by
      ring
    rw [this]; positivity
  · have : (a ^ 3 - 1) ^ 4 / 20 -
        (a ^ 5 - (1 + 5 / 3 * (a ^ 3 - 1) + 5 / 9 * (a ^ 3 - 1) ^ 2 - 5 / 81 * (a ^ 3 - 1) ^ 3))
        = (a - 1) ^ 4 * (81 * a ^ 8 + 324 * a ^ 7 + 810 * a ^ 6 + 1196 * a ^ 5 + 1139 * a ^ 4
          + 296 * a ^ 3 + 10 * a ^ 2 + 4 * a + 1) / 1620 := by
      ring
    have h : 0 ≤ (a - 1) ^ 4 * (81 * a ^ 8 + 324 * a ^ 7 + 810 * a ^ 6 + 1196 * a ^ 5 + 1139 * a ^ 4
          + 296 * a ^ 3 + 10 * a ^ 2 + 4 * a + 1) / 1620 := by positivity
    linarith

/-- For `y ≥ 0`, `y^{5/3}` lies above its cubic Taylor polynomial at `1` by at most `(y−1)⁴/20`. -/
private lemma rpow_five_thirds_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y ^ (5 / 3 : ℝ) - (1 + 5 / 3 * (y - 1) + 5 / 9 * (y - 1) ^ 2 - 5 / 81 * (y - 1) ^ 3) ∧
    y ^ (5 / 3 : ℝ) - (1 + 5 / 3 * (y - 1) + 5 / 9 * (y - 1) ^ 2 - 5 / 81 * (y - 1) ^ 3) ≤
      (y - 1) ^ 4 / 20 := by
  set a := y ^ (1 / 3 : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have h3 : a ^ 3 = y := rpow_third_cube hy
  have h5 : a ^ 5 = y ^ (5 / 3 : ℝ) := by
    rw [ha, ← rpow_natCast, ← rpow_mul hy]; norm_num
  rw [← h5, ← h3]
  exact poly_bounds ha0

/-- **Expansion with explicit remainder.** For `|x| ≤ 1`,
`(1 + x)^{5/3} + (1 − x)^{5/3} = 2 + (10/9) x² + R(x)` with `0 ≤ R(x) ≤ x⁴/10`. -/
theorem fiveThirdsRemainder_bounds {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ fiveThirdsRemainder x ∧ fiveThirdsRemainder x ≤ x ^ 4 / 10 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨p1, p2⟩ := rpow_five_thirds_bounds (y := 1 + x) (by linarith)
  obtain ⟨q1, q2⟩ := rpow_five_thirds_bounds (y := 1 - x) (by linarith)
  unfold fiveThirdsRemainder
  constructor
  · have hp : (1 + x - 1) ^ 4 = x ^ 4 := by ring
    linarith
  · have hp : (1 + x - 1) ^ 4 = x ^ 4 := by ring
    have hq : (1 - x - 1) ^ 4 = x ^ 4 := by ring
    linarith

/-- `R(x) = O(x⁴)` as `x → 0`. -/
theorem fiveThirdsRemainder_isBigO :
    fiveThirdsRemainder =O[nhds 0] fun x => x ^ 4 := by
  refine IsBigO.of_bound (1 / 10) ?_
  have : ∀ᶠ x : ℝ in nhds 0, |x| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
  filter_upwards [this] with x hx
  obtain ⟨h1, h2⟩ := fiveThirdsRemainder_bounds hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (by positivity)]
  linarith

/-- **Nucleus in terms of the asymmetry.** With `A = N + Z > 0` and `x = (N − Z)/A`,
`E = (3/10) ε_F A [(1 + x)^{5/3} + (1 − x)^{5/3}]`. -/
theorem nucleusKineticEnergy_eq {V₀ N Z : ℝ} (m ħ : ℝ) (hV₀ : 0 < V₀) (hN : 0 ≤ N) (hZ : 0 ≤ Z)
    (hA : 0 < N + Z) :
    nucleusKineticEnergy m ħ V₀ N Z =
      3 / 10 * symmetricFermiEnergy m ħ V₀ * (N + Z) *
        ((1 + (N - Z) / (N + Z)) ^ (5 / 3 : ℝ) + (1 - (N - Z) / (N + Z)) ^ (5 / 3 : ℝ)) := by
  have hV : 0 < V₀ * (N + Z) := mul_pos hV₀ hA
  have hp : 1 + (N - Z) / (N + Z) = 2 * N / (N + Z) := by field_simp; ring
  have hm : 1 - (N - Z) / (N + Z) = 2 * Z / (N + Z) := by field_simp; ring
  rw [hp, hm, nucleusKineticEnergy, fermiGasEnergy_eq m ħ hV hN, fermiGasEnergy_eq m ħ hV hZ,
    symmetricFermiEnergy, fermiEnergy, fermiEnergy, fermiEnergy, fermiMomentum, fermiMomentum,
    fermiMomentum, rpow_third_sq (by positivity), rpow_third_sq (by positivity),
    rpow_third_sq (by positivity)]
  have key : ∀ M : ℝ, 0 ≤ M → (3 * π ^ 2 * M / (V₀ * (N + Z))) ^ (2 / 3 : ℝ) =
      (3 * π ^ 2 * 1 / (2 * V₀)) ^ (2 / 3 : ℝ) * (2 * M / (N + Z)) ^ (2 / 3 : ℝ) := by
    intro M hM
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [key N hN, key Z hZ, ← mul_rpow_two_thirds (by positivity : 0 ≤ 2 * N / (N + Z)),
    ← mul_rpow_two_thirds (by positivity : 0 ≤ 2 * Z / (N + Z))]
  field_simp
  ring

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
  set x := (N - Z) / (N + Z) with hxdef
  have hx : |x| ≤ 1 := by
    rw [abs_le, hxdef, le_div_iff₀ hA, div_le_iff₀ hA]; constructor <;> linarith
  have hε : 0 ≤ symmetricFermiEnergy m ħ V₀ := by
    unfold symmetricFermiEnergy fermiEnergy; positivity
  obtain ⟨r1, r2⟩ := fiveThirdsRemainder_bounds hx
  have hE : nucleusKineticEnergy m ħ V₀ N Z - 3 / 5 * symmetricFermiEnergy m ħ V₀ * (N + Z)
        - symmetricFermiEnergy m ħ V₀ / 3 * (N - Z) ^ 2 / (N + Z) =
      3 / 10 * symmetricFermiEnergy m ħ V₀ * (N + Z) * fiveThirdsRemainder x := by
    rw [nucleusKineticEnergy_eq m ħ hV₀ hN hZ hA, fiveThirdsRemainder, hxdef]
    field_simp; ring
  have hB : 3 / 100 * symmetricFermiEnergy m ħ V₀ * (N - Z) ^ 4 / (N + Z) ^ 3 =
      3 / 10 * symmetricFermiEnergy m ħ V₀ * (N + Z) * (x ^ 4 / 10) := by
    rw [hxdef]; field_simp; ring
  rw [hE, hB]
  have hc : 0 ≤ 3 / 10 * symmetricFermiEnergy m ħ V₀ * (N + Z) := by positivity
  exact ⟨mul_nonneg hc r1, mul_le_mul_of_nonneg_left r2 hc⟩

end Coelestis.NuclearPhysics
