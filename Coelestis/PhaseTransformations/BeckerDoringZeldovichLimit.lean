import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Coelestis.PhaseTransformations.BeckerDoringSteadyFlux

/-!
# PT-06 · Becker–Döring nucleation rate with the Zeldovich factor as a large-barrier limit

**Theory.** For the Becker–Döring cluster chain, PT-17 (`BeckerDoringSteadyFlux`) gives the exact
steady flux `J = 1/∑_{n=1}^{M−1} 1/(β_n f_n)`. Becker, Döring and Zeldovich replace this sum by
a Gaussian (saddle-point) integral around the critical size `n*`, obtaining
`J ≈ Z β* N₁ exp(−ΔG*/kT)` with the Zeldovich factor `Z = √(|ΔG″(n*)|/(2πkT))`. This file
*derives* that approximation as a limit theorem: the ratio of the exact PT-17 flux to the
Zeldovich rate tends to `1`.

**Setting and model inputs (explicit hypotheses or parameters).**
* Classical cluster free energy `ΔG(n) = −nΔμ + σn^{2/3}` with `Δμ > 0`, `kT > 0`.
* Equilibrium densities `f_n = N₁ exp(−ΔG(n)/kT)`, `N₁ > 0`.
* Attachment coefficients `β_n = β* b(n/n*)` with `β* > 0` the attachment at the critical size
  (`b(1) = 1`), `b` continuous at `1`, and `b(s) ≥ m · min(s, 1)^p` for `s > 0` with `m > 0`,
  `p ≥ 0`. The constant case `b ≡ 1` and surface-limited attachment `b(s) = s^{2/3}`
  (`β_n ∝ n^{2/3}`) are explicit instances.
* Absorbing sink at `M ≥ c n*` for a fixed `c > 1` (eventually in the limit).
* In the flux theorem: any steady state of PT-17 (detailed balance, constant flux, `c₁ = f₁`,
  `c_M = 0`).
* Asymptotic parameter: the surface coefficient `σ → ∞` with `Δμ`, `kT`, `N₁`, `β*` fixed
  (equivalently `σ ↦ λσ`, `λ → ∞`). Then `n* = (2σ/(3Δμ))³ → ∞` and
  `ΔG*/kT = 4σ³/(27Δμ²kT) → ∞`: the large-barrier, large-critical-cluster regime.

**Version.** The *discrete* sum is treated exactly; no continuum replacement of the sum is
assumed. `n*`, `ΔG(n*)` and `ΔG″(n*)` in the Zeldovich rate are the actual critical point,
maximum and second derivative of `ΔG` (proved here), and `Z` is defined from `deriv (deriv ΔG)`.

**Proof sketch.** (1) Calculus: `n*` is the critical point and global maximum of `ΔG` on
`n ≥ 0`, `ΔG(n*) = 4σ³/(27Δμ²)`, `ΔG″(n*) = −Δμ/(3n*)`. (2) Exact reduction: for `x ≥ 0`,
`ΔG(x) = ΔG(n*) − (Δμn*/6) E(x/n*)` with `E(s) = 6s − 9s^{2/3} + 3 = (s−1)²R(s)`,
`R(s) = 3(2y+1)/(y²+y+1)²`, `y = s^{1/3}`, `R(1) = 1`, and the global bound
`E(s)(1 + |s−1|) ≥ (s−1)²/2`. (3) The lattice sum `∑_{n∈[1,M)} φ(n)` equals the integral of the
step function `φ(⌊x⌋₊)` (with the weight `1/b(n/n*)` included in `φ`); rescaling `x = n* + √(n*/κ) v`, `κ = Δμ/(6kT)`, turns
`√(κ/(πn*)) ∑ exp(−κn* E(n/n*))` into `π^{-1/2} ∫ F(v) dv`. (4) Dominated convergence: the
integrand tends pointwise to `exp(−v²)` (since `κn* E(⌊x⌋₊/n*) = w² R(⌊x⌋₊/n*)` with `w → v`),
and is bounded by a multiple of `1/(1+v²)` by step (2) (for the weight: on `n/n* ≥ 1/2` the
lower bound of `b` is a constant; on `n/n* < 1/2`, `E ≥ 3/25` and `1/b ≤ n*^p/m` is beaten by
`exp(−3κn*/50)`); Mathlib's Gaussian integral gives `√π`. This is the
Laplace (saddle-point) method, proved here rather than assumed. (5) Combine with PT-17.

**Not covered.** Attachment laws not of the scaled form `β* b(n/n*)` or violating the
polynomial lower bound (e.g. `b` vanishing faster than any power at `0`), other free-energy
models, the other large-barrier limits (e.g. `kT → 0` with fixed `n*`, where the sum is *not*
Gaussian), rates of convergence or correction terms, the time-dependent Becker–Döring equations,
transient nucleation and monomer depletion.

Catalogue id: PT-06 (built on PT-17). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real MeasureTheory Filter Topology Finset

/-- Free energy of formation of a cluster of `n` molecules, with chemical-potential gain `Δμ`
per molecule and surface coefficient `σ` (surface term `σ n^{2/3}`): `ΔG(n) = −nΔμ + σn^{2/3}`. -/
noncomputable def clusterFreeEnergy (σ Δμ n : ℝ) : ℝ :=
  -(n * Δμ) + σ * n ^ ((2 : ℝ) / 3)

/-- The critical cluster size `n* = (2σ/(3Δμ))³` (proved below to be the critical point and the
global maximum of `ΔG` on `n ≥ 0`). -/
noncomputable def clusterCriticalSize (σ Δμ : ℝ) : ℝ := (2 * σ / (3 * Δμ)) ^ 3

/-- Equilibrium (constrained) cluster densities `f_n = N₁ exp(−ΔG(n)/kT)`. -/
noncomputable def clusterEquilibrium (N₁ kT σ Δμ : ℝ) (n : ℕ) : ℝ :=
  N₁ * exp (-clusterFreeEnergy σ Δμ n / kT)

/-- Zeldovich factor `Z = √(|ΔG″(n*)|/(2πkT))`, with `ΔG″` the actual second derivative. -/
noncomputable def zeldovichFactor (kT σ Δμ : ℝ) : ℝ :=
  √(|deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)| / (2 * π * kT))

/-- The Zeldovich–Becker–Döring rate `Z β* N₁ exp(−ΔG(n*)/kT)`; compared with, not assumed to be,
the flux below. -/
noncomputable def zeldovichRate (β N₁ kT σ Δμ : ℝ) : ℝ :=
  zeldovichFactor kT σ Δμ * β * N₁ * exp (-clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) / kT)

/-- Reduced barrier profile `E(s) = 6s − 9s^{2/3} + 3`; for `x ≥ 0`,
`ΔG(x) = ΔG(n*) − (Δμ n*/6) E(x/n*)`. -/
noncomputable def nucleationShape (s : ℝ) : ℝ := 6 * s - 9 * s ^ ((2 : ℝ) / 3) + 3

/-- `E(s) = (s − 1)² · R(s)` with `R(s) = 3(2y + 1)/(y² + y + 1)²`, `y = s^{1/3}`. -/
private noncomputable def nucleationShapeRatio (s : ℝ) : ℝ :=
  3 * (2 * s ^ ((1 : ℝ) / 3) + 1) / ((s ^ ((1 : ℝ) / 3)) ^ 2 + s ^ ((1 : ℝ) / 3) + 1) ^ 2

private theorem rpow_one_third_cube {n : ℝ} (hn : 0 ≤ n) : (n ^ ((1 : ℝ) / 3)) ^ 3 = n := by
  rw [← Real.rpow_mul_natCast hn]
  norm_num

private theorem rpow_two_thirds_eq_sq {n : ℝ} (hn : 0 ≤ n) :
    n ^ ((2 : ℝ) / 3) = (n ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_mul_natCast hn]
  norm_num

private theorem nucleationShape_eq_mul {s : ℝ} (hs : 0 ≤ s) : nucleationShape s = (s - 1) ^ 2 * nucleationShapeRatio s := by
  have hy : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs _
  set y := s ^ ((1 : ℝ) / 3) with hy_def
  have h3 : s = y ^ 3 := (rpow_one_third_cube hs).symm
  have h2 : s ^ ((2 : ℝ) / 3) = y ^ 2 := rpow_two_thirds_eq_sq hs
  have hden : 0 < y ^ 2 + y + 1 := by positivity
  rw [nucleationShape, nucleationShapeRatio, h2, ← hy_def]
  rw [h3]
  field_simp
  ring

private theorem nucleationShapeRatio_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nucleationShapeRatio s := by
  have hy : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs _
  unfold nucleationShapeRatio
  positivity

private theorem nucleationShape_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nucleationShape s := by
  rw [nucleationShape_eq_mul hs]
  exact mul_nonneg (sq_nonneg _) (nucleationShapeRatio_nonneg hs)

private theorem nucleationShape_lower {s : ℝ} (hs : 0 ≤ s) : (s - 1) ^ 2 / 2 ≤ nucleationShape s * (1 + |s - 1|) := by
  have hy : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs _
  set y := s ^ ((1 : ℝ) / 3) with hy_def
  have h3 : s = y ^ 3 := (rpow_one_third_cube hs).symm
  have h2 : s ^ ((2 : ℝ) / 3) = y ^ 2 := rpow_two_thirds_eq_sq hs
  have hE : nucleationShape s = 3 * (y - 1) ^ 2 * (2 * y + 1) := by
    rw [nucleationShape, h2, h3]; ring
  rw [hE, h3]
  have hfac : (y ^ 3 - 1) ^ 2 = (y - 1) ^ 2 * (y ^ 2 + y + 1) ^ 2 := by ring
  rw [hfac]
  have hsq : 0 ≤ (y - 1) ^ 2 := sq_nonneg _
  rcases le_total 1 y with hy1 | hy1
  · have habs : |y ^ 3 - 1| = y ^ 3 - 1 := by
      rw [abs_of_nonneg]; nlinarith [pow_le_pow_left₀ (zero_le_one) hy1 3]
    rw [habs]
    have key : (y ^ 2 + y + 1) ^ 2 ≤ 6 * (2 * y + 1) * y ^ 3 := by
      nlinarith [mul_le_mul hy1 hy1 zero_le_one hy, pow_le_pow_left₀ zero_le_one hy1 3,
        pow_le_pow_left₀ zero_le_one hy1 4]
    have : (y - 1) ^ 2 * (y ^ 2 + y + 1) ^ 2 ≤ (y - 1) ^ 2 * (6 * (2 * y + 1) * y ^ 3) :=
      mul_le_mul_of_nonneg_left key hsq
    nlinarith
  · have hy3 : y ^ 3 ≤ 1 := pow_le_one₀ hy hy1
    have habs : |y ^ 3 - 1| = 1 - y ^ 3 := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have key : (y ^ 2 + y + 1) ^ 2 ≤ 6 * (2 * y + 1) * (2 - y ^ 3) := by
      have hA : y ^ 2 + y + 1 ≤ 2 * y + 1 := by nlinarith
      have hA0 : 0 ≤ y ^ 2 + y + 1 := by positivity
      have hB : (y ^ 2 + y + 1) ^ 2 ≤ (2 * y + 1) * 3 := by nlinarith
      nlinarith
    have : (y - 1) ^ 2 * (y ^ 2 + y + 1) ^ 2 ≤ (y - 1) ^ 2 * (6 * (2 * y + 1) * (2 - y ^ 3)) :=
      mul_le_mul_of_nonneg_left key hsq
    nlinarith

private theorem nucleationShapeRatio_one : nucleationShapeRatio 1 = 1 := by
  simp [nucleationShapeRatio]; norm_num

private theorem continuousAt_nucleationShapeRatio : ContinuousAt nucleationShapeRatio 1 := by
  have hc : Continuous fun s : ℝ => s ^ ((1 : ℝ) / 3) := Real.continuous_rpow_const (by norm_num)
  have hnum : Continuous (fun s : ℝ => 3 * (2 * s ^ ((1 : ℝ) / 3) + 1)) :=
    continuous_const.mul ((continuous_const.mul hc).add continuous_const)
  have hden : Continuous
      (fun s : ℝ => ((s ^ ((1 : ℝ) / 3)) ^ 2 + s ^ ((1 : ℝ) / 3) + 1) ^ 2) :=
    (((hc.pow 2).add hc).add continuous_const).pow 2
  exact hnum.continuousAt.div hden.continuousAt (by norm_num)

/-- A finite sum over `n ∈ [a, b)` as the integral of the step function `x ↦ φ ⌊x⌋₊`. -/
private theorem sum_eq_integral_floor (φ : ℕ → ℝ) (a b : ℕ) :
    ∑ n ∈ Ico a b, φ n = ∫ x : ℝ, (Set.Ico (a : ℝ) b).indicator (fun x => φ ⌊x⌋₊) x := by
  have hpt : ∀ x : ℝ, (Set.Ico (a : ℝ) b).indicator (fun x => φ ⌊x⌋₊) x =
      ∑ n ∈ Ico a b, (Set.Ico (n : ℝ) (n + 1)).indicator (fun _ => φ n) x := by
    intro x
    by_cases hx : x ∈ Set.Ico (a : ℝ) b
    · rw [Set.indicator_of_mem hx]
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hx.1
      have hk : ⌊x⌋₊ ∈ Ico a b := by
        rw [Finset.mem_Ico]
        exact ⟨Nat.le_floor hx.1, (Nat.floor_lt hx0).mpr hx.2⟩
      rw [Finset.sum_eq_single ⌊x⌋₊]
      · rw [Set.indicator_of_mem]
        exact ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
      · intro n _ hne
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hne ((Nat.floor_eq_iff hx0).mpr hmem).symm
      · intro hnot; exact absurd hk hnot
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro n hn
      rw [Set.indicator_of_notMem]
      intro hmem
      apply hx
      rw [Finset.mem_Ico] at hn
      refine ⟨le_trans (by exact_mod_cast hn.1) hmem.1, lt_of_lt_of_le hmem.2 ?_⟩
      exact_mod_cast hn.2
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun n _ =>
    (integrableOn_const (C := φ n) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_indicator_const _ measurableSet_Ico, volume_real_Ico_of_le (by linarith)]
  simp


private theorem exp_one_sub_half_abs_le (v : ℝ) :
    exp (1 - |v| / 2) ≤ 8 * exp 1 * (1 + v ^ 2)⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := |v| / 2) (by positivity)
  have hsq : (|v| / 2) ^ 2 = v ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
  have h8 : 1 + v ^ 2 ≤ 8 * exp (|v| / 2) := by
    rw [hsq] at hq; nlinarith [abs_nonneg v]
  have hpos : 0 < 1 + v ^ 2 := by positivity
  rw [Real.exp_sub, div_le_iff₀ (exp_pos _)]
  have he : 0 < exp 1 := exp_pos 1
  rw [show 8 * exp 1 * (1 + v ^ 2)⁻¹ * exp (|v| / 2) =
    exp 1 * ((8 * exp (|v| / 2)) / (1 + v ^ 2)) by field_simp]
  have : 1 ≤ 8 * exp (|v| / 2) / (1 + v ^ 2) := by rw [le_div_iff₀ hpos]; linarith
  nlinarith

/-- Lower bound on the scaled exponent at a lattice point `⌊x⌋₊`, `x = ν + s v`. -/
private theorem floor_exponent_lower {κ ν s x v : ℝ} (hκ : 0 < κ) (hν : 0 < ν) (hs2 : s ^ 2 = ν / κ)
    (hs1 : 1 ≤ s) (hκs : 1 ≤ κ * s) (hx : x = ν + s * v) (hx0 : 0 ≤ x) :
    (|v| - 2) / 2 ≤ κ * ν * nucleationShape ((⌊x⌋₊ : ℝ) / ν) := by
  set k : ℝ := (⌊x⌋₊ : ℝ) with hk_def
  have hk1 : k ≤ x := Nat.floor_le hx0
  have hk2 : x < k + 1 := Nat.lt_floor_add_one x
  have hs : 0 < s := by linarith
  set w := (k - ν) / s with hw_def
  have hwv : |w - v| ≤ 1 := by
    have : w - v = (k - x) / s := by rw [hw_def, hx]; field_simp; ring
    rw [this, abs_div, abs_of_pos hs, div_le_one hs]
    rw [abs_le]; constructor <;> linarith
  have ht0 : 0 ≤ k / ν := div_nonneg (Nat.cast_nonneg _) hν.le
  have hνeq : ν = κ * s ^ 2 := by rw [hs2]; field_simp
  have hsq : κ * ν * (k / ν - 1) ^ 2 = w ^ 2 := by
    rw [hw_def, div_pow, hs2]; field_simp
  have htw : k / ν - 1 = w * (s / ν) := by rw [hw_def]; field_simp
  have hsν : s / ν ≤ 1 := by
    rw [div_le_one hν, hνeq]; nlinarith
  have habs : |k / ν - 1| ≤ |w| := by
    rw [htw, abs_mul, abs_of_nonneg (div_nonneg hs.le hν.le)]
    exact mul_le_of_le_one_right (abs_nonneg w) hsν
  have hE := nucleationShape_lower ht0
  have hE0 := nucleationShape_nonneg ht0
  set A := κ * ν * nucleationShape (k / ν) with hA_def
  have hA0 : 0 ≤ A := by positivity
  have hAw : w ^ 2 / 2 ≤ A * (1 + |w|) := by
    have h1 : κ * ν * ((k / ν - 1) ^ 2 / 2) ≤ κ * ν * (nucleationShape (k / ν) * (1 + |k / ν - 1|)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h2 : A * (1 + |k / ν - 1|) ≤ A * (1 + |w|) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have h3 : κ * ν * ((k / ν - 1) ^ 2 / 2) = w ^ 2 / 2 := by rw [← hsq]; ring
    have h4 : κ * ν * (nucleationShape (k / ν) * (1 + |k / ν - 1|)) = A * (1 + |k / ν - 1|) := by
      rw [hA_def]; ring
    linarith
  have hAw' : (|w| - 1) / 2 ≤ A := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    have hp : 0 < 1 + |w| := by positivity
    have := mul_lt_mul_of_pos_right hlt hp
    nlinarith [sq_abs w]
  have hvw : |v| - 1 ≤ |w| := by
    have := abs_sub_abs_le_abs_sub v w
    rw [abs_sub_comm] at this
    linarith
  linarith


private theorem nucleationShape_ge_of_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    3 / 25 ≤ nucleationShape t := by
  have hy : 0 ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht0 _
  set y := t ^ ((1 : ℝ) / 3) with hy_def
  have h3 : t = y ^ 3 := by
    rw [hy_def, ← Real.rpow_mul_natCast ht0]; norm_num
  have h2 : t ^ ((2 : ℝ) / 3) = y ^ 2 := by
    rw [hy_def, ← Real.rpow_mul_natCast ht0]; norm_num
  have hE : nucleationShape t = 3 * (y - 1) ^ 2 * (2 * y + 1) := by
    rw [nucleationShape, h2, h3]; ring
  have hy45 : y ≤ 4 / 5 := by
    by_contra hcon
    have hlt : (4 / 5 : ℝ) < y := lt_of_not_ge hcon
    have : (4 / 5 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    rw [← h3] at this; norm_num at this; linarith
  rw [hE]; nlinarith

private theorem exp_half_sub_quarter_abs_le (v : ℝ) :
    exp (1 / 2 - |v| / 4) ≤ 32 * exp (1 / 2) * (1 + v ^ 2)⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := |v| / 4) (by positivity)
  have hsq : (|v| / 4) ^ 2 = v ^ 2 / 16 := by rw [div_pow, sq_abs]; norm_num
  have h32 : 1 + v ^ 2 ≤ 32 * exp (|v| / 4) := by
    rw [hsq] at hq; nlinarith [abs_nonneg v]
  have hpos : 0 < 1 + v ^ 2 := by positivity
  rw [Real.exp_sub, div_le_iff₀ (exp_pos _)]
  have he : 0 < exp (1 / 2 : ℝ) := exp_pos _
  rw [show 32 * exp (1 / 2) * (1 + v ^ 2)⁻¹ * exp (|v| / 4) =
    exp (1 / 2) * ((32 * exp (|v| / 4)) / (1 + v ^ 2)) by field_simp]
  have : 1 ≤ 32 * exp (|v| / 4) / (1 + v ^ 2) := by rw [le_div_iff₀ hpos]; linarith
  nlinarith

private theorem weighted_term_bound {A t ν κ m p bt v : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
    (hA0 : 0 ≤ A) (hAv : (|v| - 2) / 2 ≤ A) (hν : 0 < ν) (ht1 : ν⁻¹ ≤ t)
    (hb : m * (min t 1) ^ p ≤ bt) (hAsmall : t < 1 / 2 → 3 * κ * ν / 25 ≤ A)
    (hdecay : ν ^ p * exp (-(3 * κ / 50) * ν) ≤ 1) :
    exp (-A) / bt ≤ (m * (1 / 2 : ℝ) ^ p)⁻¹ * exp (1 / 2 - |v| / 4) := by
  have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.mpr hν) ht1
  have hhalf : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hhalf1 : (1 / 2 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hp
  have hmin : 0 < min t 1 := lt_min ht0 one_pos
  have hbt : 0 < bt := lt_of_lt_of_le (mul_pos hm (Real.rpow_pos_of_pos hmin p)) hb
  have hK : 0 < m * (1 / 2 : ℝ) ^ p := mul_pos hm hhalf
  have hexpA : exp (-A) ≤ exp (-(A / 2)) * exp (-(A / 2)) := by
    rw [← Real.exp_add]; apply le_of_eq; congr 1; ring
  have hhalfv : exp (-(A / 2)) ≤ exp (1 / 2 - |v| / 4) := Real.exp_le_exp.mpr (by linarith)
  have hev : 0 < exp (1 / 2 - |v| / 4) := exp_pos _
  rw [div_le_iff₀ hbt]
  rcases le_or_gt (1 / 2) t with hth | hth
  · have hmt : 1 / 2 ≤ min t 1 := le_min hth (by norm_num)
    have : (1 / 2 : ℝ) ^ p ≤ (min t 1) ^ p := Real.rpow_le_rpow (by norm_num) hmt hp
    have hbK : m * (1 / 2 : ℝ) ^ p ≤ bt := le_trans (mul_le_mul_of_nonneg_left this hm.le) hb
    have h1 : exp (-A) ≤ exp (1 / 2 - |v| / 4) :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hhalfv
    calc exp (-A) ≤ exp (1 / 2 - |v| / 4) := h1
      _ = (m * (1 / 2 : ℝ) ^ p)⁻¹ * exp (1 / 2 - |v| / 4) * (m * (1 / 2 : ℝ) ^ p) := by
          field_simp
      _ ≤ (m * (1 / 2 : ℝ) ^ p)⁻¹ * exp (1 / 2 - |v| / 4) * bt := by
          apply mul_le_mul_of_nonneg_left hbK; positivity
  · have hA := hAsmall hth
    have hmt : min t 1 = t := min_eq_left (by linarith)
    rw [hmt] at hb
    have htp : (ν⁻¹) ^ p ≤ t ^ p := Real.rpow_le_rpow (inv_pos.mpr hν).le ht1 hp
    rw [Real.inv_rpow hν.le] at htp
    have hνp : 0 < ν ^ p := Real.rpow_pos_of_pos hν p
    have hb2 : m * (ν ^ p)⁻¹ ≤ bt := le_trans (mul_le_mul_of_nonneg_left htp hm.le) hb
    have hsmallexp : exp (-(A / 2)) ≤ exp (-(3 * κ / 50) * ν) :=
      Real.exp_le_exp.mpr (by linarith)
    have hd : exp (-(A / 2)) * ν ^ p ≤ 1 := by
      calc exp (-(A / 2)) * ν ^ p ≤ exp (-(3 * κ / 50) * ν) * ν ^ p :=
            mul_le_mul_of_nonneg_right hsmallexp hνp.le
        _ ≤ 1 := by linarith [mul_comm (ν ^ p) (exp (-(3 * κ / 50) * ν))]
    have hstep : exp (-(A / 2)) ≤ 1 / ν ^ p := (le_div_iff₀ hνp).mpr hd
    have hstep2 : 1 / ν ^ p ≤ bt / m := by
      rw [one_div, le_div_iff₀ hm]; linarith [mul_comm m (ν ^ p)⁻¹]
    have hKm : m⁻¹ ≤ (m * (1 / 2 : ℝ) ^ p)⁻¹ := by
      apply inv_anti₀ hK
      calc m * (1 / 2 : ℝ) ^ p ≤ m * 1 := mul_le_mul_of_nonneg_left hhalf1 hm.le
        _ = m := mul_one m
    calc exp (-A) ≤ exp (-(A / 2)) * exp (-(A / 2)) := hexpA
      _ ≤ exp (1 / 2 - |v| / 4) * (bt / m) :=
          mul_le_mul hhalfv (le_trans hstep hstep2) (exp_pos _).le hev.le
      _ = m⁻¹ * exp (1 / 2 - |v| / 4) * bt := by field_simp
      _ ≤ (m * (1 / 2 : ℝ) ^ p)⁻¹ * exp (1 / 2 - |v| / 4) * bt := by
          apply mul_le_mul_of_nonneg_right _ hbt.le
          exact mul_le_mul_of_nonneg_right hKm hev.le

/-- **Discrete Laplace method with a size-dependent weight.** If `ν → ∞` along a countably
generated filter, the sink satisfies `M ≥ c ν` with `c > 1`, and the weight `b` is continuous at
`1` with `b(1) = 1` and bounded below by `m · min(s, 1)^p` (`m > 0`, `p ≥ 0`) for `s > 0`, then
for every `κ > 0`, `√(κ/(πν)) ∑_{n=1}^{M−1} exp(−κν E(n/ν)) / b(n/ν) → 1`. -/
theorem tendsto_nucleationShape_lattice_sum_weighted {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {κ c m p : ℝ} (hκ : 0 < κ) (hc : 1 < c) (hm : 0 < m) (hp : 0 ≤ p)
    {b : ℝ → ℝ} (hb1 : b 1 = 1) (hbc : ContinuousAt b 1)
    (hbLow : ∀ s, 0 < s → m * (min s 1) ^ p ≤ b s) {ν : ι → ℝ} (hν : Tendsto ν l atTop)
    {M : ι → ℕ} (hM : ∀ᶠ i in l, c * ν i ≤ M i) :
    Tendsto (fun i => √(κ / (π * ν i)) *
      ∑ n ∈ Ico 1 (M i), exp (-(κ * ν i * nucleationShape ((n : ℝ) / ν i))) / b ((n : ℝ) / ν i))
      l (𝓝 1) := by
  set s : ι → ℝ := fun i => √(ν i / κ) with hs_def
  have hs : Tendsto s l atTop := tendsto_sqrt_atTop.comp (hν.atTop_div_const hκ)
  set φ : ι → ℕ → ℝ := fun i n =>
    exp (-(κ * ν i * nucleationShape ((n : ℝ) / ν i))) / b ((n : ℝ) / ν i) with hφ_def
  set G : ι → ℝ → ℝ := fun i =>
    (Set.Ico (1 : ℝ) (M i)).indicator (fun x => φ i ⌊x⌋₊) with hG_def
  set F : ι → ℝ → ℝ := fun i v => G i (ν i + s i * v) with hF_def
  have hνpos : ∀ᶠ i in l, 0 < ν i := hν.eventually_gt_atTop 0
  have hs2 : ∀ᶠ i in l, s i ^ 2 = ν i / κ := by
    filter_upwards [hνpos] with i hi
    exact Real.sq_sqrt (div_nonneg hi.le hκ.le)
  -- Step 1: the sum is a rescaled integral.
  have hstep1 : ∀ᶠ i in l, √(κ / (π * ν i)) * ∑ n ∈ Ico 1 (M i), φ i n =
      (√π)⁻¹ * ∫ v, F i v := by
    filter_upwards [hνpos] with i hi
    have hsi : 0 < s i := Real.sqrt_pos.mpr (div_pos hi hκ)
    have hsum : ∑ n ∈ Ico 1 (M i), φ i n = ∫ x, G i x := by
      rw [sum_eq_integral_floor]; simp [hG_def]
    have hsub : ∫ v, F i v = (s i)⁻¹ * ∫ x, G i x := by
      have h1 : ∫ v, F i v = ∫ v, G i (s i * v + ν i) := by
        congr 1; funext v; simp only [hF_def]; rw [add_comm]
      have h2 := Measure.integral_comp_mul_left (fun y => G i (y + ν i)) (s i)
      rw [h1, h2, integral_add_right_eq_self (fun y => G i y) (ν i),
        abs_of_pos (inv_pos.mpr hsi), smul_eq_mul]
    rw [hsum]
    have hG : ∫ x, G i x = s i * ∫ v, F i v := by
      rw [hsub]; field_simp
    rw [hG, ← mul_assoc]
    congr 1
    rw [hs_def]
    simp only
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp
  -- Step 2: dominated convergence.
  have hstep2 : Tendsto (fun i => ∫ v, F i v) l (𝓝 (∫ v : ℝ, exp (-1 * v ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => (m * (1 / 2 : ℝ) ^ p)⁻¹ * (32 * exp (1 / 2) * (1 + v ^ 2)⁻¹)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun i => ?_)
      have hφm : Measurable (fun x : ℝ => φ i ⌊x⌋₊) :=
        (measurable_from_nat (f := φ i)).comp (Nat.measurable_floor (R := ℝ))
      have hGm : Measurable (G i) := hφm.indicator measurableSet_Ico
      exact (hGm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
    · have hdec := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (3 * κ / 50)
        (by positivity)).comp hν).eventually (Iic_mem_nhds one_pos)
      filter_upwards [hνpos, hs2, hs.eventually_ge_atTop 1, hs.eventually_ge_atTop κ⁻¹, hdec]
        with i hi hsi2 hsi1 hsiκ hdeci
      refine ae_of_all _ (fun v => ?_)
      have hκs : 1 ≤ κ * s i := by
        rw [inv_le_iff_one_le_mul₀ hκ] at hsiκ; linarith
      simp only [hF_def, hG_def]
      by_cases hx : ν i + s i * v ∈ Set.Ico (1 : ℝ) (M i)
      · rw [Set.indicator_of_mem hx]
        have hx0 : 0 ≤ ν i + s i * v := by linarith [hx.1]
        have hk1 : (1 : ℝ) ≤ (⌊ν i + s i * v⌋₊ : ℝ) := by
          exact_mod_cast Nat.le_floor (by exact_mod_cast hx.1)
        have ht1 : (ν i)⁻¹ ≤ (⌊ν i + s i * v⌋₊ : ℝ) / ν i := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hk1 hi.le
        have htpos : 0 < (⌊ν i + s i * v⌋₊ : ℝ) / ν i := lt_of_lt_of_le (inv_pos.mpr hi) ht1
        have hbpos : 0 < b ((⌊ν i + s i * v⌋₊ : ℝ) / ν i) :=
          lt_of_lt_of_le (mul_pos hm (Real.rpow_pos_of_pos (lt_min htpos one_pos) p))
            (hbLow _ htpos)
        simp only [hφ_def]
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) hbpos)]
        have hlow := floor_exponent_lower (x := ν i + s i * v) (v := v) hκ hi hsi2 hsi1 hκs rfl hx0
        have hA0 : 0 ≤ κ * ν i * nucleationShape ((⌊ν i + s i * v⌋₊ : ℝ) / ν i) :=
          mul_nonneg (by positivity) (nucleationShape_nonneg htpos.le)
        have hsmall : (⌊ν i + s i * v⌋₊ : ℝ) / ν i < 1 / 2 →
            3 * κ * ν i / 25 ≤ κ * ν i * nucleationShape ((⌊ν i + s i * v⌋₊ : ℝ) / ν i) := by
          intro hlt
          have := nucleationShape_ge_of_le_half htpos.le hlt.le
          have hκν : 0 < κ * ν i := by positivity
          nlinarith
        have hmain := weighted_term_bound (κ := κ) hm hp hA0 hlow hi ht1 (hbLow _ htpos) hsmall
          hdeci
        refine le_trans hmain ?_
        apply mul_le_mul_of_nonneg_left (exp_half_sub_quarter_abs_le v)
        exact (inv_pos.mpr (mul_pos hm (Real.rpow_pos_of_pos (by norm_num) p))).le
      · rw [Set.indicator_of_notMem hx, norm_zero]
        have : 0 < m * (1 / 2 : ℝ) ^ p := mul_pos hm (Real.rpow_pos_of_pos (by norm_num) p)
        positivity
    · exact ((integrable_inv_one_add_sq.const_mul (32 * exp (1 / 2))).const_mul _)
    · refine ae_of_all _ (fun v => ?_)
      set w : ι → ℝ := fun i => ((⌊ν i + s i * v⌋₊ : ℝ) - ν i) / s i with hw_def
      set t : ι → ℝ := fun i => (⌊ν i + s i * v⌋₊ : ℝ) / ν i with ht_def
      have hsv : ∀ᶠ i in l, (1 : ℝ) ≤ s i ∧ (|v| + 1) / κ ≤ s i ∧
          |v| / ((c - 1) * κ) + 1 ≤ s i :=
        (hs.eventually_ge_atTop 1).and ((hs.eventually_ge_atTop _).and
          (hs.eventually_ge_atTop _))
      have hmem : ∀ᶠ i in l, ν i + s i * v ∈ Set.Ico (1 : ℝ) (M i) := by
        filter_upwards [hνpos, hs2, hsv, hM] with i hi hsi2 ⟨hs1, hs2', hs3⟩ hMi
        have hνeq : ν i = κ * s i ^ 2 := by rw [hsi2]; field_simp
        have hκ1 : |v| + 1 ≤ κ * s i := by rwa [div_le_iff₀ hκ, mul_comm] at hs2'
        have hc1 : 0 < (c - 1) * κ := by nlinarith
        have hκ2 : |v| < (c - 1) * κ * s i := by
          have := (div_lt_iff₀ hc1).mp (by linarith : |v| / ((c - 1) * κ) < s i)
          linarith [mul_comm (s i) ((c - 1) * κ)]
        have hv1 := neg_abs_le v
        have hv2 := le_abs_self v
        constructor
        · rw [hνeq]; nlinarith
        · rw [hνeq] at hMi ⊢; nlinarith
      have hwv : ∀ᶠ i in l, |w i - v| ≤ (s i)⁻¹ := by
        filter_upwards [hνpos, hsv, hmem] with i hi ⟨hs1, _, _⟩ hx
        have hx0 : 0 ≤ ν i + s i * v := by linarith [hx.1]
        have hk1 := Nat.floor_le hx0
        have hk2 := Nat.lt_floor_add_one (ν i + s i * v)
        have hsi : 0 < s i := by linarith
        have : w i - v = ((⌊ν i + s i * v⌋₊ : ℝ) - (ν i + s i * v)) / s i := by
          simp only [hw_def]; field_simp; ring
        rw [this, abs_div, abs_of_pos hsi, div_eq_mul_inv]
        apply mul_le_of_le_one_left (inv_nonneg.mpr hsi.le)
        rw [abs_le]; constructor <;> linarith
      have hw : Tendsto w l (𝓝 v) := by
        have h0 : Tendsto (fun i => w i - v) l (𝓝 0) :=
          squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hwv)
            (tendsto_inv_atTop_zero.comp hs)
        simpa using h0.add_const v
      have ht : Tendsto t l (𝓝 1) := by
        have hlim : Tendsto (fun i => 1 + w i * (κ * s i)⁻¹) l (𝓝 (1 + v * 0)) :=
          (hw.mul (tendsto_inv_atTop_zero.comp (hs.const_mul_atTop hκ))).const_add 1
        rw [mul_zero, add_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [hνpos, hs2, hsv] with i hi hsi2 ⟨hs1, _, _⟩
        have hsi : 0 < s i := by linarith
        have hνeq : ν i = κ * s i ^ 2 := by rw [hsi2]; field_simp
        simp only [hw_def, ht_def]
        rw [hνeq]; field_simp; ring
      have hH : Tendsto (fun i => nucleationShapeRatio (t i)) l (𝓝 1) := by
        have := continuousAt_nucleationShapeRatio.tendsto.comp ht
        rwa [nucleationShapeRatio_one] at this
      have hlim : Tendsto (fun i => exp (-(w i ^ 2 * nucleationShapeRatio (t i)))) l
          (𝓝 (exp (-(v ^ 2 * 1)))) :=
        (Real.continuous_exp.tendsto _).comp (((hw.pow 2).mul hH).neg)
      have hbt : Tendsto (fun i => b (t i)) l (𝓝 1) := by
        have := hbc.tendsto.comp ht
        rwa [hb1] at this
      have hlim' := hlim.div hbt one_ne_zero
      rw [div_one, mul_one, show -v ^ 2 = -1 * v ^ 2 by ring] at hlim'
      refine hlim'.congr' ?_
      filter_upwards [hνpos, hs2, hmem] with i hi hsi2 hx
      simp only [hF_def, hG_def]
      rw [Set.indicator_of_mem hx]
      have ht0 : 0 ≤ t i := div_nonneg (Nat.cast_nonneg _) hi.le
      have hsi : 0 < s i := by
        rw [hs_def]; exact Real.sqrt_pos.mpr (div_pos hi hκ)
      have key : w i ^ 2 * nucleationShapeRatio (t i) = κ * ν i * nucleationShape (t i) := by
        rw [nucleationShape_eq_mul ht0]
        simp only [hw_def, ht_def]
        rw [div_pow _ (s i), hsi2]
        field_simp
      show exp (-(w i ^ 2 * nucleationShapeRatio (t i))) / b (t i) =
        exp (-(κ * ν i * nucleationShape (t i))) / b (t i)
      rw [key]
  have hgauss : ∫ v : ℝ, exp (-1 * v ^ 2) = √π := by
    rw [integral_gaussian]; simp
  rw [hgauss] at hstep2
  have hfin := hstep2.const_mul (√π)⁻¹
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hfin
  refine hfin.congr' ?_
  filter_upwards [hstep1] with i hi
  rw [← hi]


/-- **Discrete Laplace method for the reduced barrier (unweighted case `b ≡ 1`).** If `ν → ∞` along a countably generated
filter and the sink satisfies `M ≥ c ν` with `c > 1`, then for every `κ > 0`
`√(κ/(πν)) ∑_{n=1}^{M−1} exp(−κν E(n/ν)) → 1`. -/
theorem tendsto_nucleationShape_lattice_sum {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ c : ℝ} (hκ : 0 < κ) (hc : 1 < c) {ν : ι → ℝ} (hν : Tendsto ν l atTop) {M : ι → ℕ}
    (hM : ∀ᶠ i in l, c * ν i ≤ M i) :
    Tendsto (fun i => √(κ / (π * ν i)) *
      ∑ n ∈ Ico 1 (M i), exp (-(κ * ν i * nucleationShape ((n : ℝ) / ν i)))) l (𝓝 1) := by
  have h := tendsto_nucleationShape_lattice_sum_weighted (b := fun _ => 1) (m := 1) (p := 0)
    hκ hc one_pos le_rfl rfl continuousAt_const (fun s _ => by simp) hν hM
  simpa using h

/-! ### The classical cluster free energy -/

/-- Closed form of the first derivative of `ΔG` on `n > 0`. -/
private noncomputable def clusterFreeEnergyDeriv (σ Δμ n : ℝ) : ℝ :=
  -Δμ + σ * ((2 : ℝ) / 3 * n ^ ((2 : ℝ) / 3 - 1))

private theorem hasDerivAt_clusterFreeEnergy (σ Δμ : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (clusterFreeEnergy σ Δμ) (clusterFreeEnergyDeriv σ Δμ n) n := by
  have hlin : HasDerivAt (fun x : ℝ => -(x * Δμ)) (-(1 * Δμ)) n :=
    ((hasDerivAt_id n).mul_const Δμ).neg
  have hpow := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hn.ne')).const_mul σ
  have := hlin.add hpow
  convert this using 1 <;> first | rfl | (rw [clusterFreeEnergyDeriv]; ring)

private theorem hasDerivAt_clusterFreeEnergyDeriv (σ Δμ : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (clusterFreeEnergyDeriv σ Δμ)
      (σ * ((2 : ℝ) / 3 * (((2 : ℝ) / 3 - 1) * n ^ ((2 : ℝ) / 3 - 1 - 1)))) n := by
  have hpow := ((Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3 - 1)
    (Or.inl hn.ne')).const_mul ((2 : ℝ) / 3)).const_mul σ
  have := (hasDerivAt_const n (-Δμ)).add hpow
  convert this using 1 <;> first | rfl | simp

private theorem cube_rpow {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : (c ^ 3) ^ z = c ^ (3 * z) := by
  rw [← Real.rpow_natCast_mul hc]
  norm_num

private theorem criticalSize_pos {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    0 < clusterCriticalSize σ Δμ := by
  rw [clusterCriticalSize]; positivity

/-- `ΔG(x) = Δμ n*/2 − Δμ n* E(x/n*)/6` for `x ≥ 0`: the free energy in units of the critical
size. -/
private theorem clusterFreeEnergy_eq_shape {σ Δμ x : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hx : 0 ≤ x) :
    clusterFreeEnergy σ Δμ x = Δμ * clusterCriticalSize σ Δμ / 2 -
      Δμ * clusterCriticalSize σ Δμ * nucleationShape (x / clusterCriticalSize σ Δμ) / 6 := by
  have hq : 0 < 2 * σ / (3 * Δμ) := by positivity
  set q := 2 * σ / (3 * Δμ) with hq_def
  have hν : clusterCriticalSize σ Δμ = q ^ 3 := rfl
  have hq3 : (q ^ 3) ^ ((2 : ℝ) / 3) = q ^ 2 := by
    rw [cube_rpow hq.le, show (3 : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [clusterFreeEnergy, nucleationShape, hν, Real.div_rpow hx (by positivity), hq3]
  have hσq : σ = 3 * Δμ * q / 2 := by rw [hq_def]; field_simp
  rw [hσq]
  field_simp
  ring

/-- **Critical point.** The derivative of `ΔG` vanishes at `n* = (2σ/(3Δμ))³`. -/
theorem hasDerivAt_clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    HasDerivAt (clusterFreeEnergy σ Δμ) 0 (clusterCriticalSize σ Δμ) := by
  have hd := hasDerivAt_clusterFreeEnergy σ Δμ (criticalSize_pos hσ hΔμ)
  convert hd using 1
  have hq : 0 < 2 * σ / (3 * Δμ) := by positivity
  rw [clusterFreeEnergyDeriv, clusterCriticalSize, cube_rpow hq.le]
  have h : (2 * σ / (3 * Δμ)) ^ ((3 : ℝ) * (2 / 3 - 1)) = (2 * σ / (3 * Δμ))⁻¹ := by
    rw [show (3 : ℝ) * (2 / 3 - 1) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le,
      Real.rpow_natCast, pow_one]
  rw [h]
  field_simp
  ring

/-- **Global maximum.** On `x ≥ 0` the cluster free energy is at most its value at `n*`. -/
theorem clusterFreeEnergy_le_criticalSize {σ Δμ x : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ)
    (hx : 0 ≤ x) : clusterFreeEnergy σ Δμ x ≤ clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) := by
  have hν := criticalSize_pos hσ hΔμ
  rw [clusterFreeEnergy_eq_shape hσ hΔμ hx, clusterFreeEnergy_eq_shape hσ hΔμ hν.le,
    div_self hν.ne']
  have h1 : nucleationShape 1 = 0 := by simp [nucleationShape]; norm_num
  have h0 := nucleationShape_nonneg (div_nonneg hx hν.le)
  rw [h1]
  have : 0 ≤ Δμ * clusterCriticalSize σ Δμ * nucleationShape (x / clusterCriticalSize σ Δμ) :=
    by positivity
  linarith

/-- **Barrier.** `ΔG(n*) = 4σ³/(27Δμ²)`. -/
theorem clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) = 4 * σ ^ 3 / (27 * Δμ ^ 2) := by
  have hc : 0 ≤ 2 * σ / (3 * Δμ) := by positivity
  rw [clusterFreeEnergy, clusterCriticalSize, cube_rpow hc]
  have h2 : (2 * σ / (3 * Δμ)) ^ ((3 : ℝ) * (2 / 3)) = (2 * σ / (3 * Δμ)) ^ 2 := by
    rw [show (3 : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [h2]
  field_simp
  ring

/-- **Curvature at the critical size.** `ΔG″(n*) = −Δμ/(3n*)` (equivalently `−9Δμ⁴/(8σ³)`). -/
theorem deriv_deriv_clusterFreeEnergy_criticalSize {σ Δμ : ℝ} (hσ : 0 < σ) (hΔμ : 0 < Δμ) :
    deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ) =
      -Δμ / (3 * clusterCriticalSize σ Δμ) := by
  have hc : 0 < 2 * σ / (3 * Δμ) := by positivity
  have hstar := criticalSize_pos hσ hΔμ
  have heq : clusterFreeEnergyDeriv σ Δμ =ᶠ[𝓝 (clusterCriticalSize σ Δμ)]
      deriv (clusterFreeEnergy σ Δμ) := by
    filter_upwards [lt_mem_nhds hstar] with m hm
    exact ((hasDerivAt_clusterFreeEnergy σ Δμ hm).deriv).symm
  rw [← heq.deriv_eq, (hasDerivAt_clusterFreeEnergyDeriv σ Δμ hstar).deriv]
  rw [clusterCriticalSize, cube_rpow hc.le]
  have h4 : (2 * σ / (3 * Δμ)) ^ ((3 : ℝ) * (2 / 3 - 1 - 1)) = ((2 * σ / (3 * Δμ)) ^ 4)⁻¹ := by
    rw [show (3 : ℝ) * (2 / 3 - 1 - 1) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le,
      Real.rpow_natCast]
  rw [h4]
  field_simp
  ring

private theorem tendsto_criticalSize {Δμ : ℝ} (hΔμ : 0 < Δμ) :
    Tendsto (fun σ => clusterCriticalSize σ Δμ) atTop atTop := by
  have h : Tendsto (fun σ : ℝ => 2 * σ / (3 * Δμ)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const (by positivity)
  exact (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp h

/-! ### The Zeldovich limit of the exact steady state -/

/-! ### Size-dependent attachment `β_n = β* · b(n/n*)` -/

/-- **Laplace asymptotic of the exact resistance with size-dependent attachment.** Attachment
coefficients `β_n = β* b(n/n*)` with `b(1) = 1` (so `β*` is the attachment at the critical size),
`b` continuous at `1` and `b(s) ≥ m · min(s, 1)^p` for `s > 0` (`m > 0`, `p ≥ 0`; this covers
`b(s) = s^{2/3}`). Then `∑_{n=1}^{M−1} 1/(β_n f_n)` divided by
`(β* N₁)⁻¹ exp(ΔG*/kT) √(2πkT/|ΔG″(n*)|)` tends to `1` as `σ → ∞`. -/
theorem beckerDoring_resistance_zeldovich_asymptotic_sizeDependent {Δμ kT N₁ βstar c m p : ℝ}
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < βstar) (hc : 1 < c) (hm : 0 < m)
    (hp : 0 ≤ p) {b : ℝ → ℝ} (hb1 : b 1 = 1) (hbc : ContinuousAt b 1)
    (hbLow : ∀ s, 0 < s → m * (min s 1) ^ p ≤ b s) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ) :
    Tendsto (fun σ => (∑ n ∈ Ico 1 (M σ), 1 / (βstar * b ((n : ℝ) / clusterCriticalSize σ Δμ) *
          clusterEquilibrium N₁ kT σ Δμ n)) /
        (1 / (βstar * N₁) * exp (clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) / kT) *
          √(2 * π * kT / |deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)|)))
      atTop (𝓝 1) := by
  set κ := Δμ / (6 * kT) with hκ_def
  have hκ : 0 < κ := by positivity
  have hcore := tendsto_nucleationShape_lattice_sum_weighted (l := atTop) hκ hc hm hp hb1 hbc hbLow
    (tendsto_criticalSize hΔμ) hSink
  refine hcore.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have hν := criticalSize_pos hσ hΔμ
  set ν := clusterCriticalSize σ Δμ with hν_def
  rw [deriv_deriv_clusterFreeEnergy_criticalSize hσ hΔμ, ← hν_def]
  have hstar : clusterFreeEnergy σ Δμ ν = Δμ * ν / 2 := by
    rw [clusterFreeEnergy_eq_shape hσ hΔμ hν.le, ← hν_def, div_self hν.ne']
    simp [nucleationShape]; norm_num
  rw [hstar]
  have habs : |-Δμ / (3 * ν)| = Δμ / (3 * ν) := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  rw [habs]
  have hsq : √(2 * π * kT / (Δμ / (3 * ν))) = (√(κ / (π * ν)))⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; rw [hκ_def]; field_simp; ring
  rw [hsq]
  have hterm : ∀ n ∈ Ico 1 (M σ), 1 / (βstar * b ((n : ℝ) / ν) * clusterEquilibrium N₁ kT σ Δμ n) =
      1 / (βstar * N₁) * exp (Δμ * ν / 2 / kT) *
        (exp (-(κ * ν * nucleationShape ((n : ℝ) / ν))) / b ((n : ℝ) / ν)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have htpos : 0 < (n : ℝ) / ν := div_pos (by linarith) hν
    have hbpos : 0 < b ((n : ℝ) / ν) :=
      lt_of_lt_of_le (mul_pos hm (Real.rpow_pos_of_pos (lt_min htpos one_pos) p)) (hbLow _ htpos)
    have hfpos : 0 < clusterEquilibrium N₁ kT σ Δμ n := by rw [clusterEquilibrium]; positivity
    have hconst : 1 / (βstar * clusterEquilibrium N₁ kT σ Δμ n) =
        1 / (βstar * N₁) * exp (Δμ * ν / 2 / kT) * exp (-(κ * ν * nucleationShape ((n : ℝ) / ν))) := by
      rw [clusterEquilibrium, clusterFreeEnergy_eq_shape hσ hΔμ (Nat.cast_nonneg n), ← hν_def,
        mul_assoc (1 / (βstar * N₁)), ← Real.exp_add]
      have hY : Δμ * ν / 2 / kT + -(κ * ν * nucleationShape ((n : ℝ) / ν)) =
          -(-(Δμ * ν / 2 - Δμ * ν * nucleationShape ((n : ℝ) / ν) / 6) / kT) := by
        rw [hκ_def]; field_simp; ring
      rw [hY, Real.exp_neg]
      field_simp
    calc 1 / (βstar * b ((n : ℝ) / ν) * clusterEquilibrium N₁ kT σ Δμ n)
        = 1 / (βstar * clusterEquilibrium N₁ kT σ Δμ n) / b ((n : ℝ) / ν) := by
          field_simp
      _ = _ := by rw [hconst]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpos : 0 < 1 / (βstar * N₁) * exp (Δμ * ν / 2 / kT) := by positivity
  have hspos : 0 < √(κ / (π * ν)) := Real.sqrt_pos.mpr (by positivity)
  field_simp


/-- **Zeldovich limit of the exact flux with size-dependent attachment.** As
`beckerDoring_flux_zeldovich_limit`, but with attachment coefficients
`β_n = β* b(n/n*)` (`b(1) = 1`, `b` continuous at `1`, `b(s) ≥ m · min(s, 1)^p`), so that the
Zeldovich rate uses the attachment `β*` at the critical size. -/
theorem beckerDoring_flux_zeldovich_limit_sizeDependent {Δμ kT N₁ βstar c m p : ℝ}
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < βstar) (hc : 1 < c) (hm : 0 < m)
    (hp : 0 ≤ p) {b : ℝ → ℝ} (hb1 : b 1 = 1) (hbc : ContinuousAt b 1)
    (hbLow : ∀ s, 0 < s → m * (min s 1) ^ p ≤ b s) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ)
    {α conc : ℝ → ℕ → ℝ} {J : ℝ → ℝ}
    (hDetailed : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      βstar * b ((n : ℝ) / clusterCriticalSize σ Δμ) * clusterEquilibrium N₁ kT σ Δμ n =
        α σ (n + 1) * clusterEquilibrium N₁ kT σ Δμ (n + 1))
    (hSteady : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      beckerDoringFlux (fun k => βstar * b ((k : ℝ) / clusterCriticalSize σ Δμ)) (α σ) (conc σ) n =
        J σ)
    (hMonomer : ∀ᶠ σ in atTop, conc σ 1 = clusterEquilibrium N₁ kT σ Δμ 1)
    (hAbsorb : ∀ᶠ σ in atTop, conc σ (M σ) = 0) :
    Tendsto (fun σ => J σ / zeldovichRate βstar N₁ kT σ Δμ) atTop (𝓝 1) := by
  have hres := beckerDoring_resistance_zeldovich_asymptotic_sizeDependent hΔμ hkT hN₁ hβ hc hm hp
    hb1 hbc hbLow hSink
  have hinv := hres.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  have hbig : ∀ᶠ σ in atTop, 2 ≤ clusterCriticalSize σ Δμ :=
    (tendsto_criticalSize hΔμ).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop 0, hbig, hSink, hDetailed, hSteady, hMonomer, hAbsorb]
    with σ hσ hbigσ hSinkσ hDσ hSσ hMσ hAσ
  have hν := criticalSize_pos hσ hΔμ
  have hM1 : 1 < M σ := by
    have : (1 : ℝ) < M σ := by nlinarith
    exact_mod_cast this
  have hf : ∀ n ∈ Icc 1 (M σ), 0 < clusterEquilibrium N₁ kT σ Δμ n :=
    fun n _ => by rw [clusterEquilibrium]; positivity
  have hβn : ∀ n ∈ Ico 1 (M σ), 0 < βstar * b ((n : ℝ) / clusterCriticalSize σ Δμ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have htpos : 0 < (n : ℝ) / clusterCriticalSize σ Δμ := div_pos (by linarith) hν
    exact mul_pos hβ (lt_of_lt_of_le
      (mul_pos hm (Real.rpow_pos_of_pos (lt_min htpos one_pos) p)) (hbLow _ htpos))
  have hJ := beckerDoring_steady_flux
    (β := fun k => βstar * b ((k : ℝ) / clusterCriticalSize σ Δμ))
    (f := clusterEquilibrium N₁ kT σ Δμ) hM1 hβn hf hDσ hSσ hMσ hAσ
  rw [hJ]
  set S := ∑ n ∈ Ico 1 (M σ), 1 / (βstar * b ((n : ℝ) / clusterCriticalSize σ Δμ) *
    clusterEquilibrium N₁ kT σ Δμ n) with hS_def
  set D := |deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)| with hD_def
  have hDpos : 0 < D := by
    rw [hD_def, deriv_deriv_clusterFreeEnergy_criticalSize hσ hΔμ, neg_div, abs_neg,
      abs_of_pos (by positivity)]
    positivity
  have hSpos : 0 < S := by
    rw [hS_def]
    apply Finset.sum_pos
    · intro n hn
      have := hf n (by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega)
      have := hβn n hn
      positivity
    · exact ⟨1, by rw [Finset.mem_Ico]; omega⟩
  have hroot : √(2 * π * kT / D) * √(D / (2 * π * kT)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 * π * kT / D * (D / (2 * π * kT)) = 1 by field_simp]
    simp
  rw [zeldovichRate, zeldovichFactor, ← hD_def]
  set G := clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) with hG_def
  set A := 1 / (βstar * N₁) * exp (G / kT) * √(2 * π * kT / D) with hA_def
  have hA : A * (√(D / (2 * π * kT)) * βstar * N₁ * exp (-G / kT)) = 1 := by
    have he : exp (-G / kT) = (exp (G / kT))⁻¹ := by rw [neg_div, Real.exp_neg]
    have hepos : 0 < exp (G / kT) := exp_pos _
    rw [he, hA_def]
    calc 1 / (βstar * N₁) * exp (G / kT) * √(2 * π * kT / D) *
          (√(D / (2 * π * kT)) * βstar * N₁ * (exp (G / kT))⁻¹)
        = (√(2 * π * kT / D) * √(D / (2 * π * kT))) * ((βstar * N₁) / (βstar * N₁)) *
            (exp (G / kT) * (exp (G / kT))⁻¹) := by ring
      _ = 1 := by
        rw [hroot, div_self (by positivity), mul_inv_cancel₀ hepos.ne']; ring
  have hR : √(D / (2 * π * kT)) * βstar * N₁ * exp (-G / kT) = A⁻¹ :=
    eq_inv_of_mul_eq_one_right hA
  have hApos : A ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hA; exact zero_ne_one hA
  rw [hR, inv_div]
  field_simp


/-- **Surface-limited attachment `β_n = β* (n/n*)^{2/3}`.** The standard attachment rate
proportional to the cluster surface satisfies the hypotheses with `m = 1`, `p = 2/3`, so the exact
steady flux is asymptotic to the Zeldovich rate with `β* = β_{n*}`. -/
theorem beckerDoring_flux_zeldovich_limit_surfaceAttachment {Δμ kT N₁ βstar c : ℝ}
    (hΔμ : 0 < Δμ) (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < βstar) (hc : 1 < c) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ)
    {α conc : ℝ → ℕ → ℝ} {J : ℝ → ℝ}
    (hDetailed : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      βstar * ((n : ℝ) / clusterCriticalSize σ Δμ) ^ ((2 : ℝ) / 3) *
          clusterEquilibrium N₁ kT σ Δμ n =
        α σ (n + 1) * clusterEquilibrium N₁ kT σ Δμ (n + 1))
    (hSteady : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      beckerDoringFlux (fun k => βstar * ((k : ℝ) / clusterCriticalSize σ Δμ) ^ ((2 : ℝ) / 3))
        (α σ) (conc σ) n = J σ)
    (hMonomer : ∀ᶠ σ in atTop, conc σ 1 = clusterEquilibrium N₁ kT σ Δμ 1)
    (hAbsorb : ∀ᶠ σ in atTop, conc σ (M σ) = 0) :
    Tendsto (fun σ => J σ / zeldovichRate βstar N₁ kT σ Δμ) atTop (𝓝 1) :=
  beckerDoring_flux_zeldovich_limit_sizeDependent (b := fun s => s ^ ((2 : ℝ) / 3)) (m := 1)
    (p := (2 : ℝ) / 3) hΔμ hkT hN₁ hβ hc one_pos (by norm_num) (Real.one_rpow _)
    (Real.continuous_rpow_const (by norm_num)).continuousAt
    (fun s hs => by
      rw [one_mul]
      exact Real.rpow_le_rpow (le_min hs.le zero_le_one) (min_le_left _ _) (by norm_num))
    hSink hDetailed hSteady hMonomer hAbsorb

/-- **Laplace asymptotic of the exact Becker–Döring resistance (constant attachment; the case
`b ≡ 1` of `beckerDoring_resistance_zeldovich_asymptotic_sizeDependent`).** With equilibrium densities
`f_n = N₁ exp(−ΔG(n)/kT)`, constant attachment coefficient `β*` and a sink at `M ≥ c n*`
(`c > 1`), the exact sum `∑_{n=1}^{M−1} 1/(β* f_n)` divided by the Zeldovich–Frenkel value
`(β* N₁)⁻¹ exp(ΔG*/kT) √(2πkT/|ΔG″(n*)|)` tends to `1` in the large-barrier limit `σ → ∞`
(with `Δμ`, `kT` fixed). -/
theorem beckerDoring_resistance_zeldovich_asymptotic {Δμ kT N₁ β c : ℝ} (hΔμ : 0 < Δμ)
    (hkT : 0 < kT) (hN₁ : 0 < N₁) (hβ : 0 < β) (hc : 1 < c) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ) :
    Tendsto (fun σ => (∑ n ∈ Ico 1 (M σ), 1 / (β * clusterEquilibrium N₁ kT σ Δμ n)) /
        (1 / (β * N₁) * exp (clusterFreeEnergy σ Δμ (clusterCriticalSize σ Δμ) / kT) *
          √(2 * π * kT / |deriv (deriv (clusterFreeEnergy σ Δμ)) (clusterCriticalSize σ Δμ)|)))
      atTop (𝓝 1) := by
  have h := beckerDoring_resistance_zeldovich_asymptotic_sizeDependent (b := fun _ => 1) (m := 1)
    (p := 0) hΔμ hkT hN₁ hβ hc one_pos le_rfl rfl continuousAt_const (fun s _ => by simp) hSink
  simpa using h

/-- **Becker–Döring rate with the Zeldovich factor as a limit theorem (constant attachment; the
case `b ≡ 1` of `beckerDoring_flux_zeldovich_limit_sizeDependent`).** Let the cluster chain
`1, …, M` carry any steady state in the sense of PT-17 (detailed balance, constant flux `J`,
`c₁ = f₁`, `c_M = 0`) with equilibrium densities `f_n = N₁ exp(−ΔG(n)/kT)`, constant attachment
coefficient `β*` and a sink at `M ≥ c n*`, `c > 1`. Then in the large-barrier limit `σ → ∞` the
exact flux divided by the Zeldovich rate `Z β* N₁ exp(−ΔG*/kT)`, with
`Z = √(|ΔG″(n*)|/(2πkT))`, tends to `1`. -/
theorem beckerDoring_flux_zeldovich_limit {Δμ kT N₁ β c : ℝ} (hΔμ : 0 < Δμ) (hkT : 0 < kT)
    (hN₁ : 0 < N₁) (hβ : 0 < β) (hc : 1 < c) {M : ℝ → ℕ}
    (hSink : ∀ᶠ σ in atTop, c * clusterCriticalSize σ Δμ ≤ M σ)
    {α conc : ℝ → ℕ → ℝ} {J : ℝ → ℝ}
    (hDetailed : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      β * clusterEquilibrium N₁ kT σ Δμ n = α σ (n + 1) * clusterEquilibrium N₁ kT σ Δμ (n + 1))
    (hSteady : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (M σ),
      beckerDoringFlux (fun _ => β) (α σ) (conc σ) n = J σ)
    (hMonomer : ∀ᶠ σ in atTop, conc σ 1 = clusterEquilibrium N₁ kT σ Δμ 1)
    (hAbsorb : ∀ᶠ σ in atTop, conc σ (M σ) = 0) :
    Tendsto (fun σ => J σ / zeldovichRate β N₁ kT σ Δμ) atTop (𝓝 1) := by
  have h := beckerDoring_flux_zeldovich_limit_sizeDependent (b := fun _ => 1) (m := 1) (p := 0)
    hΔμ hkT hN₁ hβ hc one_pos le_rfl rfl continuousAt_const (fun s _ => by simp) hSink
    (hDetailed.mono fun σ h n hn => by simpa using h n hn)
    (hSteady.mono fun σ h n hn => by simpa using h n hn) hMonomer hAbsorb
  simpa using h

end Coelestis.PhaseTransformations
