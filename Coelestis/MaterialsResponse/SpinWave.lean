import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import LeanCondensedMatter.Models.Heisenberg.SpinWaveSpectrum
import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnonFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Stoodfast.Materials.BlochSpinWave

/-!
# MR-09 · Spin waves: ferromagnetic magnon dispersion and the Bloch T^{3/2} law (statement)

**Theory.** In a Heisenberg ferromagnet the low-lying excitations are spin waves (magnons).
Linear spin-wave theory (Holstein–Primakoff bosons kept to quadratic order) gives, on a
`d`-dimensional hypercubic lattice of spacing `a`, the magnon energy

  `ħω(k) = 2JS Σᵢ (1 − cos(kᵢ a))`,

which is `≥ 0`, vanishes exactly on the reciprocal lattice `(2π/a)ℤ^d` (the Goldstone mode), and
is quadratic at small `k`: `ħω(k)/|k|² → JSa²`. Bloch's law: with a quadratic dispersion
`ħω = D k²`, the thermal magnon number per volume is proportional to
`∫_{ℝ³} dk / (e^{Dk²/kT} − 1)`, and the substitution `k = √(kT/D) q` gives
`∫ dk / (e^{Dk²/kT} − 1) = (kT/D)^{3/2} · C` with `C = ∫ dq / (e^{q²} − 1)`; hence the
magnetization deficit `M(0) − M(T) ∝ T^{3/2}` (Bloch 1930; Holstein and Primakoff 1940).

**Convention.** `H = −J Σ_{⟨ij⟩} S_i · S_j` with each nearest-neighbour bond counted once,
spins measured in units of `ħ` (so `S_i · S_j` is dimensionless), `J > 0` ferromagnetic. At
quadratic Holstein–Primakoff order `S_i · S_j ≈ S² − S (n_i + n_j − a_i† a_j − a_j† a_i)`, and
each site lies in `2d` bonds, which gives `2JS Σᵢ (1 − cos kᵢa)`; at small `k`
`1 − cos x ≈ x²/2`, so `ħω ≈ JSa²|k|²`. Both formulas of the catalogue row are correct in this
convention. The vendored LeanCondensedMatter ring uses `H = −2J_v Σ S_i · S_j` (bond once), so its
`J_v` is our `J/2`: `quadraticMagnon_oneMagnon_energy` passes `J/2` to it.
The vendor's algebraic ring model is defined for `N ≥ 1`; its source identifies `N ≥ 3` as the physical ring,
so the `N = 1, 2` cases here are formal extensions only.

**Definitions reused.** `Models.Heisenberg.dispersion J a k = 2J(1 − cos(ak))`,
`Models.Heisenberg.wavevector`, and the quadratic Holstein–Primakoff ring
`Models.Heisenberg.QuadraticMagnon.excitationHamiltonian` with its Fourier modes, all from
vendored LeanCondensedMatter (`Models/Heisenberg/SpinWaveSpectrum`, `QuadraticMagnon`,
`QuadraticMagnonFourier`). Wavevectors live in `EuclideanSpace ℝ (Fin d)` so that `‖k‖` is the
Euclidean length; integrals over `ℝ³` use the volume (Lebesgue) measure of
`EuclideanSpace ℝ (Fin 3)`.

**What is stated.**
* `magnonEnergy J S a k := Σᵢ dispersion (J S) a kᵢ`, equal to `2JS Σᵢ (1 − cos(a kᵢ))`
  (`magnonEnergy_eq`), is the `d`-dimensional magnon energy as a function of a real spin `S`.
* `quadraticMagnon_oneMagnon_energy`: on the vendored algebraic ring model (`N ≥ 1`, `d = 1`,
  periodic; physical rings require `N ≥ 3`), the
  quadratic Holstein–Primakoff Hamiltonian with spin `S = twiceSpin/2`, written in the `−J`
  convention, has the one-magnon Fourier states as eigenvectors with energies
  `magnonEnergy J S a k` at the allowed wavevectors `k = 2πq/(Na)`. This is where the factor
  `2JS` is derived rather than assumed; for `d > 1` the dispersion is the stated formula.
* `magnonEnergy_nonneg`, `magnonEnergy_eq_zero_iff`: `ħω ≥ 0` for `J, S ≥ 0`, and for `J, S > 0`,
  `a ≠ 0`, `ħω(k) = 0` iff every `kᵢ` is an integer multiple of `2π/a`.
* `tendsto_magnonEnergy_div_norm_sq`: `ħω(k)/‖k‖² → JSa²` as `k → 0`, `k ≠ 0`.
* `integral_bloch_scaling`: for `D, kT > 0`,
  `∫_{ℝ³} 1/(e^{D‖k‖²/kT} − 1) dk = (kT/D)^{3/2} ∫_{ℝ³} 1/(e^{‖q‖²} − 1) dq` as Bochner integrals.
  This holds with no integrability hypothesis (a non-integrable function has Bochner integral `0`
  on both sides), so it carries information only together with the next two statements.
* `lintegral_bloch_scaling`: the same scaling for the integrals in `[0, ∞]` (lower Lebesgue
  integrals of the nonnegative integrand), so `C ∈ [0, ∞]` is defined without hypotheses.
* `lintegral_blochIntegrand_lt_top`: `C < ∞`, i.e. the Bloch integral converges.

**Not covered.** The exact Holstein–Primakoff square roots and the magnon–magnon interaction
(quartic terms); the identification of the quadratic Hamiltonian with the spin Hamiltonian in the
capped spin sector; the `d`-dimensional lattice Hamiltonian itself (only the `d = 1` ring is
diagonalized, from the vendor); the thermodynamic limit replacing `Σ_k` by `V ∫ d³k/(2π)³` and the
cut-off at the Brillouin-zone boundary (Bloch's integral extends `D k²` to all of `ℝ³`, valid only
for `kT ≪ JS`); the value `C = π^{3/2} ζ(3/2)` (vendored stoodfast-lean
`Stoodfast.Materials.BlochSpinWave.magnonDensity_eq` evaluates the radial form of the integral
with `ζ(3/2)`, catalogued as MR-09.9 and MR-09.10, but the reduction from `ℝ³` to the radial form
is not proved there, so it is not connected to `C` here); the prefactor `g μ_B/(2π)³` of the magnetization
deficit; anisotropy gaps and dipolar interactions; antiferromagnets.

**Proof sketch.** `magnonEnergy_eq`, nonnegativity and the zero set are termwise:
`1 − cos x ≥ 0` with equality iff `x ∈ 2πℤ` (`Real.cos_eq_one_iff`). The ring eigenvalue is the
vendor's `excitationHamiltonian_oneParticle_fourierBasis` at coupling `J/2`, with
`cyclicLaplacianEigenvalue (J/2 · 2S) q = dispersion (J S) a (2πq/(Na))` by the vendor's
`dispersion_wavevector`. The small-`k` limit turns the vendor's one-dimensional
`tendsto_dispersion_div_sq` into `dispersion (JS) a x − JSa²x² = o(x²)`, composes it with each
coordinate, bounds `kᵢ² ≤ ‖k‖²` and sums, using `‖k‖² = Σ kᵢ²`. The Bloch scaling writes the
integrand as `q ↦ 1/(e^{‖q‖²} − 1)` evaluated at `s⁻¹ • k` with `s = √(kT/D)` and uses the
Haar-measure change of variables in `ℝ³` (`Measure.integral_comp_inv_smul`, and
`Measure.map_addHaar_smul` for the lower integral), `s³ = (kT/D)^{3/2}`. Finiteness of `C`:
`e^x − 1 ≥ x` gives the bound `‖q‖^{−2}` near `0` (integrable on the unit ball in dimension 3,
`integrableOn_ball_of_norm_le_rpow`), and `e^x − 1 ≥ x²/2` gives `32 (1 + ‖q‖)^{−4}` outside
(`integrable_one_add_norm`).

Catalogue id: MR-09.
-/

namespace Coelestis.MaterialsResponse

open MeasureTheory Filter Asymptotics
open scoped Topology

/-- Linear spin-wave magnon energy `ħω(k) = Σᵢ 2JS (1 − cos(a kᵢ))` on the `d`-dimensional
hypercubic lattice of spacing `a`, exchange `J` (convention `H = −J Σ_{⟨ij⟩} S_i·S_j`, bond once)
and spin `S`; each term is the vendored one-dimensional `dispersion (J S) a kᵢ`. -/
noncomputable def magnonEnergy {d : ℕ} (J S a : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, Models.Heisenberg.dispersion (J * S) a (k i)

/-- Bose–Einstein integrand `1/(e^{D‖k‖²/kT} − 1)` of Bloch's integral for the quadratic
dispersion `ħω = D k²` at thermal energy `kT`, on `ℝ³`. (At `k = 0` Lean's `1/0 = 0`; a single
point does not affect the integrals.) -/
noncomputable def blochIntegrand (D kT : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (Real.exp (D * ‖k‖ ^ 2 / kT) - 1)

/-- The magnon energy written out: `ħω(k) = 2JS Σᵢ (1 − cos(a kᵢ))`. -/
theorem magnonEnergy_eq {d : ℕ} (J S a : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    magnonEnergy J S a k = 2 * J * S * ∑ i, (1 - Real.cos (a * k i)) := by
  rw [magnonEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Models.Heisenberg.dispersion]
  ring

/-- **Linear spin-wave theory on the ring.** The quadratic Holstein–Primakoff Hamiltonian of the
vendored algebraic `N`-site ferromagnetic ring model (`N ≥ 1`; the physical ring requires `N ≥ 3`),
for exchange `J` in the convention `H = −J Σ S_i·S_j`
(vendor coupling `J/2`) and spin `S = twiceSpin/2`, has each one-magnon Fourier state as an
eigenvector, with eigenvalue the magnon energy `2JS(1 − cos(ka))` at the allowed wavevector
`k = 2πq/(Na)`. -/
theorem quadraticMagnon_oneMagnon_energy {N : ℕ} [NeZero N] (J a : ℝ) (ha : a ≠ 0)
    (twiceSpin : ℕ) (q : ZMod N) :
    Models.Heisenberg.QuadraticMagnon.excitationHamiltonian (N := N) (J / 2) twiceSpin
        (SecondQuantization.Bosonic.oneParticleEmbedding (ZMod.fourierBasis q)) =
      ((magnonEnergy J ((twiceSpin : ℝ) / 2) a
          (EuclideanSpace.single (0 : Fin 1) (Models.Heisenberg.wavevector a q)) : ℝ) : ℂ) •
        SecondQuantization.Bosonic.oneParticleEmbedding (ZMod.fourierBasis q) := by
  rw [Models.Heisenberg.QuadraticMagnon.excitationHamiltonian_oneParticle_fourierBasis]
  congr 2
  have h1 : (EuclideanSpace.single (0 : Fin 1) (Models.Heisenberg.wavevector a q)) 0 =
      Models.Heisenberg.wavevector a q := by simp
  rw [magnonEnergy, Fin.sum_univ_one, h1, Models.Heisenberg.dispersion_wavevector _ _ ha]
  congr 1
  ring

/-- The ferromagnetic magnon energy is nonnegative: `ħω(k) ≥ 0` for `J ≥ 0`, `S ≥ 0`. -/
theorem magnonEnergy_nonneg {d : ℕ} {J S : ℝ} (hJ : 0 ≤ J) (hS : 0 ≤ S) (a : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : 0 ≤ magnonEnergy J S a k := by
  rw [magnonEnergy_eq]
  have hsum : 0 ≤ ∑ i, (1 - Real.cos (a * k i)) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.2 (Real.cos_le_one _)
  positivity

/-- **Goldstone mode.** For `J, S > 0` and `a ≠ 0`, `ħω(k) = 0` exactly when `k` lies in the
reciprocal lattice `(2π/a)ℤ^d`, i.e. `k ≡ 0`. -/
theorem magnonEnergy_eq_zero_iff {d : ℕ} {J S a : ℝ} (hJ : 0 < J) (hS : 0 < S) (ha : a ≠ 0)
    (k : EuclideanSpace ℝ (Fin d)) :
    magnonEnergy J S a k = 0 ↔ ∀ i, ∃ n : ℤ, k i = n * (2 * Real.pi / a) := by
  have hc : (2 * J * S) ≠ 0 := by positivity
  rw [magnonEnergy_eq, mul_eq_zero, or_iff_right hc,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (Real.cos_le_one _)]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, true_implies, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    Real.cos_eq_one_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp

/-- The one-dimensional dispersion minus its quadratic part is `o(x²)` at `0`. -/
private lemma dispersion_sub_isLittleO (J S : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => Models.Heisenberg.dispersion (J * S) a x - J * S * a ^ 2 * x ^ 2)
      =o[𝓝 0] (fun x : ℝ => x ^ 2) := by
  rw [isLittleO_iff_tendsto']
  · have hsup : (𝓝 (0 : ℝ)) = 𝓝[≠] 0 ⊔ pure 0 := (nhdsNE_sup_pure 0).symm
    rw [hsup, tendsto_sup, ← hsup]
    constructor
    · have h := (Models.Heisenberg.tendsto_dispersion_div_sq (J * S) a ha).sub_const
        (J * S * a ^ 2)
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      rw [sub_div, mul_div_assoc, div_self hx0, mul_one]
    · rw [tendsto_pure_left]
      intro s hs
      simpa [Models.Heisenberg.dispersion] using mem_of_mem_nhds hs
  · filter_upwards with x hx
    have : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
    simp [this, Models.Heisenberg.dispersion]

/-- **Quadratic dispersion at small `k`.** `ħω(k)/‖k‖² → JSa²` as `k → 0` with `k ≠ 0`, so the
spin-wave stiffness is `D = JSa²`. -/
theorem tendsto_magnonEnergy_div_norm_sq {d : ℕ} (J S : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : EuclideanSpace ℝ (Fin d) => magnonEnergy J S a k / ‖k‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (J * S * a ^ 2)) := by
  set c := J * S * a ^ 2
  have hcoord (i : Fin d) :
      (fun k : EuclideanSpace ℝ (Fin d) =>
          Models.Heisenberg.dispersion (J * S) a (k i) - c * (k i) ^ 2)
        =o[𝓝 0] (fun k : EuclideanSpace ℝ (Fin d) => ‖k‖ ^ 2) := by
    have ht : Tendsto (fun k : EuclideanSpace ℝ (Fin d) => k i) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun k : EuclideanSpace ℝ (Fin d) => k i) :=
        (EuclideanSpace.proj i).continuous
      simpa using hcont.tendsto 0
    refine ((dispersion_sub_isLittleO J S ha).comp_tendsto ht).trans_isBigO ?_
    refine IsBigO.of_bound 1 (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, norm_pow, Real.norm_eq_abs, one_mul, abs_norm]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le k i) 2
  have hsum := IsLittleO.sum (s := Finset.univ) fun i _ => hcoord i
  have heq : (fun k : EuclideanSpace ℝ (Fin d) =>
      ∑ i, (Models.Heisenberg.dispersion (J * S) a (k i) - c * (k i) ^ 2)) =
      fun k => magnonEnergy J S a k - c * ‖k‖ ^ 2 := by
    funext k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, magnonEnergy]
  have hsum' : (fun k : EuclideanSpace ℝ (Fin d) => magnonEnergy J S a k - c * ‖k‖ ^ 2)
      =o[𝓝 0] (fun k : EuclideanSpace ℝ (Fin d) => ‖k‖ ^ 2) := by
    rw [← heq]
    exact hsum.congr_left fun k => by simp [Finset.sum_apply]
  have h0 := (hsum'.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {(0 : EuclideanSpace ℝ (Fin d))}ᶜ))).add_const c
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
  rw [sub_div, mul_div_assoc, div_self hk0, mul_one, sub_add_cancel]

/-- With `s = √(kT/D)`, the Bloch integrand at `(D, kT)` is the dimensionless one at `s⁻¹ • k`. -/
private lemma blochIntegrand_eq_comp {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    blochIntegrand D kT =
      fun k => blochIntegrand 1 1 ((Real.sqrt (kT / D))⁻¹ • k) := by
  funext k
  have hs : Real.sqrt (kT / D) ^ 2 = kT / D := Real.sq_sqrt (by positivity)
  simp only [blochIntegrand, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, hs, one_mul, div_one]
  congr 3
  field_simp

private lemma sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **Bloch scaling** (Bochner integrals). For `D, kT > 0`, the substitution `k = √(kT/D) q`
gives `∫_{ℝ³} dk/(e^{Dk²/kT} − 1) = (kT/D)^{3/2} ∫_{ℝ³} dq/(e^{q²} − 1)`. No integrability is
assumed (both sides are `0` if the integrand is not integrable); finiteness is
`lintegral_blochIntegrand_lt_top`. -/
theorem integral_bloch_scaling {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    ∫ k, blochIntegrand D kT k = (kT / D) ^ ((3 : ℝ) / 2) * ∫ q, blochIntegrand 1 1 q := by
  have h := Measure.integral_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (blochIntegrand 1 1) (Real.sqrt (kT / D))
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (by positivity), sqrt_pow_three (by positivity),
    smul_eq_mul] at h
  rw [← h, blochIntegrand_eq_comp hD hT]

/-- **Bloch scaling** in `[0, ∞]`. For `D, kT > 0`,
`∫⁻_{ℝ³} dk/(e^{Dk²/kT} − 1) = (kT/D)^{3/2} · C` with `C = ∫⁻_{ℝ³} dq/(e^{q²} − 1) ∈ [0, ∞]`. -/
theorem lintegral_bloch_scaling {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    ∫⁻ k, ENNReal.ofReal (blochIntegrand D kT k) =
      ENNReal.ofReal ((kT / D) ^ ((3 : ℝ) / 2)) * ∫⁻ q, ENNReal.ofReal (blochIntegrand 1 1 q) := by
  have hs : 0 < Real.sqrt (kT / D) := Real.sqrt_pos.2 (by positivity)
  have hsi : (Real.sqrt (kT / D))⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have hmap : Measure.map (MeasurableEquiv.smul₀ _ hsi)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ENNReal.ofReal ((kT / D) ^ ((3 : ℝ) / 2)) • volume := by
    rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul volume hsi,
      finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity),
      sqrt_pow_three (by positivity)]
  have h := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (fun y => ENNReal.ofReal (blochIntegrand 1 1 y)) (MeasurableEquiv.smul₀ _ hsi)
  rw [hmap, lintegral_smul_measure, MeasurableEquiv.coe_smul₀] at h
  rw [blochIntegrand_eq_comp hD hT, ← h, smul_eq_mul]

private lemma blochIntegrand_one_nonneg (q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ blochIntegrand 1 1 q := by
  simp only [blochIntegrand, one_mul, div_one]
  have : 0 ≤ Real.exp (‖q‖ ^ 2) - 1 := by
    linarith [Real.add_one_le_exp (‖q‖ ^ 2), sq_nonneg ‖q‖]
  positivity

/-- Near the origin: `1/(e^{‖q‖²} − 1) ≤ ‖q‖^{−2}`, from `e^x − 1 ≥ x`. -/
private lemma blochIntegrand_one_le_rpow (q : EuclideanSpace ℝ (Fin 3)) :
    blochIntegrand 1 1 q ≤ ‖q‖ ^ (-(2 : ℝ)) := by
  simp only [blochIntegrand, one_mul, div_one]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [Real.zero_rpow (by norm_num : -(2 : ℝ) ≠ 0)]
  · have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
    rw [Real.rpow_neg hn.le, Real.rpow_two, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (‖q‖ ^ 2)])

/-- Away from the origin: `1/(e^{‖q‖²} − 1) ≤ 32 (1 + ‖q‖)^{−4}` for `‖q‖ ≥ 1`, from
`e^x − 1 ≥ x²/2`. -/
private lemma blochIntegrand_one_le_decay (q : EuclideanSpace ℝ (Fin 3)) (hq : 1 ≤ ‖q‖) :
    blochIntegrand 1 1 q ≤ 32 * (1 + ‖q‖) ^ (-(4 : ℝ)) := by
  simp only [blochIntegrand, one_mul, div_one]
  set n := ‖q‖
  have hn : 0 < n := by linarith
  have hexp := Real.quadratic_le_exp_of_nonneg (sq_nonneg n)
  have h4 : (1 + n) ^ 4 ≤ (2 * n) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 1 / (Real.exp (n ^ 2) - 1) ≤ 1 / (n ^ 4 / 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg n])
    _ = 2 / n ^ 4 := by field_simp
    _ ≤ 32 * ((1 + n) ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- **Bloch's constant is finite**: `C = ∫_{ℝ³} dq/(e^{q²} − 1) < ∞` (the `1/q²` singularity at
`q = 0` is integrable in three dimensions and the integrand decays like `e^{−q²}`). -/
theorem lintegral_blochIntegrand_lt_top :
    ∫⁻ q, ENNReal.ofReal (blochIntegrand 1 1 q) < ⊤ := by
  have hmeas : Measurable (blochIntegrand 1 1) := by
    unfold blochIntegrand
    fun_prop
  have hball : IntegrableOn (blochIntegrand 1 1) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by simp; norm_num)
      (ae_of_all _ fun q => ?_) hmeas.aestronglyMeasurable
    rw [Real.norm_of_nonneg (blochIntegrand_one_nonneg q), one_mul]
    exact blochIntegrand_one_le_rpow q
  have hout : IntegrableOn (blochIntegrand 1 1) (Metric.ball 0 1)ᶜ := by
    refine (((integrable_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (r := 4) (by simp; norm_num)).const_mul 32).integrableOn).mono'
      hmeas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet.compl fun q hq => ?_)
    have hq1 : 1 ≤ ‖q‖ := by simpa using hq
    rw [Real.norm_of_nonneg (blochIntegrand_one_nonneg q)]
    exact blochIntegrand_one_le_decay q hq1
  have hint : Integrable (blochIntegrand 1 1) := by
    have h := hball.union hout
    rwa [Set.union_compl_self, integrableOn_univ] at h
  exact hint.lintegral_lt_top

/-! ## MR-09 restore: Bloch's constant and the link to the radial magnon density

Added 2026-12-25 by Claude Opus 5.5 medium. Expanding `1/(e^{|q|²} − 1) = Σ_{n≥1} e^{−n|q|²}`
(a.e., monotone convergence) and integrating the Gaussians over ℝ³ gives Bloch's constant
`C = π^{3/2} ζ(3/2)`. With the scaling MR-09.6 this identifies `(2π)⁻³ ∫_{ℝ³}` with the vendored
radial density `magnonDensity D kT 0` (MR-09.9 at zero gap) and with the zero-field deficit
MR-09.10. The identification is by value: both sides are computed, the polar-coordinate change of
variables itself is not formalized. -/

section MR09Restore

open Real

/-- Geometric series for the Bose factor: for `x > 0`,
`1/(eˣ − 1) = Σ_{n ≥ 0} e^{−(n+1)x}`. -/
private lemma bose_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-(((n : ℝ) + 1) * x))) (1 / (Real.exp x - 1)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le hr).mul_left (Real.exp (-x))
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx
  have hval : Real.exp (-x) * (1 - Real.exp (-x))⁻¹ = 1 / (Real.exp x - 1) := by
    rw [Real.exp_neg]
    have : (1 : ℝ) - (Real.exp x)⁻¹ ≠ 0 := by
      have : (Real.exp x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have : Real.exp x - 1 ≠ 0 := by linarith
    field_simp
  rw [← hval]
  convert hgeo using 1
  funext n
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

private lemma gaussian_three {b : ℝ} (hb : 0 < b) :
    ∫ q : EuclideanSpace ℝ (Fin 3), Real.exp (-b * ‖q‖ ^ 2) = (π / b) ^ ((3 : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp

/-- **Bloch's constant.** `C = ∫_{ℝ³} dq/(e^{|q|²} − 1) = π^{3/2} ζ(3/2)`. -/
theorem integral_blochIntegrand_one :
    ∫ q, blochIntegrand 1 1 q = π ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re := by
  set g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun n q => Real.exp (-(((n : ℝ) + 1) * ‖q‖ ^ 2)) with hg
  have hgint : ∀ n : ℕ, ∫ q, g n q = π ^ ((3 : ℝ) / 2) *
      (1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    intro n
    have h := gaussian_three (b := (n : ℝ) + 1) (by positivity)
    simp only [neg_mul] at h
    simp only [hg]
    rw [h, Real.div_rpow pi_pos.le (by positivity)]
    ring
  have hgpos : ∀ n : ℕ, Integrable (g n) := by
    intro n
    refine Integrable.of_integral_ne_zero ?_
    rw [hgint]
    have : 0 < (π ^ ((3 : ℝ) / 2) * (1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by positivity
    exact this.ne'
  -- the integrand is the a.e. sum of the Gaussians
  have hae : ∀ᵐ q : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (blochIntegrand 1 1 q) =
      ∑' n, ENNReal.ofReal (g n q) := by
    have hne : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne] with q hq
    have hq0 : q ≠ 0 := hq
    have hq2 : 0 < ‖q‖ ^ 2 := by positivity
    have hs := bose_hasSum hq2
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun n => g n q) (fun n => (Real.exp_pos _).le)
      hs.summable]
    congr 1
    simp only [hg]
    rw [hs.tsum_eq]
    simp [blochIntegrand]
  have hl : ∫⁻ q, ENNReal.ofReal (blochIntegrand 1 1 q) =
      ENNReal.ofReal (π ^ ((3 : ℝ) / 2) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    rw [lintegral_congr_ae hae, lintegral_tsum (fun n => by
      simp only [hg]; fun_prop)]
    have hterm : ∀ n : ℕ, ∫⁻ q, ENNReal.ofReal (g n q) =
        ENNReal.ofReal (π ^ ((3 : ℝ) / 2) * (1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
      intro n
      rw [← hgint n, ofReal_integral_eq_lintegral_ofReal (hgpos n)
        (ae_of_all _ fun q => (Real.exp_pos _).le)]
    simp only [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((Stoodfast.Materials.BlochSpinWave.summable_inv_succ_rpow).mul_left _), tsum_mul_left]
  have hnn : 0 ≤ᵐ[volume] blochIntegrand 1 1 := ae_of_all _ fun q => by
    simp only [Pi.zero_apply, blochIntegrand, one_mul, div_one]
    have : 0 ≤ Real.exp (‖q‖ ^ 2) - 1 := by
      have := Real.add_one_le_exp (‖q‖ ^ 2); nlinarith [sq_nonneg ‖q‖]
    positivity
  have hmeas : AEStronglyMeasurable (blochIntegrand 1 1) := by
    have : Measurable (blochIntegrand 1 1) := by unfold blochIntegrand; fun_prop
    exact this.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl, ENNReal.toReal_ofReal (by
    have : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := tsum_nonneg (fun n => by positivity)
    positivity), Stoodfast.Materials.BlochSpinWave.tsum_eq_zeta_three_halves]

/-- **Bloch integral with its constant.** For `D, kT > 0`,
`∫_{ℝ³} d³k/(e^{D k²/kT} − 1) = (kT/D)^{3/2} π^{3/2} ζ(3/2)`. -/
theorem integral_blochIntegrand_eq {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    ∫ k, blochIntegrand D kT k =
      (kT / D) ^ ((3 : ℝ) / 2) * (π ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re) := by
  rw [integral_bloch_scaling hD hT, integral_blochIntegrand_one]

/-- **Spherical reduction, in value.** The ℝ³ Bloch integral divided by `(2π)³` equals the vendored
radial magnon density at zero gap:
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D k²/kT} − 1) = (1/(2π²)) ∫₀^∞ q² dq/(e^{D q²/kT} − 1)`. -/
theorem integral_blochIntegrand_eq_magnonDensity {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D kT k =
      Stoodfast.Materials.BlochSpinWave.magnonDensity D kT 0 := by
  rw [Stoodfast.Materials.BlochSpinWave.magnonDensity_eq hD hT le_rfl,
    integral_blochIntegrand_eq hD hT, Stoodfast.Materials.BlochSpinWave.polylog]
  simp only [zero_div, neg_zero, Real.exp_zero, one_pow]
  rw [Stoodfast.Materials.BlochSpinWave.tsum_eq_zeta_three_halves]
  have hk : (kT / (4 * π * D)) ^ ((3 : ℝ) / 2) =
      (kT / D) ^ ((3 : ℝ) / 2) / (4 * π) ^ ((3 : ℝ) / 2) := by
    rw [show kT / (4 * π * D) = (kT / D) / (4 * π) by field_simp,
      Real.div_rpow (by positivity) (by positivity)]
  rw [hk, Stoodfast.Physics.StatMech.FermiGas.rpow_three_halves (by positivity : (0 : ℝ) ≤ 4 * π),
    Stoodfast.Physics.StatMech.FermiGas.rpow_three_halves pi_pos.le]
  have hs : Real.sqrt (4 * π) = 2 * Real.sqrt π := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  have hsp2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp
  rw [hsp2]
  ring

/-- **Bloch `T^{3/2}` law from the ℝ³ integral.** `g μ_B` times the magnon density
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D k²/k_BT} − 1)` is the vendored zero-field deficit
`g μ_B ζ(3/2) (k_BT/(4πD))^{3/2}` (MR-09.10). -/
theorem bloch_deficit_of_integral {g e hbar m_e k_B T D : ℝ} (hD : 0 < D) (hk : 0 < k_B)
    (hT : 0 < T) :
    g * (e * hbar / (2 * m_e)) * (1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D (k_B * T) k) =
      g * e * hbar / (2 * m_e) * (riemannZeta (3 / 2)).re *
        (k_B * T / (4 * π * D)) ^ ((3 : ℝ) / 2) := by
  rw [integral_blochIntegrand_eq_magnonDensity hD (by positivity),
    ← Stoodfast.Materials.BlochSpinWave.deficit_zero_field]
  have h := Stoodfast.Materials.BlochSpinWave.deficit_eq (g := g) (e := e) (hbar := hbar)
    (m_e := m_e) (B := 0) hD hk hT (by simp)
  simpa using h

end MR09Restore

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-09.15–MR-09.17 · Spherical reduction: `C = π^{3/2} ζ(3/2)`

The radial-integration formula `∫_{ℝ³} f(‖q‖) dq = 3 · vol(B₁) · ∫₀^∞ y² f(y) dy` (Mathlib's
`integral_fun_norm_addHaar`, with `vol(B₁) = 4π/3`) turns Bloch's integral over `ℝ³` into the
radial form evaluated in the vendored `Stoodfast.Materials.BlochSpinWave.magnonDensity_eq`
(MR-09.9). This connects MR-09.6–MR-09.8 to MR-09.9–MR-09.10: the magnon density per volume
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{Dk²/kT} − 1)` equals the vendored radial `magnonDensity D kT 0` and is
`ζ(3/2) (kT/(4πD))^{3/2}`, and Bloch's constant is `C = π^{3/2} ζ(3/2)`. -/

section BlochConstant

open Real

/-- **Spherical reduction (MR-09.15).** The magnon density per volume
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D‖k‖²/kT} − 1)` equals the vendored radial form `magnonDensity D kT 0`
(for all real `D`, `kT`: both sides are Bochner integrals, `0` when not integrable). -/
theorem bloch_integral_eq_magnonDensity (D kT : ℝ) :
    1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D kT k =
      Stoodfast.Materials.BlochSpinWave.magnonDensity D kT 0 := by
  have hrad : ∀ k : EuclideanSpace ℝ (Fin 3), blochIntegrand D kT k =
      (fun y : ℝ => 1 / (Real.exp (D * y ^ 2 / kT) - 1)) ‖k‖ := fun _ => rfl
  simp_rw [hrad]
  rw [integral_fun_norm_addHaar volume (fun y : ℝ => 1 / (Real.exp (D * y ^ 2 / kT) - 1)),
    finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
    Stoodfast.Materials.BlochSpinWave.magnonDensity]
  have hI : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (1 / (Real.exp (D * y ^ 2 / kT) - 1)) =
      ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (Real.exp ((D * y ^ 2 + 0) / kT) - 1) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [smul_eq_mul, add_zero]
    norm_num
    ring
  rw [hI]
  generalize (∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (Real.exp ((D * y ^ 2 + 0) / kT) - 1)) = J
  have hπ : (0 : ℝ) < π := Real.pi_pos
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [nsmul_eq_mul, smul_eq_mul, one_pow, one_mul]
  field_simp
  ring

/-- **Bloch density (MR-09.16).** For `D, kT > 0`,
`(2π)⁻³ ∫_{ℝ³} d³k/(e^{D‖k‖²/kT} − 1) = ζ(3/2) (kT/(4πD))^{3/2}`. -/
theorem bloch_magnonDensity_zeta {D kT : ℝ} (hD : 0 < D) (hT : 0 < kT) :
    1 / (2 * π) ^ 3 * ∫ k, blochIntegrand D kT k =
      (riemannZeta (3 / 2)).re * (kT / (4 * π * D)) ^ ((3 : ℝ) / 2) := by
  rw [bloch_integral_eq_magnonDensity D kT,
    Stoodfast.Materials.BlochSpinWave.magnonDensity_eq hD hT le_rfl,
    Stoodfast.Materials.BlochSpinWave.polylog]
  simp only [zero_div, neg_zero, Real.exp_zero, one_pow]
  rw [Stoodfast.Materials.BlochSpinWave.tsum_eq_zeta_three_halves]
  ring

end BlochConstant

end Coelestis.MaterialsResponse
