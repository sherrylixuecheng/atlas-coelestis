import Mathlib
import Coelestis.QuantumFoundations.ParticleInBox
import PDE.Analysis.Fourier.SineSeries.IntervalRestriction
import PDE.Analysis.MeasureTheory.LpNorm
import CoelestisShared.IntervalRescale

/-!
# Particle in a box: completeness of the eigenfunctions in `L²(0, L)` (QM-28 extension)

Theory: the stationary states `ψ_n(x) = √(2/L) sin(nπx/L)`, `n = 1, 2, …`, of a particle in a
box of length `L` (QM-28, `boxState`) form a complete orthonormal family of `L²(0, L)`: every
square-integrable wavefunction `f` is the `L²` limit of its eigenfunction expansion
`∑ₙ cₙ ψ_n` with `cₙ = ∫₀ᴸ f ψ_n`. Equivalently, a square-integrable `f` orthogonal to every
`ψ_n` vanishes almost everywhere, so there is no eigenvector of the box Hamiltonian outside the
closed span of the `ψ_n`.

Setting and assumptions: one dimension; box length `L > 0` is an explicit hypothesis. The
wavefunction is real-valued (the `ψ_n` are real, so a complex wavefunction is handled by its
real and imaginary parts separately) and lies in `L²` of Lebesgue measure on `(0, L]`
(`MemLp f 2 (volume.restrict (Ioc 0 L))`). Convergence is in the `L²(0, L)` norm, stated as
`∫₀ᴸ (f - ∑_{n<N} c_{n+1} ψ_{n+1})² → 0`; no pointwise convergence is claimed.

Version: completeness of the Dirichlet sine family on a finite interval, from Fourier
completeness on the circle.

* `boxState_complete`: the expansion converges to `f` in `L²(0, L)`.
* `boxState_orthogonal_eq_zero`: if `∫₀ᴸ f ψ_n = 0` for every `n ≥ 1`, then `f = 0` a.e. on
  `(0, L]`.

Proof sketch: the vendored PDEAtlas theorem
`PDE.Analysis.Fourier.SineSeries.hasSum_intervalCoefficient_sineL2Mode` reconstructs the odd
extension of `L²(0, 1)` data from its sine coefficients in circle `L²`. The bounded restriction
`circleIntervalRestriction` followed by the real part brings the sum back to `L²(0, 1)`, where
`circleIntervalRestriction_oddIntervalL2` identifies the limit with the data. The `L²` norm
square is the integral of the square (upstream `MeasureTheory.Lp.norm_sq_eq_integral_sq`),
and the rescaling `x = L y` turns the unit-interval sine coefficients `2 ∫₀¹ g sin((n+1)πy)`
into `cₙ₊₁ ψₙ₊₁`.

Not covered: self-adjointness of the Dirichlet Laplacian and the statement that every
`L²` eigenfunction of it is a multiple of some `ψ_n` (only the closed-span statement above),
Parseval's identity `∫ f² = ∑ cₙ²`, pointwise or uniform convergence, complex wavefunctions as
such, higher dimensions.

Catalogue id: QM-32 (derived entry depending on QM-28). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open MeasureTheory Set Filter PDE.Analysis.Fourier.SineSeries PDE.Representations
open scoped Topology

/-- Expansion coefficient `cₙ = ⟨ψ_n, f⟩ = ∫₀ᴸ f(x) ψ_n(x) dx` of a real wavefunction `f`. -/
noncomputable def boxCoefficient (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, f x * boxState L n x

/-! ### Rescaling -/

/-! ### Completeness on the unit interval (upstream) -/

/-- Restriction of circle `L²` to `(0, 1]` followed by the real part. -/
private noncomputable def circleToInterval :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
  (Complex.reCLM.compLpL 2 (volume.restrict (Ioc (0 : ℝ) 1))).comp circleIntervalRestriction

private lemma circleToInterval_odd {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    circleToInterval (oddIntervalL2 g hg) = hg.toLp g := by
  change Complex.reCLM.compLpL 2 (volume.restrict (Ioc (0 : ℝ) 1))
    (circleIntervalRestriction (oddIntervalL2 g hg)) = hg.toLp g
  rw [circleIntervalRestriction_oddIntervalL2]
  apply Lp.ext
  have hg' : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := hg.ofReal
  filter_upwards [Complex.reCLM.coeFn_compLpL (hg'.toLp _), hg'.coeFn_toLp,
    hg.coeFn_toLp] with x hx hcx hgx
  rw [hx, hcx, hgx]
  rfl

private lemma circleToInterval_toLp (F : C(AddCircle (2 : ℝ), ℂ)) :
    circleToInterval (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ F)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun y => (F (y : AddCircle (2 : ℝ))).re := by
  have hc := ae_interval_coe_of_ae_circle
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := (2 : ℝ))) F)
  filter_upwards [Complex.reCLM.coeFn_compLpL
      (circleIntervalRestriction
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ F)),
    circleIntervalRestriction_coe
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ F), hc]
    with y hx hr hcy
  change (Complex.reCLM.compLpL 2 (volume.restrict (Ioc (0 : ℝ) 1))
    (circleIntervalRestriction
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ F))) y = _
  rw [hx, hr, hcy]
  rfl

/-- On `(0, 1)` the sine expansion with coefficients `2 ∫₀¹ g sin((n+1)πy)` converges to
`g` in `L²`. -/
private lemma unit_sine_tendsto (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    Tendsto (fun N : ℕ => ∫ y in (0 : ℝ)..1,
      (g y - ∑ n ∈ Finset.range N, intervalCoefficient g n * intervalDirichletSineMode n y) ^ 2)
      atTop (𝓝 0) := by
  have hS := (hasSum_intervalCoefficient_sineL2Mode hg).mapL circleToInterval
  rw [circleToInterval_odd hg] at hS
  have hT := (tendsto_iff_norm_sub_tendsto_zero.mp hS.tendsto_sum_nat).pow 2
  rw [zero_pow two_ne_zero] at hT
  refine hT.congr fun N => ?_
  show ‖∑ i ∈ Finset.range N,
      circleToInterval ((intervalCoefficient g i : ℂ) • sineL2Mode i) - hg.toLp g‖ ^ 2 = _
  have hsum : ∑ i ∈ Finset.range N,
      circleToInterval ((intervalCoefficient g i : ℂ) • sineL2Mode i) =
      circleToInterval (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ
        (∑ i ∈ Finset.range N, (intervalCoefficient g i : ℂ) • sineCircleMode i)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg circleToInterval
      (map_smul (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ)
        (intervalCoefficient g i : ℂ) (sineCircleMode i)).symm
  rw [hsum, Lp.norm_sq_eq_integral_sq, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
      (circleToInterval (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := (2 : ℝ))) ℂ
        (∑ i ∈ Finset.range N, (intervalCoefficient g i : ℂ) • sineCircleMode i)))
      (hg.toLp g),
    circleToInterval_toLp
      (∑ i ∈ Finset.range N, (intervalCoefficient g i : ℂ) • sineCircleMode i),
    hg.coeFn_toLp] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]
  have hF : ((∑ i ∈ Finset.range N, (intervalCoefficient g i : ℂ) • sineCircleMode i)
      (y : AddCircle (2 : ℝ))).re =
      ∑ n ∈ Finset.range N, intervalCoefficient g n * intervalDirichletSineMode n y := by
    simp [sineCircleMode_coe, Complex.re_sum]
  rw [hF]
  ring

/-! ### Rescaling to the box `(0, L)` -/

/-- One term of the box expansion at `x = L y` is one term of the unit-interval expansion. -/
private lemma box_term {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    boxCoefficient L f (n + 1) * boxState L (n + 1) (L * y) =
      intervalCoefficient (fun z => f (L * z)) n * intervalDirichletSineMode n y := by
  have hmode : ∀ z, boxState L (n + 1) (L * z) = √(2 / L) * intervalDirichletSineMode n z := by
    intro z
    have harg : ((n + 1 : ℕ) : ℝ) * Real.pi * (L * z) / L =
        ((n.succ : ℕ) : ℝ) * Real.pi * z := by
      rw [show ((n + 1 : ℕ) : ℝ) * Real.pi * (L * z) = ((n.succ : ℕ) : ℝ) * Real.pi * z * L by
        push_cast; ring, mul_div_cancel_right₀ _ hL.ne']
    rw [boxState, harg]
    rfl
  have hcoef : boxCoefficient L f (n + 1) =
      L * √(2 / L) * (intervalCoefficient (fun z => f (L * z)) n / 2) := by
    rw [boxCoefficient, CoelestisShared.IntervalRescale.integral_rescale hL]
    have hc : ∀ z, f (L * z) * boxState L (n + 1) (L * z) =
        √(2 / L) * (f (L * z) * intervalDirichletSineMode n z) := by
      intro z
      rw [hmode]
      ring
    simp only [hc, intervalIntegral.integral_const_mul, intervalCoefficient]
    ring
  have hs : √(2 / L) * √(2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have h2 : L * (2 / L) = 2 := by field_simp
  rw [hcoef, hmode]
  calc L * √(2 / L) * (intervalCoefficient (fun z => f (L * z)) n / 2) *
        (√(2 / L) * intervalDirichletSineMode n y)
      = L * (√(2 / L) * √(2 / L)) * intervalCoefficient (fun z => f (L * z)) n *
          intervalDirichletSineMode n y / 2 := by ring
    _ = intervalCoefficient (fun z => f (L * z)) n * intervalDirichletSineMode n y := by
        rw [hs, h2]
        ring

/-- **Completeness.** For a box of length `L > 0` and a real wavefunction `f ∈ L²(0, L)`, the
eigenfunction expansion `∑_{n ≥ 1} cₙ ψ_n` with `cₙ = ∫₀ᴸ f ψ_n` converges to `f` in
`L²(0, L)`. -/
theorem boxState_complete {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..L,
      (f x - ∑ n ∈ Finset.range N, boxCoefficient L f (n + 1) * boxState L (n + 1) x) ^ 2)
      atTop (𝓝 0) := by
  have h := (unit_sine_tendsto _ (CoelestisShared.IntervalRescale.memLp_rescale hL hf)).const_mul L
  rw [mul_zero] at h
  refine h.congr fun N => ?_
  rw [CoelestisShared.IntervalRescale.integral_rescale hL]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [box_term hL f]

/-- **No other directions.** A wavefunction `f ∈ L²(0, L)` orthogonal to every box eigenfunction
`ψ_n`, `n ≥ 1`, vanishes almost everywhere on `(0, L]`. -/
theorem boxState_orthogonal_eq_zero {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (hOrth : ∀ n : ℕ, 1 ≤ n → ∫ x in (0 : ℝ)..L, f x * boxState L n x = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
  have hcoef : ∀ n : ℕ, boxCoefficient L f (n + 1) = 0 := fun n => hOrth (n + 1) (by omega)
  have hconst : ∀ N : ℕ, (∫ x in (0 : ℝ)..L,
      (f x - ∑ n ∈ Finset.range N, boxCoefficient L f (n + 1) * boxState L (n + 1) x) ^ 2) =
      ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    intro N
    simp only [hcoef, zero_mul, Finset.sum_const_zero, sub_zero]
  have hlim : Tendsto (fun _ : ℕ => ∫ x in (0 : ℝ)..L, f x ^ 2) atTop (𝓝 0) :=
    (boxState_complete hL f hf).congr hconst
  have hI : ∫ x in (0 : ℝ)..L, f x ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [intervalIntegral.integral_of_le hL.le] at hI
  have hsq : (fun x => f x ^ 2) =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf.integrable_sq).mp hI
  filter_upwards [hsq] with x hx
  simpa using hx

end Coelestis.QuantumFoundations
