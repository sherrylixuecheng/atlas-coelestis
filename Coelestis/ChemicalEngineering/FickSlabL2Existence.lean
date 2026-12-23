import Mathlib
import PDE.Parabolic.Heat.Spectral.L2Cauchy
import PDE.Analysis.MeasureTheory.LpNorm
import CoelestisShared.IntervalRescale

/-!
# Fick's second law on a slab: existence for square-integrable initial data (CE-06 extension)

Theory: Fick's second law `∂ₜc = D ∂ₓ²c` on the slab `0 ≤ x ≤ L`, with the faces held at
constant concentrations `c(t, 0) = c_left`, `c(t, L) = c_right` for `t > 0`, and an initial
profile `c_init` that is only square integrable. There is a classical solution for `t > 0`
that attains `c_init` in the `L²(0, L)` sense as `t → 0⁺`.

Setting and assumptions: one spatial dimension, one species. Slab thickness `L > 0` and
constant diffusivity `D > 0` are explicit hypotheses; the wall concentrations are arbitrary
reals. The initial profile satisfies `MemLp c_init 2 (volume.restrict (Ioc 0 L))`; no
continuity, no endpoint values and no compatibility with the wall concentrations are assumed
(for example a constant `c_init` different from the wall values, the classical desorption or
absorption problem, is allowed).

Version: the regularity notion is that of the vendored PDEAtlas theorem. On `t > 0` the
solution `c` is jointly continuous, differentiable in `x` twice and in `t` once at every point,
`c_x`, `c_xx`, `c_t` are jointly continuous, and `c_t = D c_xx` holds at every `x` (the formula
extends to all real `x`; the physical slab is `[0, L]`). The face values hold for every
`t > 0`. The initial condition holds only as `∫₀ᴸ (c(t, x) - c_init(x))² dx → 0` as
`t → 0⁺`; no pointwise value at `t = 0` is claimed.

Proof sketch: subtract the steady linear profile `c_left + (c_right - c_left) x / L` (CE-06.5)
and rescale `y = x / L`. The data `g(y) = c_init(L y) - (c_left + (c_right - c_left) y)` lie in
`L²(0, 1)`. The vendored theorem `HeatEquation.exists_classical_intervalHeatSolution_of_memLp`
(`PDE.Parabolic.Heat.Spectral.L2Cauchy`) gives a classical solution `u` of `u_s = u_yy` with
zero ends and an `L²` trajectory tending to `g`. Then
`c(t, x) = c_left + (c_right - c_left) x / L + u(D t / L², x / L)`. The `L²` norm square is the
integral of the square (upstream `MeasureTheory.Lp.norm_sq_eq_integral_sq`), and `x = L y`
turns the unit-interval `L²` error into the slab one.

Not covered: uniqueness (no upstream result; DD-27 proves it only for `C²` compatible data and
solutions continuous up to `t = 0`), pointwise or uniform attainment of the initial data,
time-dependent face values, flux (Neumann) faces, concentration-dependent `D`, sources.

Catalogue id: CE-28 (derived entry depending on CE-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter
open scoped Topology NNReal

/-- `L²` attainment on the unit interval, as an integral of the squared error along real
times `s → 0⁺`. -/
private lemma unit_L2_attain {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (u : ℝ → ℝ → ℝ) (U : ℝ≥0 → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hU : ∀ t : ℝ≥0, 0 < (t : ℝ) → U t =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] u t)
    (hlim : Tendsto U (𝓝 (0 : ℝ≥0)) (𝓝 (hg.toLp g))) :
    Tendsto (fun s : ℝ => ∫ y in (0 : ℝ)..1, (u s y - g y) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hnn : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := continuous_real_toNNReal.tendsto (0 : ℝ)
    rw [Real.toNNReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hT := (tendsto_iff_norm_sub_tendsto_zero.mp (hlim.comp hnn)).pow 2
  rw [zero_pow two_ne_zero] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hs' : ((s.toNNReal : ℝ)) = s := Real.coe_toNNReal s hs0.le
  show ‖U s.toNNReal - hg.toLp g‖ ^ 2 = ∫ y in (0 : ℝ)..1, (u s y - g y) ^ 2
  rw [Lp.norm_sq_eq_integral_sq, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (U s.toNNReal) (hg.toLp g),
    hU s.toNNReal (by rw [hs']; exact hs0), hg.coeFn_toLp] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, hs']

/-- **Existence for `L²` initial data.** On the slab `[0, L]` with `L > 0`, constant
diffusivity `D > 0`, constant face concentrations `cLeft`, `cRight` and a square-integrable
initial profile `cInit`, Fick's second law `c_t = D c_xx` has a solution that is classical for
`t > 0` (jointly continuous with jointly continuous `c_x`, `c_xx`, `c_t`), takes the face values
for every `t > 0`, and tends to `cInit` in `L²(0, L)` as `t → 0⁺`. -/
theorem fick_slab_exists_of_memLp {L D : ℝ} (hL : 0 < L) (hD : 0 < D) (cLeft cRight : ℝ)
    (cInit : ℝ → ℝ) (hInit : MemLp cInit 2 (volume.restrict (Ioc 0 L))) :
    ∃ c : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) {p | 0 < p.1} ∧
      (∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (c t) x ∧ DifferentiableAt ℝ (deriv (c t)) x ∧
        DifferentiableAt ℝ (fun s => c s x) t) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (c p.1) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (c p.1)) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => c s p.2) p.1) {p | 0 < p.1} ∧
      (∀ t, 0 < t → ∀ x, deriv (fun s => c s x) t = D * deriv (deriv (c t)) x) ∧
      (∀ t, 0 < t → c t 0 = cLeft ∧ c t L = cRight) ∧
      Tendsto (fun t => ∫ x in (0 : ℝ)..L, (c t x - cInit x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  -- Unit-interval data: rescaled initial profile minus the steady linear profile.
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ,
      g = fun y => cInit (L * y) - (cLeft + (cRight - cLeft) * y) := ⟨_, rfl⟩
  have hcont : ContinuousOn (fun y : ℝ => cLeft + (cRight - cLeft) * y) (Icc 0 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [hgdef]
    exact (CoelestisShared.IntervalRescale.memLp_rescale hL hInit).sub
      (PDE.Analysis.Fourier.SineSeries.memLp_interval_of_continuousOn hcont 2)
  obtain ⟨u, U, _hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, _hu9, hu10, _hu11, hu12⟩ :=
    HeatEquation.exists_classical_intervalHeatSolution_of_memLp g hg
  have hσ : 0 < D / L ^ 2 := div_pos hD (pow_pos hL 2)
  have hφ : Continuous (fun p : ℝ × ℝ => (D / L ^ 2 * p.1, p.2 / L)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const L)
  have hmaps : MapsTo (fun p : ℝ × ℝ => (D / L ^ 2 * p.1, p.2 / L))
      {p : ℝ × ℝ | 0 < p.1} {p : ℝ × ℝ | 0 < p.1} :=
    fun p hp => (show 0 < D / L ^ 2 * p.1 from mul_pos hσ hp)
  -- Upstream derivatives in `HasDerivAt` form.
  have hdu : ∀ s, 0 < s → ∀ y, HasDerivAt (u s) (deriv (u s) y) y := fun s hs y =>
    (hu3 s hs y).1.differentiableAt.hasDerivAt
  have hdu2 : ∀ s, 0 < s → ∀ y, HasDerivAt (deriv (u s)) (deriv (deriv (u s)) y) y :=
    fun s hs y => (hu3 s hs y).2.1.differentiableAt.hasDerivAt
  have hdut : ∀ s, 0 < s → ∀ y,
      HasDerivAt (fun r => u r y) (deriv (fun r => u r y) s) s := fun s hs y =>
    (hu3 s hs y).2.2.differentiableAt.hasDerivAt
  -- Derivatives of `c(t, x) = cLeft + (cRight - cLeft) x / L + u(D t / L², x / L)`.
  have hX : ∀ t, 0 < t → ∀ x, HasDerivAt
      (fun y => cLeft + (cRight - cLeft) * y / L + u (D / L ^ 2 * t) (y / L))
      ((cRight - cLeft) / L + deriv (u (D / L ^ 2 * t)) (x / L) * (1 / L)) x := by
    intro t ht x
    have hA : HasDerivAt (fun y : ℝ => cLeft + (cRight - cLeft) * y / L)
        ((cRight - cLeft) / L) x :=
      ((((hasDerivAt_id x).const_mul (cRight - cLeft)).div_const L).const_add cLeft).congr_deriv
        (by ring)
    exact hA.add ((hdu _ (mul_pos hσ ht) (x / L)).comp x ((hasDerivAt_id x).div_const L))
  have hDX : ∀ t, 0 < t →
      deriv (fun y => cLeft + (cRight - cLeft) * y / L + u (D / L ^ 2 * t) (y / L)) =
        fun x => (cRight - cLeft) / L + deriv (u (D / L ^ 2 * t)) (x / L) * (1 / L) :=
    fun t ht => funext fun x => (hX t ht x).deriv
  have hXX : ∀ t, 0 < t → ∀ x, HasDerivAt
      (deriv (fun y => cLeft + (cRight - cLeft) * y / L + u (D / L ^ 2 * t) (y / L)))
      (deriv (deriv (u (D / L ^ 2 * t))) (x / L) * (1 / L) * (1 / L)) x := by
    intro t ht x
    rw [hDX t ht]
    exact ((((hdu2 _ (mul_pos hσ ht) (x / L)).comp x
      ((hasDerivAt_id x).div_const L)).mul_const (1 / L)).const_add ((cRight - cLeft) / L))
  have hTd : ∀ t, 0 < t → ∀ x, HasDerivAt
      (fun s => cLeft + (cRight - cLeft) * x / L + u (D / L ^ 2 * s) (x / L))
      (deriv (fun r => u r (x / L)) (D / L ^ 2 * t) * (D / L ^ 2)) t := by
    intro t ht x
    have h := (hdut _ (mul_pos hσ ht) (x / L)).comp t ((hasDerivAt_id t).const_mul (D / L ^ 2))
    exact (h.const_add (cLeft + (cRight - cLeft) * x / L)).congr_deriv (by ring)
  refine ⟨fun t x => cLeft + (cRight - cLeft) * x / L + u (D / L ^ 2 * t) (x / L),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- joint continuity
    have hA : Continuous (fun p : ℝ × ℝ => cLeft + (cRight - cLeft) * p.2 / L) :=
      continuous_const.add ((continuous_const.mul continuous_snd).div_const L)
    exact hA.continuousOn.add (hu2.comp hφ.continuousOn hmaps)
  · -- pointwise differentiability
    intro t ht x
    exact ⟨(hX t ht x).differentiableAt, (hXX t ht x).differentiableAt,
      (hTd t ht x).differentiableAt⟩
  · -- continuity of `c_x`
    have h := (continuousOn_const (c := (cRight - cLeft) / L)).add
      ((hu4.comp hφ.continuousOn hmaps).mul (continuousOn_const (c := 1 / L)))
    refine h.congr (fun p hp => ?_)
    exact (hX p.1 hp p.2).deriv
  · -- continuity of `c_xx`
    have h := ((hu5.comp hφ.continuousOn hmaps).mul (continuousOn_const (c := 1 / L))).mul
      (continuousOn_const (c := 1 / L))
    refine h.congr (fun p hp => ?_)
    exact (hXX p.1 hp p.2).deriv
  · -- continuity of `c_t`
    have h := (hu6.comp hφ.continuousOn hmaps).mul (continuousOn_const (c := D / L ^ 2))
    refine h.congr (fun p hp => ?_)
    exact (hTd p.1 hp p.2).deriv
  · -- Fick's second law
    intro t ht x
    show deriv (fun s => cLeft + (cRight - cLeft) * x / L + u (D / L ^ 2 * s) (x / L)) t =
      D * deriv (deriv (fun y => cLeft + (cRight - cLeft) * y / L + u (D / L ^ 2 * t) (y / L))) x
    rw [(hTd t ht x).deriv, (hXX t ht x).deriv, hu7 _ (mul_pos hσ ht) (x / L)]
    ring
  · -- face values
    intro t ht
    have hs := mul_pos hσ ht
    refine ⟨?_, ?_⟩
    · show cLeft + (cRight - cLeft) * 0 / L + u (D / L ^ 2 * t) (0 / L) = cLeft
      rw [zero_div, (hu8 _ hs).1]
      ring
    · show cLeft + (cRight - cLeft) * L / L + u (D / L ^ 2 * t) (L / L) = cRight
      rw [div_self hL.ne', (hu8 _ hs).2, mul_div_cancel_right₀ _ hL.ne']
      ring
  · -- `L²` attainment of the initial profile
    have hσt : Tendsto (fun t : ℝ => D / L ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall
        (fun t (ht : t ∈ Ioi (0 : ℝ)) => (mul_pos hσ ht : D / L ^ 2 * t ∈ Ioi 0))⟩
      have h : Tendsto (fun t : ℝ => D / L ^ 2 * t) (𝓝 0) (𝓝 (D / L ^ 2 * 0)) :=
        (continuous_id.const_mul (D / L ^ 2)).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h := ((unit_L2_attain hg u U hu10 hu12).comp hσt).const_mul L
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    show L * ∫ y in (0 : ℝ)..1, (u (D / L ^ 2 * t) y - g y) ^ 2 =
      ∫ x in (0 : ℝ)..L,
        (cLeft + (cRight - cLeft) * x / L + u (D / L ^ 2 * t) (x / L) - cInit x) ^ 2
    rw [CoelestisShared.IntervalRescale.integral_rescale hL]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hy : L * y / L = y := by
      rw [mul_comm, mul_div_cancel_right₀ _ hL.ne']
    have hA : (cRight - cLeft) * (L * y) / L = (cRight - cLeft) * y := by
      rw [show (cRight - cLeft) * (L * y) = (cRight - cLeft) * y * L by ring,
        mul_div_cancel_right₀ _ hL.ne']
    simp only [hgdef, hy, hA]
    ring

end Coelestis.ChemicalEngineering
