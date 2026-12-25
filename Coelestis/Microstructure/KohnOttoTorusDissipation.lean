import Coelestis.Microstructure.KohnOttoTorusGradientFlow

/-!
# MK-15 · Energy dissipation of smooth Cahn–Hilliard solutions on the `d`-torus

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure,
energy `E = ∫ (ε²/2 |∇u|² + (1-u²)²/2)` (`chTorusEnergy`) and the negative Sobolev norm
`‖·‖_{Ḣ⁻¹}` (`torusHMinusOneNorm`). A coordinate partial derivative `∂ⱼ f = g` on the torus is
the derivative at `0` of `s ↦ f (y + s eⱼ)` at every point `y` (`TorusPartial`).

A smooth Cahn–Hilliard solution (constant mobility, double well `W(u) = (1-u²)²/2`) is given by
fields `u, w = ∂ₜu`, `γⱼ = ∂ⱼu`, `Hⱼ = ∂ⱼγⱼ`, the chemical potential `μ = -ε² Σⱼ Hⱼ + W'(u)`
with `W'(u) = 2u³ - 2u`, `ζⱼ = ∂ⱼμ`, `Mⱼ = ∂ⱼζⱼ`, and the equation `∂ₜu = Σⱼ Mⱼ = Δμ`.
Regularity assumptions (explicit hypotheses): `u`, `w`, `H` jointly continuous in `(t, y)`;
`γ(t)`, `μ(t)`, `ζ(t)`, `M(t)` continuous in `y`; the pointwise time derivative `∂ₜu = w`.

Results.
* `mFourierCoeff_torusPartial`: `(∂ⱼ f)^_k = 2πi kⱼ f̂_k` (difference quotients, translation
  invariance of Haar measure and dominated convergence).
* `integral_torusPartial_eq_zero`, `torus_integration_by_parts`: `∫ ∂ⱼ f = 0` (the `k = 0`
  coefficient) and `∫ (∂ⱼ f) g = -∫ f ∂ⱼ g`.
* `torusHMinusOneNorm_sq_laplacian`: `‖Σⱼ ∂ⱼ∂ⱼ μ‖²_{Ḣ⁻¹} = ∫ |∇μ|²` (Fourier coefficients and
  Parseval).
* `chTorusEnergy_hasDerivAt_cahnHilliard`: the dissipation identity
  `dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}`, derived: energy differences by integration by parts, differentiation
  under the integral (dominated convergence), `dE/dt = ∫ μ ∂ₜu = -∫ |∇μ|²`.
* `torusHMinusOneNorm_slope_tendsto`: the pointwise time derivative is also the velocity in the
  `Ḣ⁻¹` sense (`‖·‖_{Ḣ⁻¹} ≤ ‖·‖_{L²}`, dominated convergence).
* `chTorus_mean_conserved`: the mean of `u` is conserved.
* `chTorus_coarsening_cahnHilliard`: Kohn–Otto's coarsening bound for smooth Cahn–Hilliard
  solutions with zero initial mean; the only dynamical hypothesis left is differentiability of
  `L(t) = ‖u(t)‖_{Ḣ⁻¹}` on `[0, T]`.

Time domain: the solution hypotheses here quantify over all `t : ℝ`, so these results cover
eternal solutions only (the Cahn–Hilliard equation is not backward-solvable). The headline
finite-time versions, with every hypothesis required on `[0, T]` only and one-sided time
derivatives at the endpoints, are in `KohnOttoTorusFiniteTime`.

Not covered: existence and regularity of Cahn–Hilliard solutions (assumed as hypotheses);
nonzero mean; other potentials and mobilities.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusDissipation :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusDissipation :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusDissipation :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

omit [Fintype d] in
private theorem continuous_torusProj : Continuous (torusProj (d := d)) := by
  unfold torusProj; fun_prop

omit [Fintype d] in
private theorem torusProj_add (x y : d → ℝ) : torusProj (x + y) = torusProj x + torusProj y := by
  funext i; simp [torusProj]

omit [Fintype d] in
private theorem torusProj_zero : torusProj (0 : d → ℝ) = 0 := by
  funext i; simp [torusProj]

omit [Fintype d] in
private theorem torusProj_surj : Function.Surjective (torusProj (d := d)) := by
  intro y
  refine ⟨fun i => Classical.choose (QuotientAddGroup.mk_surjective (y i)), ?_⟩
  funext i
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective (y i))

private theorem torus_integrable {E : Type} [NormedAddCommGroup E] {f : UnitAddTorus d → E}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- complexification as a continuous map -/
private def cplx (u : UnitAddTorus d → ℝ) (hu : Continuous u) : C(UnitAddTorus d, ℂ) :=
  ⟨fun y => (u y : ℂ), Complex.continuous_ofReal.comp hu⟩

private theorem parseval_sq (u : UnitAddTorus d → ℝ) (hu : Continuous u) :
    HasSum (fun k => ‖mFourierCoeff (fun y => (u y : ℂ)) k‖ ^ 2) (∫ y, u y ^ 2) := by
  have h := hasSum_sq_mFourierCoeff ((cplx u hu).toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  convert h using 1
  · rfl
  apply integral_congr_ae
  filter_upwards [(cplx u hu).coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)] with y h1
  rw [h1]
  simp [cplx]

private theorem mFourier_add_pt (k : d → ℤ) (a b : UnitAddTorus d) :
    mFourier k (a + b) = mFourier k a * mFourier k b := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem mFourier_neg_neg (k : d → ℤ) (c : UnitAddTorus d) :
    mFourier (-k) (-c) = mFourier k c := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AddCircle.fourier_apply, neg_smul_neg]

private theorem mFourierCoeff_translate (w : UnitAddTorus d → ℝ) (k : d → ℤ) (c : UnitAddTorus d) :
    ∫ y, mFourier (-k) y * (w (y + c) : ℂ) =
      mFourier k c * mFourierCoeff (fun y => (w y : ℂ)) k := by
  have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus d)))
    (fun y => mFourier (-k) (y - c) * (w y : ℂ)) c
  simp only [add_sub_cancel_right] at h
  rw [h, mFourierCoeff, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [sub_eq_add_neg, mFourier_add_pt, mFourier_neg_neg, smul_eq_mul]
  ring

private theorem mFourier_norm_le (k : d → ℤ) (y : UnitAddTorus d) : ‖mFourier k y‖ ≤ 1 := by
  have := (mFourier k).norm_coe_le_norm y
  rwa [mFourier_norm] at this

/-- Differentiation under the integral over the torus for a jointly `C¹` family. -/
private theorem hasDerivAt_torus_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F F' : ℝ → UnitAddTorus d → E) (t : ℝ)
    (hF : Continuous fun p : ℝ × UnitAddTorus d => F p.1 p.2)
    (hF' : Continuous fun p : ℝ × UnitAddTorus d => F' p.1 p.2)
    (hD : ∀ s y, HasDerivAt (fun s => F s y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y, F s y) (∫ y, F' t y) t := by
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ (univ : Set (UnitAddTorus d))) :=
    (isCompact_closedBall t 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  have hsec : ∀ (G : ℝ → UnitAddTorus d → E), (Continuous fun p : ℝ × UnitAddTorus d => G p.1 p.2) →
      ∀ s, Continuous (G s) := fun G hG s => hG.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t 1)
    (bound := fun _ => C) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hsec F hF s).aestronglyMeasurable)
    (torus_integrable (hsec F hF t)) (hsec F' hF' t).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · refine Eventually.of_forall fun y s hs => ?_
    exact hC (s, y) ⟨Metric.ball_subset_closedBall hs, mem_univ _⟩
  · exact Eventually.of_forall fun y s _ => hD s y

omit [Fintype d] in
private theorem section_continuous (G : ℝ → UnitAddTorus d → ℝ)
    (hG : Continuous fun p : ℝ × UnitAddTorus d => G p.1 p.2) (s : ℝ) : Continuous (G s) :=
  hG.comp (continuous_const.prodMk continuous_id)

omit [Fintype d] in
/-- Mean value bound for the time increments of a field with jointly continuous time derivative. -/
private theorem time_increment_bound (u w : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hTime : ∀ s y, HasDerivAt (fun s => u s y) (w s y) s) :
    ∃ C, 0 ≤ C ∧ (∀ y, |w t y| ≤ C) ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ y, |u (t + h) y - u t y| ≤ C * |h| := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X := UnitAddTorus d))).exists_bound_of_continuousOn
    hw.continuousOn
  have hmem : ∀ y, (t, y) ∈ Metric.closedBall t 1 ×ˢ (univ : Set (UnitAddTorus d)) :=
    fun y => ⟨Metric.mem_closedBall_self zero_le_one, mem_univ _⟩
  have hwt : ∀ y, |w t y| ≤ C := fun y => by simpa [Real.norm_eq_abs] using hC (t, y) (hmem y)
  refine ⟨C, (abs_nonneg _).trans (hwt (Classical.arbitrary _)), hwt, fun h hh y => ?_⟩
  have hts : t + h ∈ Metric.closedBall t 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]; exact hh
  have := (convex_closedBall t 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => u s y) (f' := fun s => w s y)
    (fun s _ => (hTime s y).hasDerivWithinAt) (fun s hs => hC (s, y) ⟨hs, mem_univ _⟩)
    (Metric.mem_closedBall_self zero_le_one) hts
  simpa [Real.norm_eq_abs] using this

/-- Derivative at `t` of `s ↦ ∫ (u(s) - u(t)) K(s)`, by dominated convergence of slopes. -/
private theorem hasDerivAt_increment_integral (u w K : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hK : Continuous fun p : ℝ × UnitAddTorus d => K p.1 p.2)
    (hTime : ∀ s y, HasDerivAt (fun s => u s y) (w s y) s) :
    HasDerivAt (fun s => ∫ y, (u s y - u t y) * K s y) (∫ y, w t y * K t y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨C, hC0, -, hC⟩ := time_increment_bound u w t hw hTime
  obtain ⟨D, hD⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X := UnitAddTorus d))).exists_bound_of_continuousOn
    hK.continuousOn
  have e : ∀ h : ℝ, h⁻¹ • ((∫ y, (u (t + h) y - u t y) * K (t + h) y) -
      ∫ y, (u t y - u t y) * K t y) = ∫ y, (h⁻¹ * (u (t + h) y - u t y)) * K (t + h) y := by
    intro h
    simp only [sub_self, zero_mul, integral_zero, sub_zero, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  simp_rw [e]
  have hball : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.closedBall (0 : ℝ) 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * D) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun h => ?_
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_const.mul ((section_continuous u hu _).sub (section_continuous u hu t))).mul
      (section_continuous K hK _)
  · filter_upwards [hball, self_mem_nhdsWithin] with h hh hne
    refine Eventually.of_forall fun y => ?_
    have hh1 : |h| ≤ 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh; exact hh
    have hne' : h ≠ 0 := hne
    have hq : |h⁻¹ * (u (t + h) y - u t y)| ≤ C := by
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hne'), mul_comm]
      exact hC h hh1 y
    have hk : |K (t + h) y| ≤ D := by
      have hts : t + h ∈ Metric.closedBall t 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]; exact hh1
      simpa [Real.norm_eq_abs] using hD (t + h, y) ⟨hts, mem_univ _⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hq hk (abs_nonneg _) hC0
  · refine Eventually.of_forall fun y => ?_
    have h1 := (hTime t y).tendsto_slope_zero
    have hKc : Continuous fun h : ℝ => K (t + h) y :=
      hK.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    have h2 : Tendsto (fun h : ℝ => K (t + h) y) (𝓝[≠] 0) (𝓝 (K t y)) := by
      have := hKc.tendsto 0
      simp only [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := h1.mul h2
    refine h3.congr fun h => ?_
    simp only [smul_eq_mul]

variable [DecidableEq d]

/-- `g` is the partial derivative of `f` along the coordinate direction `j` of the torus. -/
def TorusPartial (f g : UnitAddTorus d → ℝ) (j : d) : Prop :=
  ∀ y, HasDerivAt (fun s : ℝ => f (y + torusProj (Pi.single j s))) (g y) 0

omit [Fintype d] in
private theorem line_add (j : d) (r s : ℝ) :
    torusProj (Pi.single j (r + s) : d → ℝ) = torusProj (Pi.single j r) + torusProj (Pi.single j s) := by
  rw [Pi.single_add, torusProj_add]

omit [Fintype d] in
private theorem line_zero (j : d) (y : UnitAddTorus d) :
    y + torusProj (Pi.single j (0 : ℝ) : d → ℝ) = y := by
  rw [Pi.single_zero, torusProj_zero, add_zero]

omit [Fintype d] in
private theorem torusPartial_sub {f g f' g' : UnitAddTorus d → ℝ} {j : d}
    (hf : TorusPartial f f' j) (hg : TorusPartial g g' j) :
    TorusPartial (fun y => f y - g y) (fun y => f' y - g' y) j := fun y => (hf y).sub (hg y)

omit [Fintype d] in
private theorem torusPartial_add {f g f' g' : UnitAddTorus d → ℝ} {j : d}
    (hf : TorusPartial f f' j) (hg : TorusPartial g g' j) :
    TorusPartial (fun y => f y + g y) (fun y => f' y + g' y) j := fun y => (hf y).add (hg y)

omit [Fintype d] in
private theorem torusPartial_mul {f g f' g' : UnitAddTorus d → ℝ} {j : d}
    (hf : TorusPartial f f' j) (hg : TorusPartial g g' j) :
    TorusPartial (fun y => f y * g y) (fun y => f' y * g y + f y * g' y) j := by
  intro y
  have h := (hf y).mul (hg y)
  rw [line_zero] at h
  exact h

/-- The character along a coordinate line. -/
private theorem mFourier_line (k : d → ℤ) (j : d) (s : ℝ) :
    mFourier k (torusProj (Pi.single j s : d → ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (s : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j]
  · simp only [torusProj, Pi.single_eq_same]
    rw [AddCircle.fourier_coe_apply]; simp
  · intro i _ hi
    simp only [torusProj, Pi.single_eq_of_ne hi]
    simp
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem hasDerivAt_mFourier_line (k : d → ℤ) (j : d) :
    HasDerivAt (fun s : ℝ => mFourier k (torusProj (Pi.single j s : d → ℝ)))
      (2 * Real.pi * Complex.I * (k j : ℂ)) 0 := by
  simp_rw [mFourier_line]
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I * (k j : ℂ))).cexp
  simpa using h2

omit [Fintype d] in
/-- Mean value bound along a coordinate line. -/
private theorem line_lipschitz (f g : UnitAddTorus d → ℝ) (j : d) (hfg : TorusPartial f g j)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (y : UnitAddTorus d) (s : ℝ) :
    ‖f (y + torusProj (Pi.single j s)) - f y‖ ≤ C * ‖s‖ := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => f (y + torusProj (Pi.single j r)))
      (g (y + torusProj (Pi.single j r))) r := by
    intro r
    have h0 := hfg (y + torusProj (Pi.single j r))
    have h0' : HasDerivAt (fun s => f (y + torusProj (Pi.single j r) + torusProj (Pi.single j s)))
        (g (y + torusProj (Pi.single j r))) (r - r) := by rw [sub_self]; exact h0
    have h1 := h0'.comp_sub_const r r
    have e : (fun t => f (y + torusProj (Pi.single j r) + torusProj (Pi.single j (t - r)))) =
        fun t => f (y + torusProj (Pi.single j t)) := by
      funext t; rw [add_assoc, ← line_add]; congr 3; ring_nf
    rw [e] at h1; exact h1
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := 0) (y := s)
    (f := fun r => f (y + torusProj (Pi.single j r)))
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => hC _) convex_univ (mem_univ _) (mem_univ _)
  simpa [torusProj_zero] using this

/-- **Fourier coefficients of a partial derivative**: `(∂ⱼ f)^_k = 2πi kⱼ f̂_k`. -/
theorem mFourierCoeff_torusPartial (f g : UnitAddTorus d → ℝ) (j : d) (hf : Continuous f)
    (hg : Continuous g) (hfg : TorusPartial f g j) (k : d → ℤ) :
    mFourierCoeff (fun y => (g y : ℂ)) k =
      2 * Real.pi * Complex.I * (k j : ℂ) * mFourierCoeff (fun y => (f y : ℂ)) k := by
  set a : ℝ → UnitAddTorus d := fun s => torusProj (Pi.single j s : d → ℝ) with ha
  set c := mFourierCoeff (fun y => (f y : ℂ)) k
  set Q : ℝ → UnitAddTorus d → ℂ :=
    fun s y => mFourier (-k) y * (((f (y + a s) - f y) / s : ℝ) : ℂ) with hQ
  have hfa : ∀ s, Continuous fun y => f (y + a s) := fun s => hf.comp (continuous_id.add continuous_const)
  have hQc : ∀ s, Continuous (Q s) := fun s =>
    (mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp (((hfa s).sub hf).div_const s))
  -- exact formula for the coefficient of the difference quotient
  have hexact : ∀ s, ∫ y, Q s y = ((s : ℂ))⁻¹ * ((mFourier k (a s) - 1) * c) := by
    intro s
    have i1 : Integrable fun y => mFourier (-k) y * (f (y + a s) : ℂ) :=
      torus_integrable ((mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp (hfa s)))
    have i2 : Integrable fun y => mFourier (-k) y * (f y : ℂ) :=
      torus_integrable ((mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp hf))
    have e : (fun y => Q s y) = fun y => ((s : ℂ))⁻¹ *
        (mFourier (-k) y * (f (y + a s) : ℂ) - mFourier (-k) y * (f y : ℂ)) := by
      funext y; simp only [hQ]; push_cast; ring_nf
    rw [e, integral_const_mul, integral_sub i1 i2, mFourierCoeff_translate f k (a s)]
    simp only [mFourierCoeff, smul_eq_mul, c]
    ring_nf
  -- limit of the exact formula
  have hR : Tendsto (fun s : ℝ => ((s : ℂ))⁻¹ * ((mFourier k (a s) - 1) * c)) (𝓝[≠] 0)
      (𝓝 (2 * Real.pi * Complex.I * (k j : ℂ) * c)) := by
    have h := (hasDerivAt_mFourier_line k j).tendsto_slope_zero
    have h0 : mFourier k (torusProj (Pi.single j (0:ℝ) : d → ℝ)) = 1 := by
      rw [mFourier_line]; simp
    simp only [zero_add, h0] at h
    have h' := h.mul_const c
    refine h'.congr fun s => ?_
    simp only [ha, Complex.real_smul, Complex.ofReal_inv]; ring_nf
  -- limit by dominated convergence
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hg.continuousOn
  have hL : Tendsto (fun s => ∫ y, Q s y) (𝓝[≠] 0)
      (𝓝 (∫ y, mFourier (-k) y * (g y : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun s => (hQc s).aestronglyMeasurable) ?_ (integrable_const C) ?_
    · refine Eventually.of_forall fun s => Eventually.of_forall fun y => ?_
      simp only [hQ, norm_mul, Complex.norm_real]
      have h1 := mFourier_norm_le (-k) y
      have h2 : ‖(f (y + a s) - f y) / s‖ ≤ C := by
        by_cases hs : s = 0
        · subst hs; simp only [div_zero, norm_zero]
          exact (norm_nonneg _).trans (hC y (mem_univ _))
        · rw [norm_div]
          rw [div_le_iff₀ (norm_pos_iff.2 hs)]
          exact line_lipschitz f g j hfg (fun y => hC y (mem_univ _)) y s
      calc ‖mFourier (-k) y‖ * ‖(f (y + a s) - f y) / s‖ ≤ 1 * C :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    · refine Eventually.of_forall fun y => ?_
      have h := (hfg y).tendsto_slope_zero
      simp only [zero_add, Pi.single_zero, torusProj_zero, add_zero, smul_eq_mul] at h
      have h2 := ((Complex.continuous_ofReal.tendsto (g y)).comp h).const_mul (mFourier (-k) y)
      refine h2.congr fun s => ?_
      simp only [hQ, ha, Function.comp, div_eq_inv_mul]
  have huniq := tendsto_nhds_unique hL (hR.congr fun s => (hexact s).symm)
  rw [mFourierCoeff]
  simpa only [smul_eq_mul] using huniq

/-- The integral of a coordinate partial derivative over the torus vanishes. -/
theorem integral_torusPartial_eq_zero (f g : UnitAddTorus d → ℝ) (j : d) (hf : Continuous f)
    (hg : Continuous g) (hfg : TorusPartial f g j) : ∫ y, g y = 0 := by
  have h := mFourierCoeff_torusPartial f g j hf hg hfg 0
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul] at h
  have h0 : mFourierCoeff (fun y => (g y : ℂ)) 0 = ((∫ y, g y : ℝ) : ℂ) := by
    rw [mFourierCoeff, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [mFourier_zero]
  rw [h0] at h
  exact_mod_cast h

/-- **Integration by parts on the torus**: `∫ (∂ⱼ f) g = -∫ f (∂ⱼ g)`. -/
theorem torus_integration_by_parts (f f' g g' : UnitAddTorus d → ℝ) (j : d)
    (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g')
    (hff : TorusPartial f f' j) (hgg : TorusPartial g g' j) :
    ∫ y, f' y * g y = -∫ y, f y * g' y := by
  have h := integral_torusPartial_eq_zero (fun y => f y * g y) (fun y => f' y * g y + f y * g' y) j
    (hf.mul hg) ((hf'.mul hg).add (hf.mul hg')) (torusPartial_mul hff hgg)
  rw [integral_add (f := fun y => f' y * g y) (g := fun y => f y * g' y)
    (torus_integrable (hf'.mul hg)) (torus_integrable (hf.mul hg'))] at h
  linarith

/-- `‖Δμ‖²_{Ḣ⁻¹} = ∫ |∇μ|²` on the torus, with `ζ = ∇μ` and `Mⱼ = ∂ⱼ ζⱼ`. -/
theorem torusHMinusOneNorm_sq_laplacian (μ : UnitAddTorus d → ℝ) (ζ M : UnitAddTorus d → d → ℝ)
    (hμ : Continuous μ) (hζ : Continuous ζ) (hM : Continuous M)
    (hGrad : ∀ j, TorusPartial μ (fun y => ζ y j) j)
    (hDiv : ∀ j, TorusPartial (fun y => ζ y j) (fun y => M y j) j) :
    torusHMinusOneNorm (fun y => ∑ j, M y j) ^ 2 = ∫ y, ∑ j, ζ y j ^ 2 := by
  have hζj : ∀ j, Continuous fun y => ζ y j := fun j => (continuous_apply j).comp hζ
  have hMj : ∀ j, Continuous fun y => M y j := fun j => (continuous_apply j).comp hM
  set m : (d → ℤ) → ℂ := fun k => mFourierCoeff (fun y => (μ y : ℂ)) k with hm
  set a : d → (d → ℤ) → ℝ := fun j k => 4 * Real.pi ^ 2 * ((k j : ℝ)) ^ 2 * ‖m k‖ ^ 2 with ha
  have hζk : ∀ j k, mFourierCoeff (fun y => (ζ y j : ℂ)) k =
      2 * Real.pi * Complex.I * (k j : ℂ) * m k :=
    fun j k => mFourierCoeff_torusPartial μ _ j hμ (hζj j) (hGrad j) k
  have hMk : ∀ j k, mFourierCoeff (fun y => (M y j : ℂ)) k =
      ((-(4 * Real.pi ^ 2 * ((k j : ℝ)) ^ 2) : ℝ) : ℂ) * m k := by
    intro j k
    rw [mFourierCoeff_torusPartial _ _ j (hζj j) (hMj j) (hDiv j) k, hζk]
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((k j : ℂ)) ^ 2 * m k) * Complex.I_sq
  have hsum : ∀ k, mFourierCoeff (fun y => ((∑ j, M y j : ℝ) : ℂ)) k =
      ∑ j, mFourierCoeff (fun y => (M y j : ℂ)) k := by
    intro k
    simp only [mFourierCoeff, Complex.ofReal_sum, Finset.smul_sum]
    exact integral_finsetSum _ fun j _ => torus_integrable
      ((mFourier (-k)).continuous.smul (Complex.continuous_ofReal.comp (hMj j)))
  have hQ : ∀ k : d → ℤ, ∑ j, a j k = 4 * Real.pi ^ 2 * (∑ j, ((k j : ℝ)) ^ 2) * ‖m k‖ ^ 2 := by
    intro k; simp only [ha]; rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ k, ‖mFourierCoeff (fun y => ((∑ j, M y j : ℝ) : ℂ)) k‖ ^ 2 /
      (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) = ∑ j, a j k := by
    intro k
    rw [hsum, hQ]
    simp_rw [hMk]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hs : ∑ j, -(4 * Real.pi ^ 2 * ((k j : ℝ)) ^ 2) = -(4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [hs]
    set Q := 4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · field_simp
  have hζsum : ∀ j, HasSum (fun k => a j k) (∫ y, ζ y j ^ 2) := by
    intro j
    convert parseval_sq _ (hζj j) using 1
    funext k
    rw [hζk]
    simp only [ha, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs]
    ring
  have hall := hasSum_sum (s := Finset.univ) fun j _ => hζsum j
  rw [torusHMinusOneNorm, Real.sq_sqrt (tsum_nonneg fun k => by positivity), tsum_congr hterm,
    hall.tsum_eq, integral_finsetSum (f := fun j y => ζ y j ^ 2) _ fun j _ =>
      torus_integrable ((hζj j).pow 2)]

omit [DecidableEq d] in
private theorem one_le_sum_sq_of_ne_zero {k : d → ℤ} (hk : k ≠ 0) : 1 ≤ ∑ j, ((k j : ℝ)) ^ 2 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; exact hk (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k j ^ 2 := by nlinarith [sq_nonneg (k j), Int.one_le_abs hj, sq_abs (k j)]
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))

omit [DecidableEq d] in
/-- `‖f‖_{Ḣ⁻¹} ≤ ‖f‖_{L²}` on the unit torus. -/
theorem torusHMinusOneNorm_le_sqrt_integral_sq (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    torusHMinusOneNorm f ≤ Real.sqrt (∫ y, f y ^ 2) := by
  have hP := parseval_sq f hf
  have hle : ∀ k : d → ℤ, ‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 /
      (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) ≤ ‖mFourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have hq := one_le_sum_sq_of_ne_zero hk
      exact div_le_self (sq_nonneg _) (by nlinarith [Real.pi_gt_three])
  unfold torusHMinusOneNorm
  refine Real.sqrt_le_sqrt ?_
  rw [← hP.tsum_eq]
  exact (Summable.of_nonneg_of_le (fun k => by positivity) hle hP.summable).tsum_le_tsum hle
    hP.summable

omit [DecidableEq d] in
/-- The pointwise time derivative of a jointly `C¹` path is its velocity in the `Ḣ⁻¹` sense. -/
theorem torusHMinusOneNorm_slope_tendsto (u w : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hTime : ∀ s y, HasDerivAt (fun s => u s y) (w s y) s) :
    Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - w t y))
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hwt, hC⟩ := time_increment_bound u w t hw hTime
  have hcont : ∀ h : ℝ, Continuous fun y => (u (t + h) y - u t y) / h - w t y := fun h =>
    (((section_continuous u hu _).sub (section_continuous u hu t)).div_const h).sub
      (section_continuous w hw t)
  have hball : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.closedBall (0 : ℝ) 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
  have hL2 : Tendsto (fun h => ∫ y, ((u (t + h) y - u t y) / h - w t y) ^ 2) (𝓝[≠] 0)
      (𝓝 (∫ _y : UnitAddTorus d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * C) ^ 2) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun h => ((hcont h).pow 2).aestronglyMeasurable
    · filter_upwards [hball, self_mem_nhdsWithin] with h hh hne
      refine Eventually.of_forall fun y => ?_
      have hh1 : |h| ≤ 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh; exact hh
      have hne' : h ≠ 0 := hne
      have hq : |(u (t + h) y - u t y) / h| ≤ C := by
        rw [abs_div, div_le_iff₀ (abs_pos.2 hne')]
        exact hC h hh1 y
      have hd : |(u (t + h) y - u t y) / h - w t y| ≤ 2 * C := by
        have := abs_sub ((u (t + h) y - u t y) / h) (w t y)
        linarith [hwt y]
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    · refine Eventually.of_forall fun y => ?_
      have h1 := (hTime t y).tendsto_slope_zero
      have h2 : Tendsto (fun h : ℝ => ((u (t + h) y - u t y) / h - w t y) ^ 2) (𝓝[≠] 0)
          (𝓝 ((w t y - w t y) ^ 2)) := by
        refine ((h1.sub tendsto_const_nhds).pow 2).congr fun h => ?_
        simp only [smul_eq_mul, div_eq_inv_mul]
      simpa using h2
  simp only [integral_zero] at hL2
  have hsq : Tendsto (fun h => Real.sqrt (∫ y, ((u (t + h) y - u t y) / h - w t y) ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hL2
    simpa only [Function.comp_def, Real.sqrt_zero] using this
  refine squeeze_zero (fun h => by unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _)
    (fun h => torusHMinusOneNorm_le_sqrt_integral_sq _ (hcont h)) hsq

/-- **Energy dissipation identity** for smooth Cahn–Hilliard solutions on the torus:
`dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}`. All-time version (hypotheses for every `t : ℝ`); the finite-time version
is `chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc`. -/
theorem chTorusEnergy_hasDerivAt_cahnHilliard (ε : ℝ) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2)
    (hγ : ∀ t, Continuous (γ t)) (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t))
    (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGradU : ∀ t j, TorusPartial (u t) (fun y => γ t y j) j)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (t : ℝ) :
    HasDerivAt (fun s => chTorusEnergy ε (u s) (γ s)) (-torusHMinusOneNorm (w t) ^ 2) t := by
  have hus := section_continuous u hu
  have hws := section_continuous w hw
  have hHj : ∀ s j, Continuous fun y => H s y j := fun s j =>
    (continuous_apply j).comp (hH.comp (continuous_const.prodMk continuous_id))
  have hγj : ∀ s j, Continuous fun y => γ s y j := fun s j => (continuous_apply j).comp (hγ s)
  have hζj : ∀ j, Continuous fun y => ζ t y j := fun j => (continuous_apply j).comp (hζ t)
  have hMj : ∀ j, Continuous fun y => M t y j := fun j => (continuous_apply j).comp (hM t)
  -- the gradient term
  set G : ℝ → ℝ := fun s => ∫ y, ∑ j, γ s y j ^ 2 with hG
  set K : ℝ → UnitAddTorus d → ℝ := fun s y => ∑ j, (H s y j + H t y j) with hK
  have hKc : Continuous fun p : ℝ × UnitAddTorus d => K p.1 p.2 := by
    simp only [hK]
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp hH).add
      ((continuous_apply j).comp (hH.comp (continuous_const.prodMk continuous_snd)))
  have hGdiff : ∀ s, G s = G t - ∫ y, (u s y - u t y) * K s y := by
    intro s
    have hj : ∀ j, ∫ y, (γ s y j ^ 2 - γ t y j ^ 2) =
        -∫ y, (u s y - u t y) * (H s y j + H t y j) := by
      intro j
      have h := torus_integration_by_parts (fun y => u s y - u t y)
        (fun y => γ s y j - γ t y j) (fun y => γ s y j + γ t y j) (fun y => H s y j + H t y j) j
        ((hus s).sub (hus t)) ((hγj s j).sub (hγj t j)) ((hγj s j).add (hγj t j))
        ((hHj s j).add (hHj t j)) (torusPartial_sub (hGradU s j) (hGradU t j))
        (torusPartial_add (hHess s j) (hHess t j))
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only; ring
    have hI : ∀ (s : ℝ), Integrable fun y => ∑ j, γ s y j ^ 2 := fun s =>
      torus_integrable (continuous_finsetSum _ fun j _ => (hγj s j).pow 2)
    have e1 : G s - G t = ∑ j, ∫ y, (γ s y j ^ 2 - γ t y j ^ 2) := by
      simp only [hG]
      rw [← integral_sub (hI s) (hI t), ← integral_finsetSum (f := fun j y => γ s y j ^ 2 - γ t y j ^ 2)
        _ fun j _ => torus_integrable (((hγj s j).pow 2).sub ((hγj t j).pow 2))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Finset.sum_sub_distrib]
    have e2 : ∫ y, (u s y - u t y) * K s y =
        ∑ j, ∫ y, (u s y - u t y) * (H s y j + H t y j) := by
      simp only [hK, Finset.mul_sum]
      exact integral_finsetSum (f := fun j y => (u s y - u t y) * (H s y j + H t y j)) _ fun j _ =>
        torus_integrable (((hus s).sub (hus t)).mul ((hHj s j).add (hHj t j)))
    have e3 : G s - G t = -∫ y, (u s y - u t y) * K s y := by
      rw [e1, e2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hj j
    linarith
  have hGd : HasDerivAt G (-(∫ y, w t y * K t y)) t := by
    have h := (hasDerivAt_const t (G t)).sub
      (hasDerivAt_increment_integral u w K t hu hw hKc hTime)
    rw [zero_sub] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => hGdiff s)
  -- the potential term
  set P : ℝ → ℝ := fun s => ∫ y, (1 - u s y ^ 2) ^ 2 / 2 with hP
  have hPd : HasDerivAt P (∫ y, (2 * u t y ^ 3 - 2 * u t y) * w t y) t := by
    refine hasDerivAt_torus_integral (fun s y => (1 - u s y ^ 2) ^ 2 / 2)
      (fun s y => (2 * u s y ^ 3 - 2 * u s y) * w s y) t
      (((continuous_const.sub (hu.pow 2)).pow 2).div_const 2)
      (((continuous_const.mul (hu.pow 3)).sub (continuous_const.mul hu)).mul hw) ?_
    intro s y
    have h := ((((hTime s y).pow 2).const_sub 1).pow 2).div_const 2
    refine h.congr_deriv ?_
    norm_num
    ring
  have hEeq : (fun s => chTorusEnergy ε (u s) (γ s)) = fun s => ε ^ 2 / 2 * G s + P s := by
    funext s
    simp only [chTorusEnergy, hG, hP]
    rw [integral_add, integral_const_mul]
    · exact (torus_integrable (continuous_finsetSum _ fun j _ => (hγj s j).pow 2)).const_mul _
    · exact torus_integrable (((continuous_const.sub ((hus s).pow 2)).pow 2).div_const 2)
  rw [hEeq]
  have hd := (hGd.const_mul (ε ^ 2 / 2)).add hPd
  convert hd using 1
  have hKt : ∀ y, K t y = 2 * ∑ j, H t y j := fun y => by
    simp only [hK]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hKt' : Continuous (K t) := section_continuous K hKc t
  have hwμ : ∫ y, w t y * μ t y = ε ^ 2 / 2 * -(∫ y, w t y * K t y) +
      ∫ y, (2 * u t y ^ 3 - 2 * u t y) * w t y := by
    rw [← integral_neg, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hChem, hKt]; ring
    · exact torus_integrable (continuous_const.mul ((hws t).mul hKt').neg)
    · exact torus_integrable
        (((continuous_const.mul ((hus t).pow 3)).sub (continuous_const.mul (hus t))).mul (hws t))
  have hwμ2 : ∫ y, w t y * μ t y = -∫ y, ∑ j, ζ t y j ^ 2 := by
    have e : ∀ y, w t y * μ t y = ∑ j, M t y j * μ t y := fun y => by rw [hCH, Finset.sum_mul]
    simp_rw [e]
    rw [integral_finsetSum (f := fun j y => M t y j * μ t y) _ fun j _ =>
        torus_integrable ((hMj j).mul (hμ t)),
      integral_finsetSum (f := fun j y => ζ t y j ^ 2) _ fun j _ => torus_integrable ((hζj j).pow 2),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [torus_integration_by_parts (fun y => ζ t y j) (fun y => M t y j) (μ t)
      (fun y => ζ t y j) j (hζj j) (hMj j) (hμ t) (hζj j) (hDivMu t j) (hGradMu t j)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  have hnorm : torusHMinusOneNorm (w t) ^ 2 = ∫ y, ∑ j, ζ t y j ^ 2 := by
    have e : w t = fun y => ∑ j, M t y j := funext fun y => hCH t y
    rw [e]
    exact torusHMinusOneNorm_sq_laplacian (μ t) (ζ t) (M t) (hμ t) (hζ t) (hM t) (hGradMu t)
      (hDivMu t)
  rw [hnorm, ← hwμ2, hwμ]

/-- **Mass conservation** for smooth Cahn–Hilliard solutions on the torus. All-time version
(hypotheses for every `t : ℝ`); the finite-time version is `chTorus_mean_conserved_Icc`. -/
theorem chTorus_mean_conserved (u w : ℝ → UnitAddTorus d → ℝ) (ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hζ : ∀ t, Continuous (ζ t)) (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (t : ℝ) :
    ∫ y, u t y = ∫ y, u 0 y := by
  have hd : ∀ s, HasDerivAt (fun s => ∫ y, u s y) 0 s := by
    intro s
    have h := hasDerivAt_torus_integral u w s hu hw hTime
    have h0 : ∫ y, w s y = 0 := by
      simp_rw [hCH s]
      rw [integral_finsetSum (f := fun j y => M s y j) _ fun j _ =>
        torus_integrable ((continuous_apply j).comp (hM s))]
      exact Finset.sum_eq_zero fun j _ => integral_torusPartial_eq_zero _ _ j
        ((continuous_apply j).comp (hζ s)) ((continuous_apply j).comp (hM s)) (hDivMu s j)
    rwa [h0] at h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions** on the `d`-torus: the
dissipation identity, the `Ḣ⁻¹` velocity and conservation of the zero mean are derived from the
equation; differentiability of the `Ḣ⁻¹` length on `[0, T]` is the remaining hypothesis.
All-time version: the solution hypotheses quantify over every `t : ℝ` (eternal solutions); the
headline finite-time version is `chTorus_coarsening_cahnHilliard_Icc`. -/
theorem chTorus_coarsening_cahnHilliard [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ) (l : ℝ → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2)
    (hγ : ∀ t, Continuous (γ t)) (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t))
    (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGrad : ∀ t, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = 0)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hGradU : ∀ t j, TorusPartial (u t) (fun y => γ t y j) j := by
    intro t j y
    obtain ⟨x, rfl⟩ := torusProj_surj y
    have h := hGrad t x (Pi.single j 1)
    have e : (fun s : ℝ => u t (torusProj (x + s • (Pi.single j 1 : d → ℝ)))) =
        fun s => u t (torusProj x + torusProj (Pi.single j s)) := by
      funext s
      have hs : s • (Pi.single j 1 : d → ℝ) = Pi.single j s := by
        funext i; by_cases hij : i = j <;> simp [hij]
      rw [hs, torusProj_add]
    rw [e] at h
    refine h.congr_deriv ?_
    simp [Pi.single_apply]
  have hE := chTorusEnergy_hasDerivAt_cahnHilliard ε u w μ γ H ζ M hu hw hH hγ hμ hζ hM hTime
    hGradU hHess hGradMu hDivMu hChem hCH
  exact chTorus_coarsening_gradientFlow hε hT u w γ (fun t => -torusHMinusOneNorm (w t) ^ 2) l
    (section_continuous u hu) (fun t _ => section_continuous w hw t) (fun t _ => hγ t)
    (fun t _ => hGrad t)
    (fun t _ => (chTorus_mean_conserved u w ζ M hu hw hζ hM hTime hDivMu hCH t).trans hMean)
    (fun t _ => torusHMinusOneNorm_slope_tendsto u w t hu hw hTime)
    (continuous_iff_continuousAt.2 fun t => (hE t).continuousAt) (fun t _ => hE t) hLd
    (fun t _ => rfl) hSmall hLong

end Coelestis.Microstructure
