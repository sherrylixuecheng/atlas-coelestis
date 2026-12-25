import Mathlib
import Coelestis.Microstructure.KohnOttoAveragedCoarsening

/-!
# MK-15 · Kohn–Otto coarsening bound for Cahn–Hilliard on the `d`-torus

Setting: the unit torus `𝕋ᵈ = (ℝ/ℤ)ᵈ` (any finite index type `d`, `d` nonempty) with its
Haar probability measure. A concentration field `u : 𝕋ᵈ → ℝ` is continuous, has mean zero and a
continuous gradient field `γ`: along every line `s ↦ x + s v` of the covering space `ℝᵈ` the
lift of `u` has derivative `∑ⱼ γⱼ vⱼ`. The free energy with interface width `ε > 0` is
`E = ∫ (ε²/2 |γ|² + (1 - u²)²/2)`; the length is the negative Sobolev norm
`L = ‖u‖_{Ḣ⁻¹} = (∑_{k ≠ 0} |û_k|² / (4π²|k|²))^{1/2}` (the `k = 0` term is zero because Lean
divides by zero to zero). The unit torus with width `ε` is Kohn and Otto's box of side `1/ε`
in their units, where their `E` is ours and their `L` is ours divided by `ε`.

Results.
* `chTorus_energy_length_interpolation`: if `E ≤ 1/48` then `ε² ≤ 6936 d³ (E L)²`, i.e.
  `E L ≥ c(d) ε` (Kohn–Otto's interpolation `E·L ≳ 1` in their units, here in any dimension).
* `chTorus_coarsening`: along a trajectory whose energy and length are differentiable with the
  dissipation inequality `(dL/dt)² ≤ -dE/dt` (explicit hypothesis), mean zero and
  `E(0) ≤ 1/48`, the time integral of `E²` obeys `(∫₀ᵀ E²)³ ≥ 3 κ⁴ T / 128` with
  `κ = ε/(84 d²)`, once `T ≥ 128 L(0)³ / (3κ)` (Theorem 1 of Kohn–Otto 2002, constant mobility:
  the time average of `E²` is at least of order `T^{-2/3}`).

Proof sketch. Interpolation: with `w = u/(1+u²)` one has `u w ≥ 1/3 - (1-u²)²` and the
Modica–Mortola bound `ε Σⱼ |∂ⱼ w| ≤ d · (energy density)`. Average `w` over translates by the
box `[-ℓ, ℓ]ᵈ` to get `w_ℓ`. The `L¹` distance `‖w - w_ℓ‖₁ ≤ ℓ Σⱼ ‖∂ⱼ w‖₁` follows from the
fundamental theorem of calculus along segments and translation invariance of Haar measure. The
pairing `∫ u w_ℓ` is bounded with Parseval (Mathlib's `hasSum_prod_mFourierCoeff`) by
`λ/2 L² + d/(8 λ ℓ²)`, using the box multiplier `∏ⱼ sin(2πkⱼℓ)/(2πkⱼℓ)`. Optimising `ℓ, λ`
gives the interpolation. Coarsening: monotonicity of `E` from the dissipation inequality, the
interpolation at every time, a rescaling `t = s/κ`, and the scalar ODE lemma
`kohnOtto_time_integral_sq` of MK-25.

Assumptions as hypotheses: regularity (continuity, gradient field), zero mean, smallness
`E ≤ 1/48`, differentiability of `E(t)` and `L(t)` (two-sided on `[0, T]`, continuity of `E`
on `ℝ`), and the dissipation inequality `(dL/dt)² ≤ -dE/dt`. The specific double well
`(1-u²)²/2` and unit mobility are fixed.

Not covered: well-posedness of the Cahn–Hilliard equation and the derivation of the dissipation
inequality from it (the `Ḣ⁻¹` gradient-flow structure); nonzero mean; general double-well
potentials; degenerate mobility; Kohn–Otto's constants.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set
open scoped ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

/-- Normalised Haar (probability) measure on `ℝ/ℤ`, as in Mathlib's multivariate Fourier file. -/
local instance haarSpace_kohnOttoTorusCoarsening :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusCoarsening :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusCoarsening :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-- The covering map `ℝᵈ → 𝕋ᵈ = (ℝ/ℤ)ᵈ`. -/
def torusProj (x : d → ℝ) : UnitAddTorus d := fun i => (x i : UnitAddCircle)

/-- Cahn–Hilliard free energy on the unit torus with interface width `ε`, double well
`(1 - u²)² / 2`, and gradient field `γ`. -/
def chTorusEnergy (ε : ℝ) (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ) : ℝ :=
  ∫ y, (ε ^ 2 / 2 * ∑ j, γ y j ^ 2 + (1 - u y ^ 2) ^ 2 / 2)

/-- The negative Sobolev (Ḣ⁻¹) norm on the unit torus, via Fourier coefficients. -/
def torusHMinusOneNorm (u : UnitAddTorus d → ℝ) : ℝ :=
  Real.sqrt (∑' k : d → ℤ, ‖mFourierCoeff (fun y => (u y : ℂ)) k‖ ^ 2 /
    (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2))


omit [Fintype d] in
private theorem continuous_torusProj : Continuous (torusProj (d := d)) := by
  unfold torusProj; fun_prop

omit [Fintype d] in
private theorem torusProj_add (x y : d → ℝ) : torusProj (x + y) = torusProj x + torusProj y := by
  funext i; simp [torusProj]

omit [Fintype d] in
private theorem torusProj_surj : Function.Surjective (torusProj (d := d)) := by
  intro y
  refine ⟨fun i => Classical.choose (QuotientAddGroup.mk_surjective (y i)), ?_⟩
  funext i
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective (y i))

omit [Fintype d] in
@[simp] private theorem torusProj_zero : torusProj (0 : d → ℝ) = 0 := by
  funext i; simp [torusProj]

private theorem torus_integrable_of_continuous {f : UnitAddTorus d → ℝ} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Translation estimate on the torus. -/
private theorem torus_translate_L1 (W : UnitAddTorus d → ℝ) (Γ : UnitAddTorus d → d → ℝ)
    (hΓ : Continuous Γ)
    (hLine : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => W (torusProj (x + s • v)))
      (∑ j, Γ (torusProj x) j * v j) 0)
    (h : d → ℝ) :
    ∫ y, |W (y + torusProj h) - W y| ≤ ∑ j, |h j| * ∫ y, |Γ y j| := by
  set g : UnitAddTorus d → ℝ := fun y => ∑ j, |h j| * |Γ y j| with hg_def
  have hgc : Continuous g := by
    simp only [hg_def]; fun_prop
  have hpath : Continuous (fun s : ℝ => torusProj (s • h)) :=
    continuous_torusProj.comp (continuous_id.smul continuous_const)
  -- pointwise bound
  have hpt : ∀ y, |W (y + torusProj h) - W y| ≤
      ∫ s in (0:ℝ)..1, g (y + torusProj (s • h)) := by
    intro y
    obtain ⟨x, rfl⟩ := torusProj_surj y
    set φ : ℝ → ℝ := fun s => W (torusProj (x + s • h)) with hφ
    set D : ℝ → ℝ := fun s => ∑ j, Γ (torusProj x + torusProj (s • h)) j * h j with hD
    have hderiv : ∀ s, HasDerivAt φ (D s) s := by
      intro s
      have h0 := hLine (x + s • h) h
      have h0' : HasDerivAt (fun r => W (torusProj (x + s • h + r • h)))
          (∑ j, Γ (torusProj (x + s • h)) j * h j) (s - s) := by
        rw [sub_self]; exact h0
      have h1 := h0'.comp_sub_const s s
      have e1 : (fun t => W (torusProj (x + s • h + (t - s) • h))) = φ := by
        funext t; simp only [hφ]; congr 2; rw [sub_smul]; abel
      rw [e1] at h1
      have e2 : D s = ∑ j, Γ (torusProj (x + s • h)) j * h j := by
        simp only [hD, torusProj_add]
      rw [e2]; exact h1
    have hDc : Continuous D := by
      simp only [hD]
      have : Continuous (fun s : ℝ => Γ (torusProj x + torusProj (s • h))) :=
        hΓ.comp (continuous_const.add hpath)
      fun_prop
    have hftc : φ 1 - φ 0 = ∫ s in (0:ℝ)..1, D s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hDc.intervalIntegrable 0 1)).symm
    have e3 : W (torusProj x + torusProj h) - W (torusProj x) = φ 1 - φ 0 := by
      simp [hφ, torusProj_add]
    rw [e3, hftc]
    calc |∫ s in (0:ℝ)..1, D s| ≤ ∫ s in (0:ℝ)..1, |D s| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0:ℝ)..1, g (torusProj x + torusProj (s • h)) := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact (hDc.abs).intervalIntegrable 0 1
          · exact (hgc.comp (continuous_const.add hpath)).intervalIntegrable 0 1
          · intro s _
            simp only [hD, hg_def]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, mul_comm]
  -- Fubini
  set F : UnitAddTorus d × ℝ → ℝ := fun p => g (p.1 + torusProj (p.2 • h)) with hF
  have hFc : Continuous F := hgc.comp (continuous_fst.add (hpath.comp continuous_snd))
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hgc.continuousOn
  have hFint : Integrable F ((volume : Measure (UnitAddTorus d)).prod
      (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro p; exact hC _ (mem_univ _)
  have hswap := integral_integral_swap (f := fun y s => F (y, s)) hFint
  have hinner : ∀ s : ℝ, ∫ y, F (y, s) = ∫ y, g y := fun s =>
    integral_add_right_eq_self g (torusProj (s • h))
  calc ∫ y, |W (y + torusProj h) - W y|
      ≤ ∫ y, ∫ s in (0:ℝ)..1, g (y + torusProj (s • h)) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _)
        · have := hFint.integral_prod_left
          refine this.congr (Filter.Eventually.of_forall fun y => ?_)
          simp only [hF]
          rw [intervalIntegral.integral_of_le zero_le_one]
        · exact Filter.Eventually.of_forall hpt
    _ = ∫ y, ∫ s in Ioc (0:ℝ) 1, F (y, s) := by
        congr 1; funext y; rw [intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ s in Ioc (0:ℝ) 1, ∫ y, F (y, s) := hswap
    _ = ∫ s in Ioc (0:ℝ) 1, ∫ y, g y := by simp_rw [hinner]
    _ = ∫ y, g y := by simp
    _ = ∑ j, |h j| * ∫ y, |Γ y j| := by
        simp only [hg_def]
        rw [integral_finsetSum]
        · simp_rw [integral_const_mul]
        · intro j _
          exact (torus_integrable_of_continuous ((continuous_apply j).comp hΓ).abs).const_mul _

/-- complexification as a continuous map -/
private def cplx (u : UnitAddTorus d → ℝ) (hu : Continuous u) : C(UnitAddTorus d, ℂ) :=
  ⟨fun y => (u y : ℂ), Complex.continuous_ofReal.comp hu⟩

private theorem parseval_real (u v : UnitAddTorus d → ℝ) (hu : Continuous u) (hv : Continuous v) :
    HasSum (fun k => conj (mFourierCoeff (fun y => (u y : ℂ)) k) *
      mFourierCoeff (fun y => (v y : ℂ)) k) ((∫ y, u y * v y : ℝ) : ℂ) := by
  have h := hasSum_prod_mFourierCoeff ((cplx u hu).toLp 2 volume ℂ) ((cplx v hv).toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  convert h using 1
  · rfl
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(cplx u hu).coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ),
    (cplx v hv).coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)] with y h1 h2
  rw [h1, h2]
  simp [cplx]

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

/-- The box `[-ℓ, ℓ]ᵈ` of translation vectors. -/
def boxSet (ℓ : ℝ) : Set (d → ℝ) := Set.univ.pi fun _ => Icc (-ℓ) ℓ

private theorem boxSet_finite (ℓ : ℝ) : IsFiniteMeasure ((volume : Measure (d → ℝ)).restrict (boxSet ℓ)) :=
  isFiniteMeasure_restrict.2 (isCompact_univ_pi (fun _ => isCompact_Icc)).measure_lt_top.ne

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

private theorem mFourierCoeff_average (w : UnitAddTorus d → ℝ) (hw : Continuous w) (ℓ : ℝ) (k : d → ℤ) :
    mFourierCoeff (fun y => ((∫ h in boxSet ℓ, w (y + torusProj h) : ℝ) : ℂ)) k =
      (∫ h in boxSet ℓ, mFourier k (torusProj h)) * mFourierCoeff (fun y => (w y : ℂ)) k := by
  have := boxSet_finite (d := d) ℓ
  set ρ := (volume : Measure (d → ℝ)).restrict (boxSet ℓ)
  set G : UnitAddTorus d → (d → ℝ) → ℂ := fun y h => mFourier (-k) y * (w (y + torusProj h) : ℂ)
  have hwc : Continuous (fun p : UnitAddTorus d × (d → ℝ) => w (p.1 + torusProj p.2)) :=
    hw.comp (continuous_fst.add (continuous_torusProj.comp continuous_snd))
  have hGc : Continuous (Function.uncurry G) :=
    ((mFourier (-k)).continuous.comp continuous_fst).mul (Complex.continuous_ofReal.comp hwc)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hw.continuousOn
  have hGint : Integrable (Function.uncurry G) ((volume : Measure (UnitAddTorus d)).prod ρ) := by
    refine Integrable.of_bound hGc.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro p
    show ‖mFourier (-k) p.1 * (w (p.1 + torusProj p.2) : ℂ)‖ ≤ C
    rw [norm_mul, Complex.norm_real]
    have h1 := mFourier_norm_le (-k) p.1
    have h2 := hC (p.1 + torusProj p.2) (mem_univ _)
    nlinarith [norm_nonneg (mFourier (-k) p.1), norm_nonneg (w (p.1 + torusProj p.2))]
  calc mFourierCoeff (fun y => ((∫ h in boxSet ℓ, w (y + torusProj h) : ℝ) : ℂ)) k
      = ∫ y, (∫ h, G y h ∂ρ) := by
        rw [mFourierCoeff]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [smul_eq_mul, G]
        rw [integral_const_mul, integral_complex_ofReal]
    _ = ∫ h, (∫ y, G y h) ∂ρ := integral_integral_swap hGint
    _ = ∫ h, mFourier k (torusProj h) * mFourierCoeff (fun y => (w y : ℂ)) k ∂ρ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        exact mFourierCoeff_translate w k (torusProj h)
    _ = _ := integral_mul_const _ _

private theorem box_multiplier_prod (ℓ : ℝ) (k : d → ℤ) :
    ∫ h in boxSet ℓ, mFourier k (torusProj h) =
      ∏ j, ∫ s in Icc (-ℓ) ℓ, AddCircle.fourier (k j) (s : UnitAddCircle) := by
  rw [boxSet, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun j (s : ℝ) => AddCircle.fourier (k j) (s : UnitAddCircle))

private theorem fourier_interval_norm_le (n : ℤ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ‖∫ s in Icc (-ℓ) ℓ, AddCircle.fourier n (s : UnitAddCircle)‖ ≤ 2 * ℓ := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-ℓ) ℓ) (C := 1)
    (f := fun s : ℝ => AddCircle.fourier n (s : UnitAddCircle)) measure_Icc_lt_top
    (fun x _ => by simp [Complex.norm_exp])
  rw [Real.volume_real_Icc] at h
  have : max (ℓ - -ℓ) 0 = 2 * ℓ := by rw [max_eq_left (by linarith)]; ring
  rw [this] at h; linarith

private theorem fourier_interval_norm_le' (n : ℤ) (hn : n ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    2 * Real.pi * |(n : ℝ)| * ‖∫ s in Icc (-ℓ) ℓ, AddCircle.fourier n (s : UnitAddCircle)‖ ≤ 2 := by
  set c : ℂ := 2 * Real.pi * Complex.I * n with hc
  have hc0 : c ≠ 0 := by
    simp [hc, Real.pi_ne_zero, Complex.I_ne_zero, hn]
  have hint : ∫ s in Icc (-ℓ) ℓ, AddCircle.fourier n (s : UnitAddCircle) =
      ∫ s in (-ℓ)..ℓ, Complex.exp (c * s) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [AddCircle.fourier_coe_apply, hc]
    congr 1; push_cast; ring
  rw [hint, integral_exp_mul_complex hc0]
  have hnorm : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp [hc]
  have hcn : ‖c‖ = 2 * Real.pi * |(n : ℝ)| := by
    simp [hc, abs_of_pos Real.pi_pos]
  rw [norm_div, hcn]
  have hpos : 0 < 2 * Real.pi * |(n : ℝ)| := by
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    positivity
  rw [mul_div_cancel₀ _ hpos.ne']
  calc ‖Complex.exp (c * ↑ℓ) - Complex.exp (c * ↑(-ℓ))‖
      ≤ ‖Complex.exp (c * ↑ℓ)‖ + ‖Complex.exp (c * ↑(-ℓ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm, hnorm]; norm_num

private theorem multiplier_bound (k : d → ℤ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    4 * Real.pi ^ 2 * (∑ j, ((k j : ℝ)) ^ 2) *
      ‖(((2 * ℓ) ^ Fintype.card d)⁻¹ : ℝ) • ∫ h in boxSet ℓ, mFourier k (torusProj h)‖ ^ 2 ≤
      Fintype.card d / ℓ ^ 2 := by
  set a : d → ℝ := fun j =>
    ‖∫ s in Icc (-ℓ) ℓ, AddCircle.fourier (k j) (s : UnitAddCircle)‖ / (2 * ℓ) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have ha1 : ∀ j, a j ≤ 1 := fun j => by
    rw [ha, div_le_one (by positivity)]; exact fourier_interval_norm_le _ hℓ
  have ha2 : ∀ j, (2 * Real.pi * (k j : ℝ)) ^ 2 * a j ^ 2 ≤ 1 / ℓ ^ 2 := by
    intro j
    by_cases hk : k j = 0
    · simp [hk]; positivity
    · have h := fourier_interval_norm_le' (k j) hk hℓ
      set N := ‖∫ s in Icc (-ℓ) ℓ, AddCircle.fourier (k j) (s : UnitAddCircle)‖ with hN
      have hN0 : 0 ≤ N := norm_nonneg _
      have e : (2 * Real.pi * (k j : ℝ)) ^ 2 * a j ^ 2 =
          (2 * Real.pi * |(k j : ℝ)| * N) ^ 2 / (2 * ℓ) ^ 2 := by
        simp only [ha, hN, div_pow, mul_pow, sq_abs]; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ 2 * Real.pi * |(k j : ℝ)| * N := by positivity
      have h4 : (2 * Real.pi * |(k j : ℝ)| * N) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 h 2
      nlinarith [sq_nonneg ℓ]
  have hnorm : ‖(((2 * ℓ) ^ Fintype.card d)⁻¹ : ℝ) • ∫ h in boxSet ℓ, mFourier k (torusProj h)‖ =
      ∏ j, a j := by
    rw [box_multiplier_prod, norm_smul, norm_prod, ha]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, mul_comm]
  rw [hnorm]
  have hprod : ∀ j, (∏ i, a i) ^ 2 ≤ a j ^ 2 := by
    classical
    intro j
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have h1 : ∏ i ∈ Finset.univ.erase j, a i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => ha0 i) (fun i _ => ha1 i)
    have h2 : 0 ≤ ∏ i ∈ Finset.univ.erase j, a i := Finset.prod_nonneg fun i _ => ha0 i
    have := ha0 j
    rw [mul_pow]
    nlinarith [pow_le_one₀ h2 h1 (n := 2), sq_nonneg (a j)]
  calc 4 * Real.pi ^ 2 * (∑ j, ((k j : ℝ)) ^ 2) * (∏ i, a i) ^ 2
      = ∑ j, (2 * Real.pi * (k j : ℝ)) ^ 2 * (∏ i, a i) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, (2 * Real.pi * (k j : ℝ)) ^ 2 * a j ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hprod j) (sq_nonneg _)
    _ ≤ ∑ _j : d, 1 / ℓ ^ 2 := Finset.sum_le_sum fun j _ => ha2 j
    _ = Fintype.card d / ℓ ^ 2 := by simp [div_eq_mul_inv]

private theorem ko_pt_mass (z : ℝ) : 1 / 3 - (1 - z ^ 2) ^ 2 ≤ z * (z / (1 + z ^ 2)) := by
  have hp : 0 < 1 + z ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hp]
  nlinarith [sq_nonneg (z ^ 2 - 1 / 2), sq_nonneg z, sq_nonneg (z^2 - 1), mul_nonneg (sq_nonneg z) (sq_nonneg (z^2-1))]

/-- `|z/(1+z²)| ≤ 1/2`. -/
theorem ko_pt_bound (z : ℝ) : |z / (1 + z ^ 2)| ≤ 1 / 2 := by
  have hp : 0 < 1 + z ^ 2 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  cases abs_cases z <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1), abs_nonneg z]

/-- `|z| ≤ 17/16 + (1-z²)²`. -/
theorem ko_pt_abs (z : ℝ) : |z| ≤ 17 / 16 + (1 - z ^ 2) ^ 2 := by
  rcases le_or_gt (|z|) (17/16) with h | h
  · nlinarith [sq_nonneg (1 - z ^ 2)]
  · have hz : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [hz]
    nlinarith [sq_nonneg (2 * (|z| - 1) - 1/4), sq_nonneg (|z| - 1), mul_nonneg (by linarith : (0:ℝ) ≤ |z| - 1) (by linarith : (0:ℝ) ≤ |z| + 1)]

/-- The derivative of `z/(1+z²)` is bounded by `|1-z²|`. -/
theorem ko_pt_deriv (z : ℝ) : |(1 - z ^ 2) / (1 + z ^ 2) ^ 2| ≤ |1 - z ^ 2| := by
  have hp : 1 ≤ (1 + z ^ 2) ^ 2 := by nlinarith [sq_nonneg z, sq_nonneg (z^2)]
  rw [abs_div, abs_of_pos (show (0:ℝ) < (1 + z ^ 2) ^ 2 by positivity)]
  exact div_le_self (abs_nonneg _) hp

/-- Modica–Mortola (Young) inequality. -/
theorem ko_pt_modica {ε g a : ℝ} : ε * (|a| * |g|) ≤ ε ^ 2 / 2 * g ^ 2 + a ^ 2 / 2 := by
  nlinarith [sq_nonneg (ε * |g| - |a|), sq_abs g, sq_abs a, abs_nonneg g, abs_nonneg a]

/-- Scalar optimisation step. -/
private theorem ko_scalar {n ε E L : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hE : 0 ≤ E)
    (hsmall : E ≤ 1 / 48)
    (hall : ∀ ℓ lam : ℝ, 0 < ℓ → 0 < lam →
      1 / 3 - 4 * E ≤ 17 / 16 * ℓ * n * E / ε + lam / 2 * L ^ 2 + n / (8 * lam * ℓ ^ 2)) :
    ε ^ 2 ≤ 6936 * n ^ 3 * (E * L) ^ 2 := by
  have key : ∀ ℓ : ℝ, 0 < ℓ → 1 / 8 ≤ 17 / 16 * ℓ * n * E / ε + 3 * n * L ^ 2 / (2 * ℓ ^ 2) := by
    intro ℓ hℓ
    have h := hall ℓ (3 * n / ℓ ^ 2) hℓ (by positivity)
    have e1 : 3 * n / ℓ ^ 2 / 2 * L ^ 2 = 3 * n * L ^ 2 / (2 * ℓ ^ 2) := by field_simp
    have e2 : n / (8 * (3 * n / ℓ ^ 2) * ℓ ^ 2) = 1 / 24 := by
      field_simp; norm_num
    rw [e1, e2] at h; linarith
  rcases eq_or_lt_of_le hE with h0 | hpos
  · exfalso
    subst h0
    set ℓ := 12 * n * L ^ 2 + 1 with hℓ
    have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; nlinarith [sq_nonneg L]
    have h := key ℓ (by linarith)
    simp only [mul_zero, zero_div, zero_add] at h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [sq_nonneg L, mul_le_mul_of_nonneg_left hℓ1 (by linarith : (0:ℝ) ≤ ℓ)]
  · set ℓ := ε / (17 * n * E) with hℓ
    have hℓpos : 0 < ℓ := by positivity
    have h := key ℓ hℓpos
    have e1 : 17 / 16 * ℓ * n * E / ε = 1 / 16 := by rw [hℓ]; field_simp
    rw [e1] at h
    have h2 : 1 / 16 ≤ 3 * n * L ^ 2 / (2 * ℓ ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity), hℓ] at h2
    have hd : 0 < (17 * n * E) ^ 2 := by positivity
    rw [div_pow] at h2
    have h3 : 2 * ε ^ 2 / (17 * n * E) ^ 2 ≤ 48 * n * L ^ 2 := by rw [mul_div_assoc]; linarith
    rw [div_le_iff₀ hd] at h3
    linarith [h3, show 48 * n * L ^ 2 * (17 * n * E) ^ 2 = 2 * (6936 * n ^ 3 * (E * L) ^ 2) by ring]


/-- Lebesgue volume of the box `[-ℓ, ℓ]ᵈ`. -/
theorem volume_real_boxSet {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (volume : Measure (d → ℝ)).real (boxSet ℓ) = (2 * ℓ) ^ Fintype.card d := by
  rw [measureReal_def, boxSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]; ring

/-- The box average of translates is within `ℓ ∑ ∫ |∂ⱼ w|` of `w` in `L¹`. -/
theorem mollifier_L1 (w : UnitAddTorus d → ℝ) (Γ : UnitAddTorus d → d → ℝ)
    (hw : Continuous w) (hΓ : Continuous Γ)
    (hLine : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => w (torusProj (x + s • v)))
      (∑ j, Γ (torusProj x) j * v j) 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ y, |w y - ((2 * ℓ) ^ Fintype.card d)⁻¹ * ∫ h in boxSet ℓ, w (y + torusProj h)| ≤
      ℓ * ∑ j, ∫ y, |Γ y j| := by
  have := boxSet_finite (d := d) ℓ
  set ρ := (volume : Measure (d → ℝ)).restrict (boxSet ℓ) with hρ
  set c : ℝ := ((2 * ℓ) ^ Fintype.card d)⁻¹ with hc
  have hvol := volume_real_boxSet (d := d) hℓ
  have hcvol : c * (2 * ℓ) ^ Fintype.card d = 1 := by
    rw [hc]; exact inv_mul_cancel₀ (by positivity)
  set F : UnitAddTorus d → (d → ℝ) → ℝ := fun y h => |w (y + torusProj h) - w y| with hF
  have hFc : Continuous (Function.uncurry F) := by
    have : Continuous (fun p : UnitAddTorus d × (d → ℝ) => w (p.1 + torusProj p.2)) :=
      hw.comp (continuous_fst.add (continuous_torusProj.comp continuous_snd))
    exact (this.sub (hw.comp continuous_fst)).abs
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hw.continuousOn
  have hFint : Integrable (Function.uncurry F) ((volume : Measure (UnitAddTorus d)).prod ρ) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable (2 * C) (Filter.Eventually.of_forall ?_)
    intro p
    show ‖|w (p.1 + torusProj p.2) - w p.1|‖ ≤ 2 * C
    rw [norm_abs_eq_norm]
    have h1 := hC (p.1 + torusProj p.2) (mem_univ _)
    have h2 := hC p.1 (mem_univ _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hcpos : 0 < c := by positivity
  have hbox : IsCompact (boxSet (d := d) ℓ) := isCompact_univ_pi fun _ => isCompact_Icc
  have hpt : ∀ y, |w y - c * ∫ h in boxSet ℓ, w (y + torusProj h)| ≤ c * ∫ h, F y h ∂ρ := by
    intro y
    have hint : IntegrableOn (fun h => w (y + torusProj h)) (boxSet ℓ) :=
      ((hw.comp (continuous_const.add continuous_torusProj)).continuousOn).integrableOn_compact hbox
    have hint0 : IntegrableOn (fun _ : d → ℝ => w y) (boxSet ℓ) :=
      (continuous_const.continuousOn).integrableOn_compact hbox
    have e1 : w y = c * ∫ _h in boxSet (d := d) ℓ, w y := by
      rw [setIntegral_const, hvol, smul_eq_mul, ← mul_assoc, hcvol, one_mul]
    calc |w y - c * ∫ h in boxSet ℓ, w (y + torusProj h)|
        = |c * ∫ h in boxSet ℓ, (w y - w (y + torusProj h))| := by
          rw [integral_sub hint0 hint, mul_sub, ← e1]
      _ = c * |∫ h in boxSet ℓ, (w y - w (y + torusProj h))| := by
          rw [abs_mul, abs_of_pos hcpos]
      _ ≤ c * ∫ h, F y h ∂ρ := by
          gcongr
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
          simp only [hF, abs_sub_comm]
  have hinnerint : Integrable (fun h => ∫ y, F y h) ρ := hFint.integral_prod_right
  have hbound : ∀ h ∈ boxSet ℓ, ∫ y, F y h ≤ ℓ * ∑ j, ∫ y, |Γ y j| := by
    intro h hh
    refine (torus_translate_L1 w Γ hΓ hLine h).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : h j ∈ Icc (-ℓ) ℓ := hh j (mem_univ j)
    have : |h j| ≤ ℓ := abs_le.2 ⟨hj.1, hj.2⟩
    exact mul_le_mul_of_nonneg_right this (integral_nonneg fun _ => abs_nonneg _)
  calc ∫ y, |w y - c * ∫ h in boxSet ℓ, w (y + torusProj h)|
      ≤ ∫ y, c * ∫ h, F y h ∂ρ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _)
        · exact hFint.integral_prod_left.const_mul c
        · exact Filter.Eventually.of_forall hpt
    _ = c * ∫ h, (∫ y, F y h) ∂ρ := by
        rw [integral_const_mul, integral_integral_swap hFint]
    _ ≤ c * ∫ _h in boxSet ℓ, ℓ * ∑ j, ∫ y, |Γ y j| := by
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        exact setIntegral_mono_on hinnerint
          ((continuous_const.continuousOn).integrableOn_compact hbox)
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hbound
    _ = ℓ * ∑ j, ∫ y, |Γ y j| := by
        rw [setIntegral_const, hvol, smul_eq_mul, ← mul_assoc, hcvol, one_mul]

private theorem one_le_sum_sq_of_ne_zero {k : d → ℤ} (hk : k ≠ 0) : 1 ≤ ∑ j, ((k j : ℝ)) ^ 2 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; exact hk (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k j ^ 2 := by nlinarith [sq_nonneg (k j), Int.one_le_abs hj, sq_abs (k j)]
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- The box average of translates of a continuous field is continuous. -/
theorem mollifier_continuous (w : UnitAddTorus d → ℝ) (hw : Continuous w) (ℓ : ℝ) :
    Continuous (fun y => ∫ h in boxSet ℓ, w (y + torusProj h)) := by
  have hc : Continuous (Function.uncurry fun (y : UnitAddTorus d) (h : d → ℝ) =>
      w (y + torusProj h)) :=
    hw.comp (continuous_fst.add (continuous_torusProj.comp continuous_snd))
  exact continuous_parametric_integral_of_continuous hc (isCompact_univ_pi fun _ => isCompact_Icc)

/-- Fourier-side duality estimate for the mollified test function. -/
theorem mollifier_pairing (u w : UnitAddTorus d → ℝ) (hu : Continuous u) (hw : Continuous w)
    (hMean : ∫ y, u y = 0) (hwB : ∀ y, |w y| ≤ 1 / 2) {ℓ lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam) :
    ∫ y, u y * (((2 * ℓ) ^ Fintype.card d)⁻¹ * ∫ h in boxSet ℓ, w (y + torusProj h)) ≤
      lam / 2 * torusHMinusOneNorm u ^ 2 + Fintype.card d / (8 * lam * ℓ ^ 2) := by
  set c : ℝ := ((2 * ℓ) ^ Fintype.card d)⁻¹ with hc
  set wl : UnitAddTorus d → ℝ := fun y => c * ∫ h in boxSet ℓ, w (y + torusProj h) with hwl
  have hwlc : Continuous wl := continuous_const.mul (mollifier_continuous w hw ℓ)
  set U : (d → ℤ) → ℂ := fun k => mFourierCoeff (fun y => (u y : ℂ)) k with hU
  set Wc : (d → ℤ) → ℂ := fun k => mFourierCoeff (fun y => (w y : ℂ)) k with hWc
  set M : (d → ℤ) → ℂ := fun k => c • ∫ h in boxSet ℓ, mFourier k (torusProj h) with hM
  have hcoef : ∀ k, mFourierCoeff (fun y => (wl y : ℂ)) k = M k * Wc k := by
    intro k
    have h1 : mFourierCoeff (fun y => (wl y : ℂ)) k =
        (c : ℂ) * mFourierCoeff (fun y => ((∫ h in boxSet ℓ, w (y + torusProj h) : ℝ) : ℂ)) k := by
      simp only [mFourierCoeff, hwl, Complex.ofReal_mul, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    rw [h1, mFourierCoeff_average w hw ℓ k]
    simp only [hM, hWc, Complex.real_smul]
    ring
  have hP := parseval_real u wl hu hwlc
  simp only [hcoef] at hP
  set f : (d → ℤ) → ℂ := fun k => conj (U k) * (M k * Wc k) with hf
  set a : (d → ℤ) → ℝ := fun k => ‖U k‖ ^ 2 / (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) with ha
  set n : ℝ := (Fintype.card d : ℝ) with hn
  set b : (d → ℤ) → ℝ := fun k => lam / 2 * a k + n / (2 * lam * ℓ ^ 2) * ‖Wc k‖ ^ 2 with hb
  have hU0 : U 0 = 0 := by
    simp only [hU, mFourierCoeff, neg_zero, mFourier_zero, one_apply, one_smul]
    rw [integral_complex_ofReal, hMean, Complex.ofReal_zero]
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have ha0 : ∀ k, 0 ≤ a k := fun k => by positivity
  have hale : ∀ k, a k ≤ ‖U k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · simp [ha, hk, hU0]
    · have := one_le_sum_sq_of_ne_zero hk
      exact div_le_self (sq_nonneg _) (by nlinarith)
  have hsU := (parseval_sq u hu).summable
  have hsW := (parseval_sq w hw).summable
  have hsa : Summable a := Summable.of_nonneg_of_le ha0 hale hsU
  have hsb : Summable b := (hsa.mul_left _).add (hsW.mul_left _)
  have hterm : ∀ k, ‖f k‖ ≤ b k := by
    intro k
    have hb0 : 0 ≤ b k := by
      simp only [hb]; have := ha0 k; positivity
    by_cases hk : k = 0
    · rw [hf]; simp only [hk, hU0, map_zero, zero_mul, norm_zero]; rw [← hk]; exact hb0
    · have hq := one_le_sum_sq_of_ne_zero hk
      set Q : ℝ := 4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2 with hQ
      have hQpos : 0 < Q := mul_pos (by positivity) (by linarith)
      have hmult : Q * ‖M k‖ ^ 2 ≤ n / ℓ ^ 2 := multiplier_bound k hℓ
      set x := ‖U k‖; set y := ‖M k‖; set z := ‖Wc k‖
      have hx : 0 ≤ x := norm_nonneg _
      have hy : 0 ≤ y := norm_nonneg _
      have hz : 0 ≤ z := norm_nonneg _
      have hnorm : ‖f k‖ = x * y * z := by
        simp only [hf, norm_mul, Complex.norm_conj]; ring
      rw [hnorm]
      have e : lam / 2 * (x ^ 2 / Q) + Q * y ^ 2 * z ^ 2 / (2 * lam) - x * y * z =
          (lam * x - Q * y * z) ^ 2 / (2 * lam * Q) := by
        field_simp; ring
      have h0 : 0 ≤ (lam * x - Q * y * z) ^ 2 / (2 * lam * Q) := by positivity
      have h2 : Q * y ^ 2 * z ^ 2 / (2 * lam) ≤ n / ℓ ^ 2 * z ^ 2 / (2 * lam) := by
        gcongr
      have e2 : b k = lam / 2 * (x ^ 2 / Q) + n / ℓ ^ 2 * z ^ 2 / (2 * lam) := by
        have ha' : a k = x ^ 2 / Q := rfl
        show lam / 2 * a k + n / (2 * lam * ℓ ^ 2) * z ^ 2 = _
        rw [ha']; field_simp
      rw [e2]; linarith
  have hsf : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm hsb
  have hreal : ∫ y, u y * wl y = (∑' k, f k).re := by
    rw [hP.tsum_eq]; simp
  have hw2 : ∫ y, w y ^ 2 ≤ 1 / 4 := by
    have hle : ∀ y, w y ^ 2 ≤ 1 / 4 := fun y => by
      have := hwB y; nlinarith [sq_abs (w y), abs_nonneg (w y)]
    calc ∫ y, w y ^ 2 ≤ ∫ _y : UnitAddTorus d, (1 / 4 : ℝ) :=
          integral_mono (torus_integrable_of_continuous (hw.pow 2)) (integrable_const _) hle
      _ = 1 / 4 := by simp
  have hL2 : torusHMinusOneNorm u ^ 2 = ∑' k, a k := by
    rw [torusHMinusOneNorm, Real.sq_sqrt (tsum_nonneg ha0)]
  have hsumW : ∑' k, ‖Wc k‖ ^ 2 = ∫ y, w y ^ 2 := (parseval_sq w hw).tsum_eq
  calc ∫ y, u y * wl y = (∑' k, f k).re := hreal
    _ ≤ ‖∑' k, f k‖ := Complex.re_le_norm _
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hsf
    _ ≤ ∑' k, b k := hsf.tsum_le_tsum hterm hsb
    _ = lam / 2 * ∑' k, a k + n / (2 * lam * ℓ ^ 2) * ∑' k, ‖Wc k‖ ^ 2 := by
        rw [hb, (hsa.mul_left _).tsum_add (hsW.mul_left _), hsa.tsum_mul_left, hsW.tsum_mul_left]
    _ ≤ lam / 2 * torusHMinusOneNorm u ^ 2 + n / (8 * lam * ℓ ^ 2) := by
        rw [hL2, hsumW]
        have hcoef0 : 0 ≤ n / (2 * lam * ℓ ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_left hw2 hcoef0
        have e : n / (2 * lam * ℓ ^ 2) * (1 / 4) = n / (8 * lam * ℓ ^ 2) := by field_simp; ring
        linarith

/-- **Kohn–Otto energy–length interpolation** on the `d`-torus. -/
theorem chTorus_energy_length_interpolation [Nonempty d] {ε : ℝ} (hε : 0 < ε)
    (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ)
    (hu : Continuous u) (hγ : Continuous γ)
    (hGrad : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => u (torusProj (x + s • v)))
      (∑ j, γ (torusProj x) j * v j) 0)
    (hMean : ∫ y, u y = 0)
    (hSmall : chTorusEnergy ε u γ ≤ 1 / 48) :
    ε ^ 2 ≤ 6936 * (Fintype.card d : ℝ) ^ 3 *
      (chTorusEnergy ε u γ * torusHMinusOneNorm u) ^ 2 := by
  set n : ℝ := (Fintype.card d : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set E := chTorusEnergy ε u γ with hE
  set dens : UnitAddTorus d → ℝ := fun y => ε ^ 2 / 2 * ∑ j, γ y j ^ 2 + (1 - u y ^ 2) ^ 2 / 2
    with hdens
  have hdc : Continuous dens := by
    simp only [hdens]
    have : ∀ j, Continuous fun y => γ y j := fun j => (continuous_apply j).comp hγ
    fun_prop
  have hdn : ∀ y, 0 ≤ dens y := fun y => by
    simp only [hdens]; positivity
  have hEdef : E = ∫ y, dens y := rfl
  have hE0 : 0 ≤ E := integral_nonneg hdn
  set w : UnitAddTorus d → ℝ := fun y => u y / (1 + u y ^ 2) with hw
  set Γw : UnitAddTorus d → d → ℝ := fun y j => (1 - u y ^ 2) / (1 + u y ^ 2) ^ 2 * γ y j
    with hΓw
  have hpos : ∀ y, 1 + u y ^ 2 ≠ 0 := fun y => by positivity
  have hwc : Continuous w := hu.div (continuous_const.add (hu.pow 2)) hpos
  have hΓwc : Continuous Γw := by
    refine continuous_pi fun j => ?_
    exact ((continuous_const.sub (hu.pow 2)).div ((continuous_const.add (hu.pow 2)).pow 2)
      (fun y => pow_ne_zero 2 (hpos y))).mul ((continuous_apply j).comp hγ)
  have hwLine : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => w (torusProj (x + s • v)))
      (∑ j, Γw (torusProj x) j * v j) 0 := by
    intro x v
    set z := u (torusProj (x + (0:ℝ) • v))
    have hz : z = u (torusProj x) := by simp [z]
    have hg : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2)) ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
      have h1 := (hasDerivAt_pow 2 z).const_add 1
      have h2 := (hasDerivAt_id' z).div h1 (show 1 + z ^ 2 ≠ 0 by positivity)
      convert h2 using 1
      field_simp; ring
    have h := hg.comp (0 : ℝ) (hGrad x v)
    have h' : HasDerivAt (fun s : ℝ => w (torusProj (x + s • v)))
        ((1 - z ^ 2) / (1 + z ^ 2) ^ 2 * ∑ j, γ (torusProj x) j * v j) 0 := h
    refine h'.congr_deriv ?_
    rw [Finset.mul_sum, hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hΓw]
    ring
  have hwB : ∀ y, |w y| ≤ 1 / 2 := fun y => ko_pt_bound (u y)
  have hΓj : ∀ j, Integrable (fun y => |Γw y j|) :=
    fun j => torus_integrable_of_continuous (((continuous_apply j).comp hΓwc).abs)
  have hModica : ε * ∑ j, ∫ y, |Γw y j| ≤ n * E := by
    rw [← integral_finsetSum _ (fun j _ => hΓj j), ← integral_const_mul, hEdef,
      ← integral_const_mul]
    refine integral_mono ((integrable_finsetSum _ fun j _ => hΓj j).const_mul _)
      ((torus_integrable_of_continuous hdc).const_mul _) (fun y => ?_)
    have hj : ∀ j, ε * |Γw y j| ≤ ε ^ 2 / 2 * γ y j ^ 2 + (1 - u y ^ 2) ^ 2 / 2 := by
      intro j
      have h1 : |Γw y j| ≤ |1 - u y ^ 2| * |γ y j| := by
        simp only [hΓw, abs_mul]
        exact mul_le_mul_of_nonneg_right (ko_pt_deriv (u y)) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left h1 hε.le).trans ko_pt_modica
    have hsum : ε * ∑ j, |Γw y j| ≤ ε ^ 2 / 2 * ∑ j, γ y j ^ 2 + n * ((1 - u y ^ 2) ^ 2 / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j, ε * |Γw y j| ≤ ∑ j, (ε ^ 2 / 2 * γ y j ^ 2 + (1 - u y ^ 2) ^ 2 / 2) :=
            Finset.sum_le_sum fun j _ => hj j
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ε ^ 2 / 2 * ∑ j, γ y j ^ 2 := by positivity
    show ε * ∑ j, |Γw y j| ≤ n * dens y
    simp only [hdens]
    nlinarith [sq_nonneg (1 - u y ^ 2)]
  have hpot : ∫ y, (1 - u y ^ 2) ^ 2 ≤ 2 * E := by
    rw [hEdef, ← integral_const_mul]
    refine integral_mono (torus_integrable_of_continuous (by fun_prop))
      ((torus_integrable_of_continuous hdc).const_mul _) (fun y => ?_)
    show (1 - u y ^ 2) ^ 2 ≤ 2 * dens y
    simp only [hdens]
    have : 0 ≤ ε ^ 2 / 2 * ∑ j, γ y j ^ 2 := by positivity
    linarith
  refine ko_scalar hn1 hε hE0 hSmall ?_
  intro ℓ lam hℓ hlam
  set c : ℝ := ((2 * ℓ) ^ Fintype.card d)⁻¹ with hc
  set wl : UnitAddTorus d → ℝ := fun y => c * ∫ h in boxSet ℓ, w (y + torusProj h) with hwl
  have hwlc : Continuous wl := continuous_const.mul (mollifier_continuous w hwc ℓ)
  have hwlB : ∀ y, |wl y| ≤ 1 / 2 := by
    intro y
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := boxSet (d := d) ℓ)
      (C := 1 / 2) (f := fun h => w (y + torusProj h))
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
      (fun h _ => by rw [Real.norm_eq_abs]; exact hwB _)
    rw [volume_real_boxSet hℓ, Real.norm_eq_abs] at hb
    simp only [hwl, abs_mul, hc]
    rw [abs_of_pos (by positivity)]
    calc ((2 * ℓ) ^ Fintype.card d)⁻¹ * |∫ h in boxSet ℓ, w (y + torusProj h)|
        ≤ ((2 * ℓ) ^ Fintype.card d)⁻¹ * (1 / 2 * (2 * ℓ) ^ Fintype.card d) := by gcongr
      _ = 1 / 2 := by field_simp
  have hL1 : ∫ y, |w y - wl y| ≤ ℓ * ∑ j, ∫ y, |Γw y j| := mollifier_L1 w Γw hwc hΓwc hwLine hℓ
  have hpair : ∫ y, u y * wl y ≤ lam / 2 * torusHMinusOneNorm u ^ 2 + n / (8 * lam * ℓ ^ 2) :=
    mollifier_pairing u w hu hwc hMean hwB hℓ hlam
  have hI : ∀ {f : UnitAddTorus d → ℝ}, Continuous f → Integrable f :=
    fun hf => torus_integrable_of_continuous hf
  have hmass : 1 / 3 - ∫ y, (1 - u y ^ 2) ^ 2 ≤ ∫ y, u y * w y := by
    have := integral_mono (hI (by fun_prop : Continuous fun y => 1 / 3 - (1 - u y ^ 2) ^ 2))
      (hI (hu.mul hwc)) (fun y => ko_pt_mass (u y))
    rw [integral_sub (integrable_const _) (hI (by fun_prop)), integral_const] at this
    simpa using this
  have i1 : Integrable (fun y => u y * (w y - wl y)) := hI (hu.mul (hwc.sub hwlc))
  have i2 : Integrable (fun y => u y * wl y) := hI (hu.mul hwlc)
  have i3 : Integrable (fun y => 17 / 16 * |w y - wl y|) := hI (continuous_const.mul (hwc.sub hwlc).abs)
  have i4 : Integrable (fun y => (1 - u y ^ 2) ^ 2) := hI (by fun_prop)
  have hsplit : ∫ y, u y * w y = (∫ y, u y * (w y - wl y)) + ∫ y, u y * wl y := by
    have h := integral_add i1 i2
    have e : ∀ y, u y * w y = u y * (w y - wl y) + u y * wl y := fun y => by ring
    simp_rw [e]; exact h
  have hfirst : ∫ y, u y * (w y - wl y) ≤
      17 / 16 * (∫ y, |w y - wl y|) + ∫ y, (1 - u y ^ 2) ^ 2 := by
    have hm := integral_mono i1 (i3.add i4) (fun y => by
      have h1 : |w y - wl y| ≤ 1 := by
        have := abs_sub (w y) (wl y); linarith [hwB y, hwlB y]
      have h2 := ko_pt_abs (u y)
      have h3 : u y * (w y - wl y) ≤ |u y| * |w y - wl y| := by
        rw [← abs_mul]; exact le_abs_self _
      have h4 := abs_nonneg (w y - wl y)
      have h5 := sq_nonneg (1 - u y ^ 2)
      show u y * (w y - wl y) ≤ 17 / 16 * |w y - wl y| + (1 - u y ^ 2) ^ 2
      nlinarith)
    have h34 := integral_add i3 i4
    have hcm : ∫ y, 17 / 16 * |w y - wl y| = 17 / 16 * ∫ y, |w y - wl y| :=
      integral_const_mul _ _
    calc ∫ y, u y * (w y - wl y) ≤ _ := hm
      _ = _ := h34
      _ = _ := by rw [hcm]
  have hS : ∑ j, ∫ y, |Γw y j| ≤ n * E / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hℓS := mul_le_mul_of_nonneg_left hS hℓ.le
  have k1 : 1 / 3 ≤ 17 / 16 * (∫ y, |w y - wl y|) + 2 * (∫ y, (1 - u y ^ 2) ^ 2) +
      ∫ y, u y * wl y := by linarith
  have k2 : 17 / 16 * (∫ y, |w y - wl y|) ≤ 17 / 16 * (ℓ * (n * E / ε)) := by linarith
  have e1 : 17 / 16 * (ℓ * (n * E / ε)) = 17 / 16 * ℓ * n * E / ε := by ring
  linarith

/-- The Cahn–Hilliard energy is nonnegative. -/
theorem chTorusEnergy_nonneg (ε : ℝ) (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ) :
    0 ≤ chTorusEnergy ε u γ :=
  integral_nonneg fun y => by positivity

/-- **Kohn–Otto coarsening bound** (Theorem 1, constant mobility) on the `d`-torus. -/
theorem chTorus_coarsening [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  set n : ℝ := (Fintype.card d : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set κ : ℝ := ε / (84 * n ^ 2) with hκ
  have hκpos : 0 < κ := by positivity
  set E : ℝ → ℝ := fun t => chTorusEnergy ε (u t) (γ t) with hEdef
  set L : ℝ → ℝ := fun t => torusHMinusOneNorm (u t) with hLdef
  -- the energy does not increase
  have hanti : AntitoneOn E (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hEc.continuousOn
    · intro t ht
      exact (hEd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hEd t (interior_subset ht)).deriv]
      linarith [hDiss t (interior_subset ht), sq_nonneg (l t)]
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  -- interpolation along the trajectory
  have hinterp : ∀ t ∈ Icc 0 T, κ ≤ E t * L t := by
    intro t ht
    have hsm : E t ≤ 1 / 48 := (hanti hzero ht ht.1).trans hSmall
    have hI := chTorus_energy_length_interpolation hε (u t) (γ t) (hu t ht) (hγ t ht)
      (hGrad t ht) (hMean t ht) hsm
    have hEL : 0 ≤ E t * L t :=
      mul_nonneg (chTorusEnergy_nonneg _ _ _) (Real.sqrt_nonneg _)
    have hsq : κ ^ 2 ≤ (E t * L t) ^ 2 := by
      have h1 : κ ^ 2 * (7056 * n ^ 4) = ε ^ 2 := by
        rw [hκ]; field_simp; ring
      have h2 : 6936 * n ^ 3 ≤ 7056 * n ^ 4 := by nlinarith [pow_pos (by linarith : (0:ℝ) < n) 3]
      have h3 : 0 < 7056 * n ^ 4 := by positivity
      have h4 : κ ^ 2 * (7056 * n ^ 4) ≤ (E t * L t) ^ 2 * (7056 * n ^ 4) := by
        rw [h1]
        calc ε ^ 2 ≤ 6936 * n ^ 3 * (E t * L t) ^ 2 := hI
          _ ≤ 7056 * n ^ 4 * (E t * L t) ^ 2 := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h4 h3
    exact (pow_le_pow_iff_left₀ hκpos.le hEL (by norm_num)).1 hsq
  have hEpos : ∀ t ∈ Icc 0 T, 0 < E t := by
    intro t ht
    rcases eq_or_lt_of_le (chTorusEnergy_nonneg ε (u t) (γ t)) with h | h
    · have := hinterp t ht
      have h' : E t = 0 := h.symm
      rw [h', zero_mul] at this; linarith
    · exact h
  -- rescale time by κ and energy by 1/κ
  have hLong' : 128 * L 0 ^ 3 ≤ 3 * (κ * T) := by
    have : 3 * (κ * T) = 3 * κ * T := by ring
    rw [this]; exact hLong
  show 3 * κ ^ 4 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3
  clear_value E L
  set S : ℝ := κ * T with hS
  have hS0 : 0 ≤ S := by positivity
  have hmem : ∀ s ∈ Icc 0 S, s / κ ∈ Icc 0 T := by
    intro s hs
    refine ⟨div_nonneg hs.1 hκpos.le, ?_⟩
    rw [div_le_iff₀ hκpos]; linarith [hs.2, mul_comm κ T]
  set Et : ℝ → ℝ := fun s => E (s / κ) / κ with hEt
  set Lt : ℝ → ℝ := fun s => L (s / κ) with hLt
  set et : ℝ → ℝ := fun s => e (s / κ) / κ ^ 2 with het
  set lt : ℝ → ℝ := fun s => l (s / κ) / κ with hlt
  have hdivd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s / κ) (1 / κ) s := fun s => by
    simpa using (hasDerivAt_id s).div_const κ
  have hKO := kohnOtto_time_integral_sq hS0 Et Lt et lt
    ((hEc.comp (continuous_id.div_const κ)).div_const κ)
    (fun s hs => div_pos (hEpos _ (hmem s hs)) hκpos)
    (fun s hs => by
      have h := hinterp _ (hmem s hs)
      show 1 ≤ E (s / κ) / κ * L (s / κ)
      rw [div_mul_eq_mul_div, le_div_iff₀ hκpos]; linarith)
    (fun s hs => by
      have h := hDiss _ (hmem s hs)
      show (l (s / κ) / κ) ^ 2 ≤ -(e (s / κ) / κ ^ 2)
      rw [div_pow, neg_div', div_le_div_iff_of_pos_right (by positivity)]
      exact h)
    (fun s hs => by
      have h := HasDerivAt.comp (h := fun s : ℝ => s / κ) (h₂ := E) s (hEd _ (hmem s hs)) (hdivd s)
      have h' := h.div_const κ
      refine h'.congr_deriv ?_
      show e (s / κ) * (1 / κ) / κ = e (s / κ) / κ ^ 2
      field_simp)
    (fun s hs => by
      have h := HasDerivAt.comp (h := fun s : ℝ => s / κ) (h₂ := L) s (hLd _ (hmem s hs)) (hdivd s)
      refine h.congr_deriv ?_
      show l (s / κ) * (1 / κ) = l (s / κ) / κ
      field_simp)
    (by
      show 128 * L (0 / κ) ^ 3 ≤ 3 * S
      rw [zero_div, hS]; exact hLong')
  -- undo the rescaling
  have hint : ∫ s in (0 : ℝ)..S, Et s ^ 2 = (∫ t in (0 : ℝ)..T, E t ^ 2) / κ := by
    have h1 : ∫ s in (0 : ℝ)..S, Et s ^ 2 = (∫ s in (0 : ℝ)..S, E (s / κ) ^ 2) / κ ^ 2 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hEt, div_pow]
    rw [h1, intervalIntegral.integral_comp_div (fun t => E t ^ 2) hκpos.ne', zero_div, hS,
      mul_div_cancel_left₀ _ hκpos.ne', smul_eq_mul]
    field_simp
  rw [hint, div_pow] at hKO
  rw [le_div_iff₀ (by positivity)] at hKO
  have e2 : 3 * S / 128 * κ ^ 3 = 3 * κ ^ 4 * T / 128 := by rw [hS]; ring
  rw [e2] at hKO
  exact hKO

end Coelestis.Microstructure
