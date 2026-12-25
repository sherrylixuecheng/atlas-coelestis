import Coelestis.Microstructure.KohnOttoTorusLengthDerivative

/-!
# MK-15 · Kohn–Otto interpolation and coarsening bound for a general mean `m ∈ (-1, 1)`

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure, a
continuous field `u` with continuous gradient field `γ`, energy
`E = ∫ (ε²/2 |γ|² + (1-u²)²/2)` (`chTorusEnergy`) and length `L = ‖u‖_{Ḣ⁻¹}`
(`torusHMinusOneNorm`). Here the mean `m = ∫ u` is any number with `|m| < 1`; write
`δ = 1 - |m| ∈ (0, 1]`.

Results.
* `torusHMinusOneNorm_sub_const`: `‖u - c‖_{Ḣ⁻¹} = ‖u‖_{Ḣ⁻¹}` (constants have no nonzero Fourier
  modes; derived from the Fourier coefficients of a partial derivative).
* `chTorus_energy_length_interpolation_mean`: if `∫ u = m`, `|m| < 1` and `E ≤ δ³/208`, then
  `ε² δ⁴ ≤ 139392 d³ (E L)²`, i.e. `E L ≥ c(d) δ² ε` (Kohn–Otto's `E·L ≳ 1` for a general mean;
  the constant depends on `m` through `δ`).
* `chTorus_coarsening_mean`: with the dissipation inequality `(dL/dt)² ≤ -dE/dt` (hypothesis, as in
  `chTorus_coarsening`), `(∫₀ᵀ E²)³ ≥ 3 κ⁴ T / 128` with `κ = ε δ² / (374 d²)` once
  `128 L(0)³ ≤ 3 κ T`.
* `chTorus_coarsening_cahnHilliard_mean`: the same bound for smooth Cahn–Hilliard solutions with
  initial mean `m`; the dissipation identity, conservation of the mean, the `Ḣ⁻¹` velocity and the
  differentiability of `L(t)` are all derived (`KohnOttoTorusDissipation`,
  `KohnOttoTorusLengthDerivative`).

Proof sketch. As for the mean-zero case, with `w = u/(1+u²)` and its box average `w_ℓ`. The
pointwise mass inequality becomes `(z - m) z/(1+z²) ≥ δ/4 - 12 δ⁻² (1-z²)²` (two cases: near the
wells `z² ≈ 1` the product is at least `9δ/16`; away from them the penalty dominates). The pairing
`∫ (u - m) w_ℓ` is bounded by Parseval exactly as before, applied to the mean-zero field `u - m`,
and `‖u - m‖_{Ḣ⁻¹} = ‖u‖_{Ḣ⁻¹}`. The smallness `E ≤ δ³/208` absorbs the penalty, and optimising
`ℓ, λ` gives the interpolation. The coarsening step is the rescaling and the scalar ODE lemma
of MK-25, with the new constant `κ`. The translation, mollifier and Parseval steps are the public
helpers of `KohnOttoTorusCoarsening` (`mollifier_L1`, `mollifier_pairing`, …).

Constant states `u ≡ m` have `L = 0` and `E = (1-m²)²/2 > δ³/208`, so some smallness depending on
`m` is necessary.

Time domain: the solution hypotheses here quantify over all `t : ℝ`, so these results cover
eternal solutions only (the Cahn–Hilliard equation is not backward-solvable). The headline
finite-time versions, with every hypothesis required on `[0, T]` only and one-sided time
derivatives at the endpoints, are in `KohnOttoTorusFiniteTime`.

Not covered: existence and regularity of Cahn–Hilliard solutions; general potentials and
mobilities; Kohn–Otto's constants (ours are explicit but not optimised).

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set
open scoped ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusGeneralMean :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusGeneralMean :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusGeneralMean :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]


omit [Fintype d] in
private theorem torusProj_add (x y : d → ℝ) : torusProj (x + y) = torusProj x + torusProj y := by
  funext i; simp [torusProj]

omit [Fintype d] in
private theorem torusProj_surj : Function.Surjective (torusProj (d := d)) := by
  intro y
  refine ⟨fun i => Classical.choose (QuotientAddGroup.mk_surjective (y i)), ?_⟩
  funext i
  exact Classical.choose_spec (QuotientAddGroup.mk_surjective (y i))

private theorem torus_integrable_of_continuous {f : UnitAddTorus d → ℝ} (hf : Continuous f) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Pointwise and scalar inequalities for a general mean -/

/-- Pointwise mass inequality for the mean `m`, `|m| ≤ 1 - δ`. -/
private theorem ko_pt_mass_mean {m δ z : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : |m| ≤ 1 - δ) :
    δ / 4 - 12 / δ ^ 2 * (1 - z ^ 2) ^ 2 ≤ (z - m) * (z / (1 + z ^ 2)) := by
  have hp : 0 < 1 + z ^ 2 := by positivity
  set P := 12 / δ ^ 2 * (1 - z ^ 2) ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  set a := |z| with ha
  have ha0 : 0 ≤ a := abs_nonneg z
  have hz2 : z ^ 2 = a ^ 2 := (sq_abs z).symm
  have hmz : m * z ≤ |m| * a := by
    rw [ha, ← abs_mul]; exact le_abs_self _
  have hm1 : |m| ≤ 1 := by linarith
  suffices hs : δ / 4 * (1 + z ^ 2) - P ≤ (z - m) * z by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith [mul_nonneg hP0 (sq_nonneg z)]
  have hlhs : (z - m) * z = a ^ 2 - m * z := by rw [← hz2]; ring
  rw [hlhs, hz2]
  by_cases hc : δ ^ 2 / 16 ≤ (1 - z ^ 2) ^ 2
  · have h34 : 3 / 4 ≤ P := by
      have e : 12 / δ ^ 2 * (δ ^ 2 / 16) = 3 / 4 := by field_simp; ring
      rw [hP, ← e]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    have hma : |m| * a ≤ a := by nlinarith
    have hq : δ / 4 * (1 + a ^ 2) ≤ (1 + a ^ 2) / 4 := by nlinarith [sq_nonneg a]
    nlinarith [sq_nonneg (a - 2 / 3)]
  · rw [not_le] at hc
    have hc' : (1 - z ^ 2) ^ 2 < (δ / 4) ^ 2 := by linarith [show (δ / 4) ^ 2 = δ ^ 2 / 16 by ring]
    obtain ⟨-, hlo⟩ := abs_lt_of_sq_lt_sq' hc' (by positivity)
    rw [hz2] at hlo
    set b := 1 - δ / 4 with hb
    have hb0 : 3 / 4 ≤ b := by rw [hb]; linarith
    have hb1 : b ≤ 1 := by rw [hb]; linarith
    have hab : b ≤ a := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 hlt.le 2
      have h2 : b ^ 2 ≤ b := by nlinarith
      linarith
    have hfb : 0 ≤ b * b ^ 2 - (1 - δ) * b - δ / 4 := by
      rw [hb]; nlinarith [mul_pos hδ hδ, mul_pos (mul_pos hδ hδ) hδ]
    have hfa : b * a ^ 2 - (1 - δ) * a - δ / 4 =
        (b * b ^ 2 - (1 - δ) * b - δ / 4) + (a - b) * (b * (a + b) - (1 - δ)) := by ring
    have hk : 0 ≤ b * (a + b) - (1 - δ) := by nlinarith
    have hprod : 0 ≤ (a - b) * (b * (a + b) - (1 - δ)) := mul_nonneg (by linarith) hk
    have hma : |m| * a ≤ (1 - δ) * a := mul_le_mul_of_nonneg_right hm ha0
    have : δ / 4 * (1 + a ^ 2) = a ^ 2 - (b * a ^ 2 - δ / 4) := by rw [hb]; ring
    nlinarith

private theorem ko_pt_abs_mean {m z : ℝ} (hm : |m| ≤ 1) : |z - m| ≤ 33 / 16 + (1 - z ^ 2) ^ 2 := by
  have h1 := abs_sub z m
  have h2 := ko_pt_abs z
  linarith

/-- Scalar optimisation step for a general mean (`δ = 1 - |m|`). -/
private theorem ko_scalar_mean {δ n ε E L : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n)
    (hε : 0 < ε) (hE : 0 ≤ E) (hsmall : E ≤ δ ^ 3 / 208)
    (hall : ∀ ℓ lam : ℝ, 0 < ℓ → 0 < lam →
      δ / 4 - (24 / δ ^ 2 + 2) * E ≤
        33 / 16 * ℓ * n * E / ε + lam / 2 * L ^ 2 + n / (8 * lam * ℓ ^ 2)) :
    ε ^ 2 * δ ^ 4 ≤ 139392 * n ^ 3 * (E * L) ^ 2 := by
  have hpen : (24 / δ ^ 2 + 2) * E ≤ δ / 8 := by
    have h2 : (2 : ℝ) ≤ 2 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h1 : (24 / δ ^ 2 + 2) * E ≤ 26 / δ ^ 2 * E := by
      refine mul_le_mul_of_nonneg_right ?_ hE
      have : 26 / δ ^ 2 = 24 / δ ^ 2 + 2 / δ ^ 2 := by ring
      linarith
    have h3 : 26 / δ ^ 2 * E ≤ 26 / δ ^ 2 * (δ ^ 3 / 208) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    have e : 26 / δ ^ 2 * (δ ^ 3 / 208) = δ / 8 := by field_simp; ring
    linarith
  have key : ∀ ℓ : ℝ, 0 < ℓ → δ / 16 ≤ 33 / 16 * ℓ * n * E / ε + n * L ^ 2 / (δ * ℓ ^ 2) := by
    intro ℓ hℓ
    have h := hall ℓ (2 * n / (δ * ℓ ^ 2)) hℓ (by positivity)
    have e1 : 2 * n / (δ * ℓ ^ 2) / 2 * L ^ 2 = n * L ^ 2 / (δ * ℓ ^ 2) := by field_simp
    have e2 : n / (8 * (2 * n / (δ * ℓ ^ 2)) * ℓ ^ 2) = δ / 16 := by
      field_simp; ring
    rw [e1, e2] at h; linarith
  rcases eq_or_lt_of_le hE with h0 | hpos
  · exfalso
    subst h0
    set X := 16 * n * L ^ 2 + 1 with hX
    have hX1 : 1 ≤ X := by rw [hX]; nlinarith [sq_nonneg L]
    have h := key (X / δ) (by positivity)
    simp only [mul_zero, zero_div, zero_add] at h
    rw [le_div_iff₀ (by positivity)] at h
    have e : δ / 16 * (δ * (X / δ) ^ 2) = X ^ 2 / 16 := by field_simp
    rw [e] at h
    nlinarith
  · set ℓ := δ * ε / (66 * n * E) with hℓ
    have hℓpos : 0 < ℓ := by positivity
    have h := key ℓ hℓpos
    have e1 : 33 / 16 * ℓ * n * E / ε = δ / 32 := by rw [hℓ]; field_simp; ring
    rw [e1] at h
    have h2 : δ / 32 ≤ n * L ^ 2 / (δ * ℓ ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : δ ^ 2 * ℓ ^ 2 ≤ 32 * n * L ^ 2 := by nlinarith
    have e2 : δ ^ 2 * ℓ ^ 2 * (66 * n * E) ^ 2 = ε ^ 2 * δ ^ 4 := by
      rw [hℓ]; field_simp
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (66 * n * E))
    rw [e2] at h4
    linarith [h4, show 32 * n * L ^ 2 * (66 * n * E) ^ 2 = 139392 * n ^ 3 * (E * L) ^ 2 by ring]

/-! ### Constants are invisible to the `Ḣ⁻¹` norm -/

private theorem torusHMinusOneNorm_const (c : ℝ) :
    torusHMinusOneNorm (fun _ : UnitAddTorus d => c) = 0 := by
  classical
  have hcoef : ∀ k : d → ℤ, k ≠ 0 → mFourierCoeff (fun _ : UnitAddTorus d => (c : ℂ)) k = 0 := by
    intro k hk
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra h; exact hk (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
    have hpart : TorusPartial (fun _ : UnitAddTorus d => c) (fun _ => 0) j :=
      fun _ => hasDerivAt_const _ _
    have h := mFourierCoeff_torusPartial (fun _ : UnitAddTorus d => c) (fun _ => 0) j
      continuous_const continuous_const hpart k
    have h0 : mFourierCoeff (fun _ : UnitAddTorus d => ((0 : ℝ) : ℂ)) k = 0 := by
      simp [mFourierCoeff]
    rw [h0] at h
    have hne : (2 * Real.pi * Complex.I * (k j : ℂ) : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hkj : (k j : ℂ) ≠ 0 := Int.cast_ne_zero.2 hj
      simp [hpi, hkj, Complex.I_ne_zero]
    exact (mul_eq_zero.1 h.symm).resolve_left hne
  unfold torusHMinusOneNorm
  have hz : ∀ k : d → ℤ, ‖mFourierCoeff (fun _ : UnitAddTorus d => (c : ℂ)) k‖ ^ 2 /
      (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2) = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [hcoef k hk]; simp
  rw [tsum_congr hz, tsum_zero, Real.sqrt_zero]

/-- Subtracting a constant does not change the `Ḣ⁻¹` norm. -/
theorem torusHMinusOneNorm_sub_const (u : UnitAddTorus d → ℝ) (hu : Continuous u) (c : ℝ) :
    torusHMinusOneNorm (fun y => u y - c) = torusHMinusOneNorm u := by
  have h1 := torusHMinusOneNorm_add_le u (fun _ => -c) hu continuous_const
  have h2 := torusHMinusOneNorm_add_le (fun y => u y - c) (fun _ => c) (hu.sub continuous_const)
    continuous_const
  rw [torusHMinusOneNorm_const] at h1 h2
  simp only [sub_add_cancel, add_zero] at h2
  have e : (fun y => u y + -c) = fun y => u y - c := by funext y; ring
  rw [e, add_zero] at h1
  linarith

/-! ### Interpolation and coarsening for a general mean -/

/-- **Kohn–Otto energy–length interpolation for a general mean** `m ∈ (-1, 1)` on the `d`-torus:
`ε² (1-|m|)⁴ ≤ 139392 d³ (E L)²` when `E ≤ (1-|m|)³/208`. -/
theorem chTorus_energy_length_interpolation_mean [Nonempty d] {ε m : ℝ} (hε : 0 < ε)
    (hm : |m| < 1) (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ)
    (hu : Continuous u) (hγ : Continuous γ)
    (hGrad : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => u (torusProj (x + s • v)))
      (∑ j, γ (torusProj x) j * v j) 0)
    (hMean : ∫ y, u y = m)
    (hSmall : chTorusEnergy ε u γ ≤ (1 - |m|) ^ 3 / 208) :
    ε ^ 2 * (1 - |m|) ^ 4 ≤ 139392 * (Fintype.card d : ℝ) ^ 3 *
      (chTorusEnergy ε u γ * torusHMinusOneNorm u) ^ 2 := by
  set δ := 1 - |m| with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith [abs_nonneg m]
  have hmδ : |m| ≤ 1 - δ := by rw [hδdef]; linarith
  have hm1 : |m| ≤ 1 := hm.le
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
  have hI : ∀ {f : UnitAddTorus d → ℝ}, Continuous f → Integrable f :=
    fun hf => torus_integrable_of_continuous hf
  -- the mean-zero field `v = u - m`
  set v : UnitAddTorus d → ℝ := fun y => u y - m with hv
  have hvc : Continuous v := hu.sub continuous_const
  have hvMean : ∫ y, v y = 0 := by
    simp only [hv]
    rw [integral_sub (hI hu) (integrable_const m), hMean]
    simp
  have hLv : torusHMinusOneNorm v = torusHMinusOneNorm u := torusHMinusOneNorm_sub_const u hu m
  refine ko_scalar_mean hδ hδ1 hn1 hε hE0 hSmall ?_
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
  have hpair : ∫ y, v y * wl y ≤ lam / 2 * torusHMinusOneNorm u ^ 2 + n / (8 * lam * ℓ ^ 2) := by
    have h := mollifier_pairing v w hvc hwc hvMean hwB hℓ hlam
    rw [hLv] at h
    exact h
  have hmass : δ / 4 - 12 / δ ^ 2 * ∫ y, (1 - u y ^ 2) ^ 2 ≤ ∫ y, v y * w y := by
    have := integral_mono
      (hI (by fun_prop : Continuous fun y => δ / 4 - 12 / δ ^ 2 * (1 - u y ^ 2) ^ 2))
      (hI (hvc.mul hwc)) (fun y => ko_pt_mass_mean (z := u y) hδ hδ1 hmδ)
    rw [integral_sub (integrable_const _) ((hI (by fun_prop)).const_mul _), integral_const,
      integral_const_mul] at this
    simpa using this
  have i1 : Integrable (fun y => v y * (w y - wl y)) := hI (hvc.mul (hwc.sub hwlc))
  have i2 : Integrable (fun y => v y * wl y) := hI (hvc.mul hwlc)
  have i3 : Integrable (fun y => 33 / 16 * |w y - wl y|) :=
    hI (continuous_const.mul (hwc.sub hwlc).abs)
  have i4 : Integrable (fun y => (1 - u y ^ 2) ^ 2) := hI (by fun_prop)
  have hsplit : ∫ y, v y * w y = (∫ y, v y * (w y - wl y)) + ∫ y, v y * wl y := by
    have h := integral_add i1 i2
    have e : ∀ y, v y * w y = v y * (w y - wl y) + v y * wl y := fun y => by ring
    simp_rw [e]; exact h
  have hfirst : ∫ y, v y * (w y - wl y) ≤
      33 / 16 * (∫ y, |w y - wl y|) + ∫ y, (1 - u y ^ 2) ^ 2 := by
    have hm' := integral_mono i1 (i3.add i4) (fun y => by
      have h1 : |w y - wl y| ≤ 1 := by
        have := abs_sub (w y) (wl y); linarith [hwB y, hwlB y]
      have h2 : |v y| ≤ 33 / 16 + (1 - u y ^ 2) ^ 2 := ko_pt_abs_mean hm1
      have h3 : v y * (w y - wl y) ≤ |v y| * |w y - wl y| := by
        rw [← abs_mul]; exact le_abs_self _
      have h4 := abs_nonneg (w y - wl y)
      have h5 := sq_nonneg (1 - u y ^ 2)
      show v y * (w y - wl y) ≤ 33 / 16 * |w y - wl y| + (1 - u y ^ 2) ^ 2
      nlinarith)
    have h34 := integral_add i3 i4
    have hcm : ∫ y, 33 / 16 * |w y - wl y| = 33 / 16 * ∫ y, |w y - wl y| :=
      integral_const_mul _ _
    calc ∫ y, v y * (w y - wl y) ≤ _ := hm'
      _ = _ := h34
      _ = _ := by rw [hcm]
  have hS : ∑ j, ∫ y, |Γw y j| ≤ n * E / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hℓS := mul_le_mul_of_nonneg_left hS hℓ.le
  have hpen : 12 / δ ^ 2 * ∫ y, (1 - u y ^ 2) ^ 2 ≤ 24 / δ ^ 2 * E := by
    have := mul_le_mul_of_nonneg_left hpot (by positivity : (0 : ℝ) ≤ 12 / δ ^ 2)
    linarith [show 12 / δ ^ 2 * (2 * E) = 24 / δ ^ 2 * E by ring]
  have k2 : 33 / 16 * (∫ y, |w y - wl y|) ≤ 33 / 16 * (ℓ * (n * E / ε)) := by linarith
  have e1 : 33 / 16 * (ℓ * (n * E / ε)) = 33 / 16 * ℓ * n * E / ε := by ring
  have e2 : (24 / δ ^ 2 + 2) * E = 24 / δ ^ 2 * E + 2 * E := by ring
  linarith

/-- **Kohn–Otto coarsening bound for a general mean** `m ∈ (-1, 1)` on the `d`-torus, given the
dissipation inequality, with `κ = ε (1-|m|)² / (374 d²)`. The derivatives are two-sided at the
endpoints and `E` is continuous on `ℝ`; `chTorus_coarsening_mean_Icc` takes derivatives within
`[0, T]` instead. -/
theorem chTorus_coarsening_mean [Nonempty d] {ε m T : ℝ} (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = m)
    (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  set n : ℝ := (Fintype.card d : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hδ : 0 < 1 - |m| := by linarith
  set κ : ℝ := ε * (1 - |m|) ^ 2 / (374 * n ^ 2) with hκ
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
    have hsm : E t ≤ (1 - |m|) ^ 3 / 208 := (hanti hzero ht ht.1).trans hSmall
    have hI := chTorus_energy_length_interpolation_mean hε hm (u t) (γ t) (hu t ht) (hγ t ht)
      (hGrad t ht) (hMean t ht) hsm
    have hEL : 0 ≤ E t * L t :=
      mul_nonneg (chTorusEnergy_nonneg _ _ _) (Real.sqrt_nonneg _)
    have hsq : κ ^ 2 ≤ (E t * L t) ^ 2 := by
      have h1 : κ ^ 2 * (139876 * n ^ 4) = ε ^ 2 * (1 - |m|) ^ 4 := by
        rw [hκ]; field_simp; ring
      have h2 : 139392 * n ^ 3 ≤ 139876 * n ^ 4 := by
        nlinarith [pow_pos (by linarith : (0:ℝ) < n) 3]
      have h3 : 0 < 139876 * n ^ 4 := by positivity
      have h4 : κ ^ 2 * (139876 * n ^ 4) ≤ (E t * L t) ^ 2 * (139876 * n ^ 4) := by
        rw [h1]
        calc ε ^ 2 * (1 - |m|) ^ 4 ≤ 139392 * n ^ 3 * (E t * L t) ^ 2 := hI
          _ ≤ 139876 * n ^ 4 * (E t * L t) ^ 2 := by gcongr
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

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions of mean** `m ∈ (-1, 1)` on
the `d`-torus: the dissipation identity, mass conservation, the `Ḣ⁻¹` velocity and the
differentiability of the `Ḣ⁻¹` length are derived; existence and regularity of the solution are
hypotheses. All-time version: the solution hypotheses quantify over every `t : ℝ` (eternal
solutions); the headline finite-time version is `chTorus_coarsening_cahnHilliard_mean_Icc`. -/
theorem chTorus_coarsening_cahnHilliard_mean [DecidableEq d] [Nonempty d] {ε m T : ℝ}
    (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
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
    (hMean : ∫ y, u 0 y = m)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hsec : ∀ (G : ℝ → UnitAddTorus d → ℝ),
      (Continuous fun p : ℝ × UnitAddTorus d => G p.1 p.2) → ∀ s, Continuous (G s) :=
    fun G hG s => hG.comp (continuous_const.prodMk continuous_id)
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
  have hanti : Antitone fun t => chTorusEnergy ε (u t) (γ t) :=
    antitone_of_hasDerivAt_nonpos (f' := fun t => -torusHMinusOneNorm (w t) ^ 2) hE fun t => by
      show -torusHMinusOneNorm (w t) ^ 2 ≤ (0 : ℝ)
      have := sq_nonneg (torusHMinusOneNorm (w t)); linarith
  have hmean : ∀ t, ∫ y, u t y = m := fun t =>
    (chTorus_mean_conserved u w ζ M hu hw hζ hM hTime hDivMu hCH t).trans hMean
  have hδ : 0 < 1 - |m| := by linarith
  have hLpos : ∀ t ∈ Icc 0 T, torusHMinusOneNorm (u t) ≠ 0 := by
    intro t ht hzero
    have hI := chTorus_energy_length_interpolation_mean hε hm (u t) (γ t) (hsec u hu t) (hγ t)
      (hGrad t) (hmean t) ((hanti ht.1).trans hSmall)
    rw [hzero, mul_zero] at hI
    have : 0 < ε ^ 2 * (1 - |m|) ^ 4 := by positivity
    norm_num at hI
    linarith
  have hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t))
      (torusHMinusOneInner (u t) (w t) / torusHMinusOneNorm (u t)) t := fun t ht =>
    torusHMinusOneNorm_hasDerivAt u w t (hsec u hu) (hsec w hw t)
      (torusHMinusOneNorm_slope_tendsto u w t hu hw hTime) (hLpos t ht)
  exact chTorus_coarsening_mean hε hm hT u γ (fun t => -torusHMinusOneNorm (w t) ^ 2)
    (fun t => torusHMinusOneInner (u t) (w t) / torusHMinusOneNorm (u t))
    (fun t _ => hsec u hu t) (fun t _ => hγ t) (fun t _ => hGrad t) (fun t _ => hmean t)
    (continuous_iff_continuousAt.2 fun t => (hE t).continuousAt) (fun t _ => hE t) hLd
    (fun t ht => gradientFlow_dissipation u w t _ _ (hsec u hu) (hsec w hw t)
      (torusHMinusOneNorm_slope_tendsto u w t hu hw hTime) (hLd t ht) rfl)
    hSmall hLong

end Coelestis.Microstructure
