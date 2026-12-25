import Coelestis.Microstructure.KohnOttoTorusGeneralMean

/-!
# MK-15 · Kohn–Otto coarsening for Cahn–Hilliard solutions on a finite time interval `[0, T]`

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure,
energy `E = ∫ (ε²/2 |∇u|² + (1-u²)²/2)` (`chTorusEnergy`) and length `L = ‖u‖_{Ḣ⁻¹}`
(`torusHMinusOneNorm`). A smooth Cahn–Hilliard solution (constant mobility, double well
`W(u) = (1-u²)²/2`) is given, as in `KohnOttoTorusDissipation`, by fields `u, w = ∂ₜu`,
`γⱼ = ∂ⱼu`, `Hⱼ = ∂ⱼγⱼ`, `μ = -ε² Σⱼ Hⱼ + 2u³ - 2u`, `ζⱼ = ∂ⱼμ`, `Mⱼ = ∂ⱼζⱼ` and the equation
`∂ₜu = Σⱼ Mⱼ = Δμ`.

**Time domain.** Every hypothesis on the solution is required only for `t ∈ [0, T]`:
* `u`, `w = ∂ₜu` and `H` are jointly continuous on `[0, T] × 𝕋ᵈ` (`ContinuousOn`);
* `∂ₜu = w` holds as a derivative within `[0, T]`, so it is one-sided at `t = 0` and `t = T`
  (`HasDerivWithinAt … (Icc 0 T)`);
* the spatial relations, the chemical potential and the equation hold for `t ∈ [0, T]` only.
This is the forward evolution of initial data on a finite interval. The Cahn–Hilliard equation is
not backward-solvable, so the earlier all-time theorems (`chTorus_coarsening_cahnHilliard`,
`chTorus_coarsening_cahnHilliard_smooth`, `chTorus_coarsening_cahnHilliard_mean`), whose
hypotheses quantify over all `t : ℝ`, apply only to eternal solutions; the theorems here are the
headline versions.

Results.
* `kohnOtto_integrated_energy_cube_Icc`, `kohnOtto_time_integral_sq_Icc`: the scalar ODE lemma of
  MK-25 with derivatives within `[0, T]` and the dissipation inequality only on `(0, T)`.
* `chTorus_coarsening_Icc`, `chTorus_coarsening_mean_Icc`: the abstract coarsening bounds
  (mean zero, resp. mean `m`) with derivatives of `E` and `L` within `[0, T]`; no continuity of
  `E` outside `[0, T]` is assumed.
* `chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc`: the dissipation identity
  `dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}` within `[0, T]`.
* `chTorus_mean_conserved_Icc`: conservation of the mean on `[0, T]`.
* `torusHMinusOneNorm_slope_tendsto_Icc`: `∂ₜu` is the `Ḣ⁻¹` velocity, within `[0, T]`.
* `torusHMinusOneNorm_hasDerivWithinAt`, `torusHMinusOneNorm_derivWithin_le`: derivative of the
  `Ḣ⁻¹` length within a set, and the bound `|L'| ≤ ‖v‖_{Ḣ⁻¹}`.
* `chTorus_coarsening_cahnHilliard_Icc` (zero initial mean) and
  `chTorus_coarsening_cahnHilliard_mean_Icc` (initial mean `m ∈ (-1, 1)`): **Kohn–Otto's
  coarsening bound `(∫₀ᵀ E²)³ ≥ 3κ⁴T/128` for smooth Cahn–Hilliard solutions on `[0, T]`**, with
  `κ = ε/(84 d²)`, resp. `κ = ε(1-|m|)²/(374 d²)`, once `128 L(0)³ ≤ 3κT`.

Proof sketch. The proofs of `KohnOttoTorusDissipation` and `KohnOttoTorusLengthDerivative` are
redone with slopes along the filter `𝓝[[0, T] \ {t}] t`: dominated convergence on the compact set
`[0, T] × 𝕋ᵈ`, the mean value inequality on the convex set `[0, T]`, and integration by parts
(`torus_integration_by_parts`) at each `s ∈ [0, T]`. The potential increment is written as
`W(u(s)) - W(u(t)) = (u(s) - u(t)) Q(s)` with `Q` jointly continuous. The scalar ODE lemma uses
monotonicity on `[0, T]` from continuity on `[0, T]` and derivatives in `(0, T)`; the dissipation
inequality is derived at interior times, where the slope filter is nontrivial.

Not covered: existence and regularity of Cahn–Hilliard solutions (hypotheses); other potentials and
mobilities; Kohn–Otto's constants (ours are explicit and not optimised).

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusFiniteTime :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusFiniteTime :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusFiniteTime :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Scalar ODE lemma with derivatives within `[0, T]` -/

private theorem monotoneOn_Icc_of_hasDerivWithinAt {T : ℝ} {f df : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hpos : ∀ t ∈ Ioo 0 T, 0 ≤ df t) : MonotoneOn f (Icc 0 T) := by
  have hint : ∀ t ∈ interior (Icc (0 : ℝ) T), HasDerivAt f (df t) t := fun t ht =>
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
  · exact fun t ht => (hd t ht).continuousWithinAt
  · exact fun t ht => (hint t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hint t ht).deriv]
    rw [interior_Icc] at ht
    exact hpos t ht

/-- The integrated squared-energy cube bound of MK-25 with derivatives within `[0, T]` (one-sided
at the endpoints) and the dissipation inequality on `(0, T)`. -/
theorem kohnOtto_integrated_energy_cube_Icc {T : ℝ} (hT : 0 ≤ T)
    (E L A e l : ℝ → ℝ)
    (hE : ∀ t ∈ Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t)
    (hAd : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (E t ^ 2) (Icc 0 T) t)
    (hA₀ : A 0 = 0) :
    L 0 ^ 3 + 3 * T / 16 ≤ (A T + L 0) ^ 3 := by
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hL₀ : 0 < L 0 := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (hE 0 hzero).le hn
    linarith [hinterp 0 hzero]
  have hAmono := monotoneOn_Icc_of_hasDerivWithinAt hAd (fun t _ => sq_nonneg (E t))
  have hweighted (weight t : ℝ) (ht : t ∈ Icc 0 T) :
      2 * weight * (L t - L 0) ≤
        A t + weight ^ 2 * ((E t)⁻¹ - (E 0)⁻¹) := by
    have hm : MonotoneOn (fun s => A s + weight ^ 2 * (E s)⁻¹ - 2 * weight * L s)
        (Icc 0 T) := by
      apply monotoneOn_Icc_of_hasDerivWithinAt
        (df := fun s => E s ^ 2 + weight ^ 2 * (-e s / E s ^ 2) - 2 * weight * l s)
      · intro s hs
        exact ((hAd s hs).add (((hEd s hs).inv (hE s hs).ne').const_mul (weight ^ 2))).sub
          ((hLd s hs).const_mul (2 * weight))
      · intro s hs
        have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hbound : l s ^ 2 ≤ -e s := hdiss s hs
        have hcoeff : 0 ≤ weight ^ 2 / E s ^ 2 := by positivity
        have hscaled := mul_nonneg hcoeff (sub_nonneg.mpr hbound)
        have hsquare := sq_nonneg (E s - weight * l s / E s)
        have hcalc : (E s - weight * l s / E s) ^ 2 +
            (weight ^ 2 / E s ^ 2) * (-e s - l s ^ 2) =
            E s ^ 2 + weight ^ 2 * (-e s / E s ^ 2) - 2 * weight * l s := by
          field_simp [(hE s hsI).ne']
          ring
        rw [← hcalc]
        exact add_nonneg hsquare hscaled
    have hb := hm hzero ht ht.1
    dsimp only at hb
    linarith
  have hAE (t : ℝ) (ht : t ∈ Icc 0 T) : (1 / 4 : ℝ) ≤ (A t + L 0) * E t := by
    have hAt : 0 ≤ A t := by simpa [hA₀] using hAmono hzero ht ht.1
    have hprod := hinterp t ht
    by_cases hL : L t ≤ 2 * L 0
    · have hle := mul_le_mul_of_nonneg_left hL (hE t ht).le
      nlinarith [mul_nonneg hAt (hE t ht).le]
    · let d := L t - L 0
      have hlarge := hweighted (E t * d) t ht
      have hdrop : (E t)⁻¹ - (E 0)⁻¹ ≤ (E t)⁻¹ := by
        linarith [inv_nonneg.mpr (hE 0 hzero).le]
      have hext := mul_le_mul_of_nonneg_left hdrop (sq_nonneg (E t * d))
      have hcancel : (E t * d) ^ 2 * (E t)⁻¹ = E t * d ^ 2 := by
        field_simp [(hE t ht).ne']
      rw [hcancel] at hext
      change 2 * (E t * d) * d ≤ _ at hlarge
      have hAd' : E t * d ^ 2 ≤ A t := by nlinarith
      have hd : (1 / 2 : ℝ) ≤ E t * d := by
        have hhalf : L t ≤ 2 * d := by dsimp [d]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hhalf (hE t ht).le]
      have hsq : (1 / 4 : ℝ) ≤ (E t * d) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ E t * d + 1 / 2)]
      have hbound := mul_le_mul_of_nonneg_right hAd' (hE t ht).le
      nlinarith [mul_nonneg hL₀.le (hE t ht).le]
  have hmono : MonotoneOn (fun t => (A t + L 0) ^ 3 - 3 / 16 * t) (Icc 0 T) := by
    apply monotoneOn_Icc_of_hasDerivWithinAt
      (df := fun t => 3 * (A t + L 0) ^ 2 * E t ^ 2 - 3 / 16)
    · intro t ht
      have h := (((hAd t ht).add_const (L 0)).pow 3).sub
        (((hasDerivAt_id t).const_mul (3 / 16 : ℝ)).hasDerivWithinAt (s := Icc 0 T))
      refine h.congr_deriv ?_
      norm_num
    · intro t ht
      have hp := hAE t (Ioo_subset_Icc_self ht)
      have hs := mul_nonneg (sub_nonneg.mpr hp)
        (by linarith : 0 ≤ (A t + L 0) * E t + 1 / 4)
      nlinarith only [hs]
  have hbound := hmono hzero (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩) hT
  dsimp only at hbound
  rw [hA₀, zero_add, mul_zero, sub_zero] at hbound
  linarith

/-- The long-time scalar estimate of MK-25 in terms of `∫₀ᵀ E²`, with derivatives within `[0, T]`
(one-sided at the endpoints), the dissipation inequality on `(0, T)` and no hypothesis on `E`
outside `[0, T]`. -/
theorem kohnOtto_time_integral_sq_Icc {T : ℝ} (hT : 0 ≤ T)
    (E L e l : ℝ → ℝ)
    (hE : ∀ t ∈ Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t)
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3 := by
  have hcmem : ∀ t : ℝ, max 0 (min T t) ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcid : ∀ t ∈ Icc 0 T, max 0 (min T t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hEc : ContinuousOn E (Icc 0 T) := fun t ht => (hEd t ht).continuousWithinAt
  have hEbc : Continuous fun t => E (max 0 (min T t)) :=
    hEc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcmem
  have hcont : Continuous fun t => E (max 0 (min T t)) ^ 2 := hEbc.pow 2
  let A := fun t => ∫ s in (0 : ℝ)..t, E (max 0 (min T s)) ^ 2
  have hAeq : A T = ∫ t in (0 : ℝ)..T, E t ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    simp only [hcid t ht]
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hL₀ : 0 ≤ L 0 := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (hE 0 hzero).le hn.le
    linarith [hinterp 0 hzero]
  have hA : 0 ≤ A T :=
    intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg _)
  have hAd : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (E t ^ 2) (Icc 0 T) t := by
    intro t ht
    have h := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    exact (h.congr_deriv (by simp only [hcid t ht])).hasDerivWithinAt
  have hA₀ : A 0 = 0 := by simp [A]
  rw [← hAeq]
  exact kohnOtto_integrated_energy_long_time hL₀ hA hlong
    (kohnOtto_integrated_energy_cube_Icc hT E L A e l hE hinterp hdiss hEd hLd hAd hA₀)

/-! ### Abstract coarsening bounds with derivatives within `[0, T]` -/

/-- Rescaling core: an interpolation `κ ≤ E L` along the energy sublevel and the dissipation
inequality give the cubic bound. -/
private theorem coarsening_core {T κ : ℝ} (hT : 0 ≤ T) (hκpos : 0 < κ) (E L e l : ℝ → ℝ)
    (hE0 : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hinterp : ∀ t ∈ Icc 0 T, E t ≤ E 0 → κ ≤ E t * L t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t)
    (hDiss : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
    (hLong : 128 * L 0 ^ 3 ≤ 3 * κ * T) :
    3 * κ ^ 4 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3 := by
  have hanti : AntitoneOn E (Icc 0 T) := by
    have hm := monotoneOn_Icc_of_hasDerivWithinAt (f := fun t => -E t) (df := fun t => -e t)
      (fun t ht => (hEd t ht).neg) (fun t ht => by linarith [hDiss t ht, sq_nonneg (l t)])
    intro a ha b hb hab
    have := hm ha hb hab
    simp only at this
    linarith
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hint : ∀ t ∈ Icc 0 T, κ ≤ E t * L t := fun t ht => hinterp t ht (hanti hzero ht ht.1)
  have hEpos : ∀ t ∈ Icc 0 T, 0 < E t := by
    intro t ht
    rcases eq_or_lt_of_le (hE0 t ht) with h | h
    · have := hint t ht
      rw [← h, zero_mul] at this; linarith
    · exact h
  set S : ℝ := κ * T with hS
  have hS0 : 0 ≤ S := by positivity
  have hmem : ∀ s ∈ Icc 0 S, s / κ ∈ Icc 0 T := by
    intro s hs
    refine ⟨div_nonneg hs.1 hκpos.le, ?_⟩
    rw [div_le_iff₀ hκpos]; linarith [hs.2, mul_comm κ T]
  have hmemo : ∀ s ∈ Ioo 0 S, s / κ ∈ Ioo 0 T := by
    intro s hs
    refine ⟨div_pos hs.1 hκpos, ?_⟩
    rw [div_lt_iff₀ hκpos]; linarith [hs.2, mul_comm κ T]
  have hmaps : MapsTo (fun s : ℝ => s / κ) (Icc 0 S) (Icc 0 T) := fun s hs => hmem s hs
  have hdivd : ∀ s : ℝ, HasDerivWithinAt (fun s : ℝ => s / κ) (1 / κ) (Icc 0 S) s := fun s => by
    simpa using ((hasDerivAt_id s).div_const κ).hasDerivWithinAt (s := Icc 0 S)
  have hKO := kohnOtto_time_integral_sq_Icc hS0 (fun s => E (s / κ) / κ) (fun s => L (s / κ))
    (fun s => e (s / κ) / κ ^ 2) (fun s => l (s / κ) / κ)
    (fun s hs => div_pos (hEpos _ (hmem s hs)) hκpos)
    (fun s hs => by
      have h := hint _ (hmem s hs)
      show 1 ≤ E (s / κ) / κ * L (s / κ)
      rw [div_mul_eq_mul_div, le_div_iff₀ hκpos]; linarith)
    (fun s hs => by
      have h := hDiss _ (hmemo s hs)
      show (l (s / κ) / κ) ^ 2 ≤ -(e (s / κ) / κ ^ 2)
      rw [div_pow, neg_div', div_le_div_iff_of_pos_right (by positivity)]
      exact h)
    (fun s hs => by
      have h := HasDerivWithinAt.comp (h := fun s : ℝ => s / κ) (h₂ := E) s
        (hEd _ (hmem s hs)) (hdivd s) hmaps
      have h' := h.div_const κ
      refine h'.congr_deriv ?_
      show e (s / κ) * (1 / κ) / κ = e (s / κ) / κ ^ 2
      field_simp)
    (fun s hs => by
      have h := HasDerivWithinAt.comp (h := fun s : ℝ => s / κ) (h₂ := L) s
        (hLd _ (hmem s hs)) (hdivd s) hmaps
      refine h.congr_deriv ?_
      show l (s / κ) * (1 / κ) = l (s / κ) / κ
      field_simp)
    (by
      show 128 * L (0 / κ) ^ 3 ≤ 3 * S
      rw [zero_div, hS]; linarith)
  have hint2 : ∫ s in (0 : ℝ)..S, (E (s / κ) / κ) ^ 2 = (∫ t in (0 : ℝ)..T, E t ^ 2) / κ := by
    have h1 : ∫ s in (0 : ℝ)..S, (E (s / κ) / κ) ^ 2 =
        (∫ s in (0 : ℝ)..S, E (s / κ) ^ 2) / κ ^ 2 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [div_pow]
    rw [h1, intervalIntegral.integral_comp_div (fun t => E t ^ 2) hκpos.ne', zero_div, hS,
      mul_div_cancel_left₀ _ hκpos.ne', smul_eq_mul]
    field_simp
  rw [hint2, div_pow] at hKO
  rw [le_div_iff₀ (by positivity)] at hKO
  have e2 : 3 * S / 128 * κ ^ 3 = 3 * κ ^ 4 * T / 128 := by rw [hS]; ring
  rw [e2] at hKO
  exact hKO

private theorem kappa_le_zero_mean {ε n x : ℝ} (hε : 0 < ε) (hn1 : 1 ≤ n) (hx : 0 ≤ x)
    (hI : ε ^ 2 ≤ 6936 * n ^ 3 * x ^ 2) : ε / (84 * n ^ 2) ≤ x := by
  have hn0 : 0 < n := by linarith
  have hκpos : 0 < ε / (84 * n ^ 2) := div_pos hε (mul_pos (by norm_num) (pow_pos hn0 2))
  have h1 : (ε / (84 * n ^ 2)) ^ 2 * (7056 * n ^ 4) = ε ^ 2 := by field_simp; ring
  have h2 : 6936 * n ^ 3 ≤ 7056 * n ^ 4 := by nlinarith [pow_pos hn0 3]
  have h3 : 0 < 7056 * n ^ 4 := by positivity
  have h4 : (ε / (84 * n ^ 2)) ^ 2 * (7056 * n ^ 4) ≤ x ^ 2 * (7056 * n ^ 4) := by
    rw [h1]
    calc ε ^ 2 ≤ 6936 * n ^ 3 * x ^ 2 := hI
      _ ≤ 7056 * n ^ 4 * x ^ 2 := by gcongr
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hκpos.le hx (by norm_num)).1 (le_of_mul_le_mul_right h4 h3)

private theorem kappa_le_mean {ε n δ x : ℝ} (hε : 0 < ε) (hn1 : 1 ≤ n) (hδ : 0 < δ) (hx : 0 ≤ x)
    (hI : ε ^ 2 * δ ^ 4 ≤ 139392 * n ^ 3 * x ^ 2) : ε * δ ^ 2 / (374 * n ^ 2) ≤ x := by
  have hn0 : 0 < n := by linarith
  have hκpos : 0 < ε * δ ^ 2 / (374 * n ^ 2) :=
    div_pos (mul_pos hε (pow_pos hδ 2)) (mul_pos (by norm_num) (pow_pos hn0 2))
  have h1 : (ε * δ ^ 2 / (374 * n ^ 2)) ^ 2 * (139876 * n ^ 4) = ε ^ 2 * δ ^ 4 := by
    field_simp; ring
  have h2 : 139392 * n ^ 3 ≤ 139876 * n ^ 4 := by nlinarith [pow_pos hn0 3]
  have h3 : 0 < 139876 * n ^ 4 := by positivity
  have h4 : (ε * δ ^ 2 / (374 * n ^ 2)) ^ 2 * (139876 * n ^ 4) ≤ x ^ 2 * (139876 * n ^ 4) := by
    rw [h1]
    calc ε ^ 2 * δ ^ 4 ≤ 139392 * n ^ 3 * x ^ 2 := hI
      _ ≤ 139876 * n ^ 4 * x ^ 2 := by gcongr
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hκpos.le hx (by norm_num)).1 (le_of_mul_le_mul_right h4 h3)

variable {d : Type} [Fintype d]

/-- **Kohn–Otto coarsening bound** (mean zero) on `[0, T]`: as `chTorus_coarsening`, with the
derivatives of `E` and `L` taken within `[0, T]` (one-sided at the endpoints) and no hypothesis
on `E` outside `[0, T]`. -/
theorem chTorus_coarsening_Icc [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hEd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => torusHMinusOneNorm (u t)) (l t) (Icc 0 T) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hn1 : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  refine coarsening_core hT (by positivity) (fun t => chTorusEnergy ε (u t) (γ t))
    (fun t => torusHMinusOneNorm (u t)) e l (fun t _ => chTorusEnergy_nonneg _ _ _) ?_ hEd hLd
    (fun t ht => hDiss t (Ioo_subset_Icc_self ht)) hLong
  intro t ht hle
  exact kappa_le_zero_mean hε hn1 (mul_nonneg (chTorusEnergy_nonneg _ _ _) (Real.sqrt_nonneg _))
    (chTorus_energy_length_interpolation hε (u t) (γ t) (hu t ht) (hγ t ht) (hGrad t ht)
      (hMean t ht) (hle.trans hSmall))

/-- **Kohn–Otto coarsening bound for a general mean** `m ∈ (-1, 1)` on `[0, T]`: as
`chTorus_coarsening_mean`, with derivatives within `[0, T]` and no hypothesis on `E` outside
`[0, T]`. -/
theorem chTorus_coarsening_mean_Icc [Nonempty d] {ε m T : ℝ} (hε : 0 < ε) (hm : |m| < 1)
    (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = m)
    (hEd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => torusHMinusOneNorm (u t)) (l t) (Icc 0 T) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hn1 : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hδ : 0 < 1 - |m| := by linarith
  refine coarsening_core hT (by positivity) (fun t => chTorusEnergy ε (u t) (γ t))
    (fun t => torusHMinusOneNorm (u t)) e l (fun t _ => chTorusEnergy_nonneg _ _ _) ?_ hEd hLd
    (fun t ht => hDiss t (Ioo_subset_Icc_self ht)) hLong
  intro t ht hle
  exact kappa_le_mean hε hn1 hδ (mul_nonneg (chTorusEnergy_nonneg _ _ _) (Real.sqrt_nonneg _))
    (chTorus_energy_length_interpolation_mean hε hm (u t) (γ t) (hu t ht) (hγ t ht) (hGrad t ht)
      (hMean t ht) (hle.trans hSmall))

/-! ### Cahn–Hilliard flow on `[0, T]` -/

private theorem torus_integrable {f : UnitAddTorus d → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fintype d] in
private theorem slice_continuous {X : Type} [TopologicalSpace X] {T : ℝ}
    (G : ℝ → UnitAddTorus d → X)
    (hG : ContinuousOn (fun p : ℝ × UnitAddTorus d => G p.1 p.2) (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc 0 T) : Continuous (G s) :=
  hG.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hs, mem_univ y⟩)

omit [Fintype d] in
private theorem slice_continuousWithinAt {T : ℝ} (G : ℝ → UnitAddTorus d → ℝ)
    (hG : ContinuousOn (fun p : ℝ × UnitAddTorus d => G p.1 p.2) (Icc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (y : UnitAddTorus d) :
    ContinuousWithinAt (fun s => G s y) (Icc 0 T) t := by
  have hf : ContinuousWithinAt (fun s : ℝ => (s, y)) (Icc 0 T) t :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have h := ContinuousWithinAt.comp (g := fun p : ℝ × UnitAddTorus d => G p.1 p.2)
    (f := fun s : ℝ => (s, y)) (s := Icc 0 T) (t := Icc 0 T ×ˢ univ)
    (hG (t, y) ⟨ht, mem_univ y⟩) hf (fun s hs => ⟨hs, mem_univ y⟩)
  exact h

omit [Fintype d] in
/-- Mean value bound for time increments on `[0, T]`. -/
private theorem time_increment_bound_Icc {T : ℝ} (u w : ℝ → UnitAddTorus d → ℝ)
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t) :
    ∃ C, 0 ≤ C ∧ (∀ t ∈ Icc 0 T, ∀ y, |w t y| ≤ C) ∧
      ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ y, |u s y - u r y| ≤ C * |s - r| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := UnitAddTorus d))).exists_bound_of_continuousOn
    hw
  have hwt : ∀ t ∈ Icc 0 T, ∀ y, |w t y| ≤ max C 0 := fun t ht y =>
    (by simpa [Real.norm_eq_abs] using hC (t, y) ⟨ht, mem_univ _⟩ : |w t y| ≤ C).trans
      (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, hwt, fun s hs r hr y => ?_⟩
  have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => u s y) (f' := fun s => w s y)
    (fun s hs => hTime s hs y) (fun s hs => by rw [Real.norm_eq_abs]; exact hwt s hs y) hr hs
  simpa [Real.norm_eq_abs] using this

/-- Derivative within `[0, T]` at `t` of `s ↦ ∫ (u(s) - u(t)) K(s)`. -/
private theorem hasDerivWithinAt_increment_integral_Icc {T : ℝ} (u w K : ℝ → UnitAddTorus d → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hK : ContinuousOn (fun p : ℝ × UnitAddTorus d => K p.1 p.2) (Icc 0 T ×ˢ univ))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => ∫ y, (u s y - u t y) * K s y) (∫ y, w t y * K t y) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨C, hC0, -, hC⟩ := time_increment_bound_Icc u w hw hTime
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod (isCompact_univ (X := UnitAddTorus d))).exists_bound_of_continuousOn
    hK
  have e : ∀ s : ℝ, slope (fun s => ∫ y, (u s y - u t y) * K s y) t s =
      ∫ y, ((s - t)⁻¹ * (u s y - u t y)) * K s y := by
    intro s
    simp only [slope_def_module, sub_self, zero_mul, integral_zero, sub_zero, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  refine Tendsto.congr (fun s => (e s).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * D) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((continuous_const.mul ((slice_continuous u hu hs.1).sub (slice_continuous u hu ht))).mul
      (slice_continuous K hK hs.1)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun y => ?_
    have hne : s - t ≠ 0 := sub_ne_zero.2 hs.2
    have hq : |(s - t)⁻¹ * (u s y - u t y)| ≤ C := by
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hne), mul_comm]
      exact hC s hs.1 t ht y
    have hk : |K s y| ≤ D := by simpa [Real.norm_eq_abs] using hD (s, y) ⟨hs.1, mem_univ _⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hq hk (abs_nonneg _) hC0
  · refine Eventually.of_forall fun y => ?_
    have h1 := hasDerivWithinAt_iff_tendsto_slope.1 (hTime t ht y)
    have h2 : Tendsto (fun s => K s y) (𝓝[Icc 0 T \ {t}] t) (𝓝 (K t y)) :=
      (slice_continuousWithinAt K hK ht y).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
    refine (h1.mul h2).congr fun s => ?_
    simp only [slope_def_module, smul_eq_mul]

variable [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
private theorem torusProj_add (x y : d → ℝ) : torusProj (x + y) = torusProj x + torusProj y := by
  funext i; simp [torusProj]

omit [Fintype d] [DecidableEq d] in
private theorem torusProj_surj : Function.Surjective (torusProj (d := d)) := by
  intro y
  refine ⟨fun i => (QuotientAddGroup.mk_surjective (y i)).choose, funext fun i => ?_⟩
  exact (QuotientAddGroup.mk_surjective (y i)).choose_spec

/-- Coordinate partials from the full line derivative. -/
private theorem torusPartial_of_lineDeriv (f : UnitAddTorus d → ℝ) (g : UnitAddTorus d → d → ℝ)
    (hGrad : ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => f (torusProj (x + s • v))) (∑ j, g (torusProj x) j * v j) 0)
    (j : d) : TorusPartial f (fun y => g y j) j := by
  intro y
  obtain ⟨x, rfl⟩ := torusProj_surj y
  have h := hGrad x (Pi.single j 1)
  have e : (fun s : ℝ => f (torusProj (x + s • (Pi.single j 1 : d → ℝ)))) =
      fun s => f (torusProj x + torusProj (Pi.single j s)) := by
    funext s
    have hs : s • (Pi.single j 1 : d → ℝ) = Pi.single j s := by
      funext i; by_cases hij : i = j <;> simp [hij]
    rw [hs, torusProj_add]
  rw [e] at h
  refine h.congr_deriv ?_
  simp [Pi.single_apply]

/-- **Energy dissipation identity on `[0, T]`** for smooth Cahn–Hilliard solutions on the torus:
`dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}` as a derivative within `[0, T]` (one-sided at the endpoints), with all
hypotheses on the solution required only for `t ∈ [0, T]`. -/
theorem chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc (ε T : ℝ) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGradU : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (u t) (fun y => γ t y j) j)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => chTorusEnergy ε (u s) (γ s)) (-torusHMinusOneNorm (w t) ^ 2)
      (Icc 0 T) t := by
  have hus : ∀ s ∈ Icc 0 T, Continuous (u s) := fun s hs => slice_continuous u hu hs
  have hws : Continuous (w t) := slice_continuous w hw ht
  have hHj : ∀ s ∈ Icc 0 T, ∀ j, Continuous fun y => H s y j := fun s hs j =>
    (continuous_apply j).comp (slice_continuous H hH hs)
  have hγj : ∀ s ∈ Icc 0 T, ∀ j, Continuous fun y => γ s y j := fun s hs j =>
    (continuous_apply j).comp (hγ s hs)
  have hζj : ∀ j, Continuous fun y => ζ t y j := fun j => (continuous_apply j).comp (hζ t ht)
  have hMj : ∀ j, Continuous fun y => M t y j := fun j => (continuous_apply j).comp (hM t ht)
  have hut : Continuous (u t) := hus t ht
  -- the gradient term
  set G : ℝ → ℝ := fun s => ∫ y, ∑ j, γ s y j ^ 2 with hG
  set K : ℝ → UnitAddTorus d → ℝ := fun s y => ∑ j, (H s y j + H t y j) with hK
  have hKc : ContinuousOn (fun p : ℝ × UnitAddTorus d => K p.1 p.2) (Icc 0 T ×ˢ univ) := by
    simp only [hK]
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp_continuousOn hH).add
      (((continuous_apply j).comp ((slice_continuous H hH ht).comp continuous_snd)).continuousOn)
  have hGdiff : ∀ s ∈ Icc 0 T, G s = G t - ∫ y, (u s y - u t y) * K s y := by
    intro s hs
    have hj : ∀ j, ∫ y, (γ s y j ^ 2 - γ t y j ^ 2) =
        -∫ y, (u s y - u t y) * (H s y j + H t y j) := by
      intro j
      have h := torus_integration_by_parts (fun y => u s y - u t y)
        (fun y => γ s y j - γ t y j) (fun y => γ s y j + γ t y j) (fun y => H s y j + H t y j) j
        ((hus s hs).sub hut) ((hγj s hs j).sub (hγj t ht j)) ((hγj s hs j).add (hγj t ht j))
        ((hHj s hs j).add (hHj t ht j)) (fun y => (hGradU s hs j y).sub (hGradU t ht j y))
        (fun y => (hHess s hs j y).add (hHess t ht j y))
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only; ring
    have hI : ∀ r ∈ Icc 0 T, Integrable fun y => ∑ j, γ r y j ^ 2 := fun r hr =>
      torus_integrable (continuous_finsetSum _ fun j _ => (hγj r hr j).pow 2)
    have e1 : G s - G t = ∑ j, ∫ y, (γ s y j ^ 2 - γ t y j ^ 2) := by
      simp only [hG]
      rw [← integral_sub (hI s hs) (hI t ht),
        ← integral_finsetSum (f := fun j y => γ s y j ^ 2 - γ t y j ^ 2) _ fun j _ =>
          torus_integrable (((hγj s hs j).pow 2).sub ((hγj t ht j).pow 2))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [Finset.sum_sub_distrib]
    have e2 : ∫ y, (u s y - u t y) * K s y =
        ∑ j, ∫ y, (u s y - u t y) * (H s y j + H t y j) := by
      simp only [hK, Finset.mul_sum]
      exact integral_finsetSum (f := fun j y => (u s y - u t y) * (H s y j + H t y j)) _
        fun j _ => torus_integrable (((hus s hs).sub hut).mul ((hHj s hs j).add (hHj t ht j)))
    have e3 : G s - G t = -∫ y, (u s y - u t y) * K s y := by
      rw [e1, e2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hj j
    linarith
  have hGd : HasDerivWithinAt G (-(∫ y, w t y * K t y)) (Icc 0 T) t := by
    have h := (hasDerivWithinAt_const t (Icc 0 T) (G t)).sub
      (hasDerivWithinAt_increment_integral_Icc u w K ht hu hw hKc hTime)
    rw [zero_sub] at h
    exact h.congr_of_mem (fun s hs => hGdiff s hs) ht
  -- the potential term: `W(u(s)) - W(u(t)) = (u(s) - u(t)) Q(s)`
  set P : ℝ → ℝ := fun s => ∫ y, (1 - u s y ^ 2) ^ 2 / 2 with hP
  set Q : ℝ → UnitAddTorus d → ℝ :=
    fun s y => -(u s y + u t y) * (2 - u s y ^ 2 - u t y ^ 2) / 2 with hQ
  have hut2 : ContinuousOn (fun p : ℝ × UnitAddTorus d => u t p.2) (Icc 0 T ×ˢ univ) :=
    (hut.comp continuous_snd).continuousOn
  have hQc : ContinuousOn (fun p : ℝ × UnitAddTorus d => Q p.1 p.2) (Icc 0 T ×ˢ univ) := by
    simp only [hQ]
    exact (((hu.add hut2).neg).mul ((continuousOn_const.sub (hu.pow 2)).sub (hut2.pow 2))).div_const 2
  have hPdiff : ∀ s ∈ Icc 0 T, P s = P t + ∫ y, (u s y - u t y) * Q s y := by
    intro s hs
    have hW : ∀ r ∈ Icc 0 T, Integrable fun y => (1 - u r y ^ 2) ^ 2 / 2 := fun r hr =>
      torus_integrable (((continuous_const.sub ((hus r hr).pow 2)).pow 2).div_const 2)
    have e : ∫ y, (u s y - u t y) * Q s y = P s - P t := by
      simp only [hP]
      rw [← integral_sub (hW s hs) (hW t ht)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hQ]; ring
    linarith
  have hPd : HasDerivWithinAt P (∫ y, w t y * Q t y) (Icc 0 T) t := by
    have h := (hasDerivWithinAt_const t (Icc 0 T) (P t)).add
      (hasDerivWithinAt_increment_integral_Icc u w Q ht hu hw hQc hTime)
    rw [zero_add] at h
    exact h.congr_of_mem (fun s hs => hPdiff s hs) ht
  have hEeq : ∀ s ∈ Icc 0 T, chTorusEnergy ε (u s) (γ s) = ε ^ 2 / 2 * G s + P s := by
    intro s hs
    simp only [chTorusEnergy, hG, hP]
    rw [integral_add, integral_const_mul]
    · exact (torus_integrable (continuous_finsetSum _ fun j _ => (hγj s hs j).pow 2)).const_mul _
    · exact torus_integrable (((continuous_const.sub ((hus s hs).pow 2)).pow 2).div_const 2)
  have hd := ((hGd.const_mul (ε ^ 2 / 2)).add hPd).congr_of_mem (fun s hs => hEeq s hs) ht
  refine hd.congr_deriv ?_
  have hKt : ∀ y, K t y = 2 * ∑ j, H t y j := fun y => by
    simp only [hK]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hKt' : Continuous (K t) := slice_continuous K hKc ht
  have hQt' : Continuous (Q t) := slice_continuous Q hQc ht
  have hwμ : ∫ y, w t y * μ t y = ε ^ 2 / 2 * -(∫ y, w t y * K t y) +
      ∫ y, w t y * Q t y := by
    rw [← integral_neg, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hChem t ht, hKt, hQ]; ring
    · exact torus_integrable (continuous_const.mul (hws.mul hKt').neg)
    · exact torus_integrable (hws.mul hQt')
  have hwμ2 : ∫ y, w t y * μ t y = -∫ y, ∑ j, ζ t y j ^ 2 := by
    have e : ∀ y, w t y * μ t y = ∑ j, M t y j * μ t y := fun y => by
      rw [hCH t ht, Finset.sum_mul]
    simp_rw [e]
    rw [integral_finsetSum (f := fun j y => M t y j * μ t y) _ fun j _ =>
        torus_integrable ((hMj j).mul (hμ t ht)),
      integral_finsetSum (f := fun j y => ζ t y j ^ 2) _ fun j _ => torus_integrable ((hζj j).pow 2),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [torus_integration_by_parts (fun y => ζ t y j) (fun y => M t y j) (μ t)
      (fun y => ζ t y j) j (hζj j) (hMj j) (hμ t ht) (hζj j) (hDivMu t ht j) (hGradMu t ht j)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  have hnorm : torusHMinusOneNorm (w t) ^ 2 = ∫ y, ∑ j, ζ t y j ^ 2 := by
    have e : w t = fun y => ∑ j, M t y j := funext fun y => hCH t ht y
    rw [e]
    exact torusHMinusOneNorm_sq_laplacian (μ t) (ζ t) (M t) (hμ t ht) (hζ t ht) (hM t ht)
      (hGradMu t ht) (hDivMu t ht)
  rw [hnorm, ← hwμ2, hwμ]

/-- **Mass conservation on `[0, T]`** for smooth Cahn–Hilliard solutions on the torus. -/
theorem chTorus_mean_conserved_Icc (T : ℝ) (u w : ℝ → UnitAddTorus d → ℝ)
    (ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ y, u t y = ∫ y, u 0 y := by
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => ∫ y, u r y) 0 (Icc 0 T) s := by
    intro s hs
    have h := hasDerivWithinAt_increment_integral_Icc u w (fun _ _ => (1 : ℝ)) hs hu hw
      continuousOn_const hTime
    have h0 : ∫ y, w s y * 1 = 0 := by
      simp only [mul_one]
      simp_rw [hCH s hs]
      rw [integral_finsetSum (f := fun j y => M s y j) _ fun j _ =>
        torus_integrable ((continuous_apply j).comp (hM s hs))]
      exact Finset.sum_eq_zero fun j _ => integral_torusPartial_eq_zero _ _ j
        ((continuous_apply j).comp (hζ s hs)) ((continuous_apply j).comp (hM s hs)) (hDivMu s hs j)
    rw [h0] at h
    have h2 := h.add (hasDerivWithinAt_const s (Icc 0 T) (∫ y, u s y))
    rw [add_zero] at h2
    refine h2.congr_of_mem (fun r hr => ?_) hs
    simp only [Pi.add_apply, mul_one]
    rw [integral_sub (torus_integrable (slice_continuous u hu hr))
      (torus_integrable (slice_continuous u hu hs))]
    ring
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => ∫ y, u r y) (f' := fun _ => (0 : ℝ)) (C := 0) hd (fun _ _ => by simp) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

omit [DecidableEq d] in
/-- On `[0, T]`, the pointwise time derivative of a jointly continuous path is its velocity in the
`Ḣ⁻¹` sense, along the slope filter within `[0, T]`. -/
theorem torusHMinusOneNorm_slope_tendsto_Icc (T : ℝ) (u w : ℝ → UnitAddTorus d → ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t) :
    Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - w t y))
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
  obtain ⟨C, hC0, hwt, hC⟩ := time_increment_bound_Icc u w hw hTime
  have hcont : ∀ s ∈ Icc 0 T, Continuous fun y => (u s y - u t y) / (s - t) - w t y :=
    fun s hs => (((slice_continuous u hu hs).sub (slice_continuous u hu ht)).div_const _).sub
      (slice_continuous w hw ht)
  have hL2 : Tendsto (fun s => ∫ y, ((u s y - u t y) / (s - t) - w t y) ^ 2)
      (𝓝[Icc 0 T \ {t}] t) (𝓝 (∫ _y : UnitAddTorus d, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * C) ^ 2) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((hcont s hs.1).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun y => ?_
      have hne : s - t ≠ 0 := sub_ne_zero.2 hs.2
      have hq : |(u s y - u t y) / (s - t)| ≤ C := by
        rw [abs_div, div_le_iff₀ (abs_pos.2 hne)]
        exact hC s hs.1 t ht y
      have hd : |(u s y - u t y) / (s - t) - w t y| ≤ 2 * C := by
        have := abs_sub ((u s y - u t y) / (s - t)) (w t y)
        linarith [hwt t ht y]
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    · refine Eventually.of_forall fun y => ?_
      have h1 := hasDerivWithinAt_iff_tendsto_slope.1 (hTime t ht y)
      have h2 : Tendsto (fun s => ((u s y - u t y) / (s - t) - w t y) ^ 2) (𝓝[Icc 0 T \ {t}] t)
          (𝓝 ((w t y - w t y) ^ 2)) := by
        refine ((h1.sub tendsto_const_nhds).pow 2).congr fun s => ?_
        simp only [slope_def_module, smul_eq_mul, div_eq_inv_mul]
      simpa using h2
  simp only [integral_zero] at hL2
  have hsq : Tendsto (fun s => Real.sqrt (∫ y, ((u s y - u t y) / (s - t) - w t y) ^ 2))
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hL2
    simpa only [Function.comp_def, Real.sqrt_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun s => by
    unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _) ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact torusHMinusOneNorm_le_sqrt_integral_sq _ (hcont s hs.1)

omit [DecidableEq d] in
private theorem norm_neg' (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    torusHMinusOneNorm (fun y => -f y) = torusHMinusOneNorm f := by
  have h := torusHMinusOneNorm_smul f hf (-1)
  simp only [neg_one_mul, abs_neg, abs_one, one_mul] at h
  exact h

omit [DecidableEq d] in
/-- Reverse triangle inequality for `‖·‖_{Ḣ⁻¹}`. -/
private theorem norm_sub_ge' (f g : UnitAddTorus d → ℝ) (hf : Continuous f) (hg : Continuous g) :
    |torusHMinusOneNorm f - torusHMinusOneNorm g| ≤ torusHMinusOneNorm (fun y => f y - g y) := by
  have h1 := torusHMinusOneNorm_add_le (fun y => f y - g y) g (hf.sub hg) hg
  have h2 := torusHMinusOneNorm_add_le (fun y => g y - f y) f (hg.sub hf) hf
  simp only [sub_add_cancel] at h1 h2
  have e : torusHMinusOneNorm (fun y => g y - f y) = torusHMinusOneNorm (fun y => f y - g y) := by
    have := norm_neg' (fun y => f y - g y) (hf.sub hg)
    rw [← this]; congr 1; funext y; ring
  rw [e] at h2
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq d] in
/-- **Derivative of the `Ḣ⁻¹` length within a set** `S`, along a path with `Ḣ⁻¹` velocity within
`S`, where the length is nonzero: `⟨u(t), v(t)⟩_{Ḣ⁻¹} / ‖u(t)‖_{Ḣ⁻¹}`. -/
theorem torusHMinusOneNorm_hasDerivWithinAt (u v : ℝ → UnitAddTorus d → ℝ) (S : Set ℝ) {t : ℝ}
    (hu : ∀ s ∈ S, Continuous (u s)) (ht : t ∈ S) (hv : Continuous (v t))
    (hVel : Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - v t y))
      (𝓝[S \ {t}] t) (𝓝 0))
    (hpos : torusHMinusOneNorm (u t) ≠ 0) :
    HasDerivWithinAt (fun s => torusHMinusOneNorm (u s))
      (torusHMinusOneInner (u t) (v t) / torusHMinusOneNorm (u t)) S t := by
  have hut : Continuous (u t) := hu t ht
  set Lt := torusHMinusOneNorm (u t) with hLt
  set G := torusHMinusOneInner (u t) (v t) with hG
  set Lv := torusHMinusOneNorm (v t) with hLv
  set φ : ℝ → ℝ := fun s => torusHMinusOneNorm (fun y => u t y + (s - t) * v t y) with hφ
  set P : ℝ → ℝ := fun s => Lt ^ 2 + 2 * (s - t) * G + (s - t) ^ 2 * Lv ^ 2 with hP
  have hφP : φ = fun s => Real.sqrt (P s) := by
    funext s
    have h := torusHMinusOneNorm_sq_add_smul (u t) (v t) hut hv (s - t)
    have h0 : 0 ≤ φ s := by
      simp only [hφ]; unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _
    rw [← Real.sqrt_sq h0]
    congr 1
  have hPd : HasDerivAt P (2 * G) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h2 := ((h1.const_mul 2).mul_const G).add ((h1.pow 2).mul_const (Lv ^ 2))
    have h3 := h2.const_add (Lt ^ 2)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp
    · simp only [hP, Pi.add_apply, Pi.pow_apply]; ring
  have hPt : P t = Lt ^ 2 := by simp [hP]
  have hLt0 : 0 ≤ Lt := by rw [hLt]; unfold torusHMinusOneNorm; exact Real.sqrt_nonneg _
  have hφd : HasDerivAt φ (G / Lt) t := by
    rw [hφP]
    have h := hPd.sqrt (by rw [hPt]; exact pow_ne_zero 2 hpos)
    refine h.congr_deriv ?_
    rw [hPt, Real.sqrt_sq hLt0]
    field_simp
  have hφt : φ t = Lt := by
    simp only [hφ, sub_self, zero_mul, add_zero]
    rfl
  have hrem : HasDerivWithinAt (fun s => torusHMinusOneNorm (u s) - φ s) 0 S t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine squeeze_zero_norm' ?_ hVel
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.2 hs.2
    have hus : Continuous (u s) := hu s hs.1
    have hφs : φ s = torusHMinusOneNorm (fun y => u t y + (s - t) * v t y) := by simp only [hφ]
    simp only [slope_def_module]
    rw [hφs, hφt, ← hLt, sub_self, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hc : Continuous fun y => u t y + (s - t) * v t y := hut.add (continuous_const.mul hv)
    have hb := norm_sub_ge' (u s) (fun y => u t y + (s - t) * v t y) hus hc
    have e : (fun y => (u s y - u t y) / (s - t) - v t y) =
        fun y => (s - t)⁻¹ * (u s y - (u t y + (s - t) * v t y)) := by
      funext y; field_simp; ring
    rw [e, torusHMinusOneNorm_smul (fun y => u s y - (u t y + (s - t) * v t y)) (hus.sub hc)
      (s - t)⁻¹, abs_inv]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hsum := hφd.hasDerivWithinAt.add hrem
  rw [add_zero] at hsum
  exact hsum.congr (fun s _ => by simp) (by simp)

omit [DecidableEq d] in
/-- The derivative within `S` of the `Ḣ⁻¹` length is bounded by the `Ḣ⁻¹` norm of the velocity,
where the slope filter `𝓝[S \ {t}] t` is nontrivial. -/
theorem torusHMinusOneNorm_derivWithin_le (u v : ℝ → UnitAddTorus d → ℝ) (S : Set ℝ) {t l : ℝ}
    (hu : ∀ s ∈ S, Continuous (u s)) (ht : t ∈ S) (hv : Continuous (v t))
    (hVel : Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - v t y))
      (𝓝[S \ {t}] t) (𝓝 0))
    (hne : (𝓝[S \ {t}] t).NeBot)
    (hL : HasDerivWithinAt (fun s => torusHMinusOneNorm (u s)) l S t) :
    |l| ≤ torusHMinusOneNorm (v t) := by
  have hut : Continuous (u t) := hu t ht
  have habs := (hasDerivWithinAt_iff_tendsto_slope.1 hL).abs
  have hbound := hVel.add (tendsto_const_nhds (x := torusHMinusOneNorm (v t)))
  rw [zero_add] at hbound
  refine le_of_tendsto_of_tendsto habs hbound ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne' : s - t ≠ 0 := sub_ne_zero.2 hs.2
  have hus : Continuous (u s) := hu s hs.1
  have hq : Continuous fun y => (u s y - u t y) / (s - t) := (hus.sub hut).div_const _
  have step1 : |slope (fun s => torusHMinusOneNorm (u s)) t s| ≤
      torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t)) := by
    simp only [slope_def_module, smul_eq_mul]
    rw [abs_mul, abs_inv]
    have e : (fun y => (u s y - u t y) / (s - t)) = fun y => (s - t)⁻¹ * (u s y - u t y) := by
      funext y; ring
    rw [e, torusHMinusOneNorm_smul (fun y => u s y - u t y) (hus.sub hut), abs_inv]
    exact mul_le_mul_of_nonneg_left (norm_sub_ge' _ _ hus hut) (by positivity)
  have step2 := torusHMinusOneNorm_add_le (fun y => (u s y - u t y) / (s - t) - v t y) (v t)
    (hq.sub hv) hv
  simp only [sub_add_cancel] at step2
  show |slope (fun s => torusHMinusOneNorm (u s)) t s| ≤ _
  linarith

private theorem nhdsWithin_Icc_diff_neBot {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    (𝓝[Icc 0 T \ {t}] t).NeBot := by
  rw [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))]
  infer_instance

/-- Cahn–Hilliard core on `[0, T]`: dissipation identity, mass conservation, length derivative and
dissipation inequality, fed to the rescaling core. -/
private theorem ch_core {ε T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGradU : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (u t) (fun y => γ t y j) j)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j)
    (hinterp : ∀ t ∈ Icc 0 T, chTorusEnergy ε (u t) (γ t) ≤ chTorusEnergy ε (u 0) (γ 0) →
      ∫ y, u t y = ∫ y, u 0 y → κ ≤ chTorusEnergy ε (u t) (γ t) * torusHMinusOneNorm (u t))
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤ 3 * κ * T) :
    3 * κ ^ 4 * T / 128 ≤ (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hE : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => chTorusEnergy ε (u s) (γ s))
      (-torusHMinusOneNorm (w t) ^ 2) (Icc 0 T) t := fun t ht =>
    chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc ε T u w μ γ H ζ M hu hw hH hγ hμ hζ hM hTime
      hGradU hHess hGradMu hDivMu hChem hCH ht
  have hanti : AntitoneOn (fun t => chTorusEnergy ε (u t) (γ t)) (Icc 0 T) := by
    have hm := monotoneOn_Icc_of_hasDerivWithinAt
      (f := fun t => -chTorusEnergy ε (u t) (γ t)) (df := fun t => torusHMinusOneNorm (w t) ^ 2)
      (fun t ht => (hE t ht).neg.congr_deriv (neg_neg _)) (fun t _ => sq_nonneg _)
    intro a ha b hb hab
    have := hm ha hb hab
    simp only at this
    linarith
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hint : ∀ t ∈ Icc 0 T,
      κ ≤ chTorusEnergy ε (u t) (γ t) * torusHMinusOneNorm (u t) := fun t ht =>
    hinterp t ht (hanti hzero ht ht.1)
      (chTorus_mean_conserved_Icc T u w ζ M hu hw hζ hM hTime hDivMu hCH ht)
  have hLpos : ∀ t ∈ Icc 0 T, torusHMinusOneNorm (u t) ≠ 0 := by
    intro t ht h0
    have := hint t ht
    rw [h0, mul_zero] at this
    linarith
  have hus : ∀ s ∈ Icc 0 T, Continuous (u s) := fun s hs => slice_continuous u hu hs
  have hVel := fun t (ht : t ∈ Icc 0 T) => torusHMinusOneNorm_slope_tendsto_Icc T u w ht hu hw hTime
  have hLd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => torusHMinusOneNorm (u s))
      (torusHMinusOneInner (u t) (w t) / torusHMinusOneNorm (u t)) (Icc 0 T) t := fun t ht =>
    torusHMinusOneNorm_hasDerivWithinAt u w (Icc 0 T) hus ht (slice_continuous w hw ht)
      (hVel t ht) (hLpos t ht)
  refine coarsening_core hT hκ (fun t => chTorusEnergy ε (u t) (γ t))
    (fun t => torusHMinusOneNorm (u t)) (fun t => -torusHMinusOneNorm (w t) ^ 2)
    (fun t => torusHMinusOneInner (u t) (w t) / torusHMinusOneNorm (u t))
    (fun t _ => chTorusEnergy_nonneg _ _ _) (fun t ht _ => hint t ht) hE hLd ?_ hLong
  intro t ht
  have hI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have h := torusHMinusOneNorm_derivWithin_le u w (Icc 0 T) hus hI (slice_continuous w hw hI)
    (hVel t hI) (nhdsWithin_Icc_diff_neBot ht) (hLd t hI)
  show (torusHMinusOneInner (u t) (w t) / torusHMinusOneNorm (u t)) ^ 2 ≤
    -(-torusHMinusOneNorm (w t) ^ 2)
  rw [neg_neg, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions on `[0, T]`** (zero initial
mean) on the `d`-torus. Every hypothesis on the solution is required only for `t ∈ [0, T]`; the
time derivative is taken within `[0, T]` (one-sided at the endpoints). The dissipation identity,
conservation of the mean, the `Ḣ⁻¹` velocity, the differentiability of `L(t)` and the dissipation
inequality are derived. -/
theorem chTorus_coarsening_cahnHilliard_Icc [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = 0)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hn1 : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ch_core hT (by positivity) u w μ γ H ζ M hu hw hH hγ hμ hζ hM hTime
    (fun t ht j => torusPartial_of_lineDeriv (u t) (γ t) (hGrad t ht) j) hHess hGradMu hDivMu
    hChem hCH ?_ hLong
  intro t ht hle hmean
  exact kappa_le_zero_mean hε hn1 (mul_nonneg (chTorusEnergy_nonneg _ _ _) (Real.sqrt_nonneg _))
    (chTorus_energy_length_interpolation hε (u t) (γ t) (slice_continuous u hu ht) (hγ t ht)
      (hGrad t ht) (hmean.trans hMean) (hle.trans hSmall))

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions of mean** `m ∈ (-1, 1)` **on
`[0, T]`** on the `d`-torus. Every hypothesis on the solution is required only for `t ∈ [0, T]`;
the time derivative is taken within `[0, T]` (one-sided at the endpoints). -/
theorem chTorus_coarsening_cahnHilliard_mean_Icc [Nonempty d] {ε m T : ℝ}
    (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = m)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  have hn1 : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hδ : 0 < 1 - |m| := by linarith
  refine ch_core hT (by positivity) u w μ γ H ζ M hu hw hH hγ hμ hζ hM hTime
    (fun t ht j => torusPartial_of_lineDeriv (u t) (γ t) (hGrad t ht) j) hHess hGradMu hDivMu
    hChem hCH ?_ hLong
  intro t ht hle hmean
  exact kappa_le_mean hε hn1 hδ (mul_nonneg (chTorusEnergy_nonneg _ _ _) (Real.sqrt_nonneg _))
    (chTorus_energy_length_interpolation_mean hε hm (u t) (γ t) (slice_continuous u hu ht)
      (hγ t ht) (hGrad t ht) (hmean.trans hMean) (hle.trans hSmall))

end Coelestis.Microstructure
