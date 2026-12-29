import Coelestis.Elasticity.FrankRead
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# EA-12 · The first variation of a pinned Frank–Read arc

A planar circular dislocation segment spans two pins a distance L apart.
With half-angle θ in (0,π), the line-tension contribution is T times the
actual arc length and the work of a constant resolved glide force is
τ b times the swept area. Differentiating the resulting energy gives the
line-force balance, reproduces the static critical stress and distinguishes
the second variations of the minor and major arcs. The line tension is a
constant model parameter; this covers variations within the circular family.
-/

namespace Coelestis.Elasticity

open Set Filter MeasureTheory
open scoped Topology

/-- Circle radius of the arc subtending half-angle θ and chord length L. -/
noncomputable def frankReadArcRadius (L θ : ℝ) : ℝ :=
  L / (2 * Real.sin θ)

/-- Horizontal coordinate of the arc from angle −θ to θ. -/
noncomputable def frankReadArcX (L θ t : ℝ) : ℝ :=
  frankReadArcRadius L θ * Real.sin t

/-- Vertical coordinate of the arc on the lower side of the pinned chord. -/
noncomputable def frankReadArcY (L θ t : ℝ) : ℝ :=
  frankReadArcRadius L θ * (Real.cos θ - Real.cos t)

/-- The arc length obtained by integrating the actual Euclidean speed. -/
noncomputable def frankReadArcLength (L θ : ℝ) : ℝ :=
  ∫ t in -θ..θ, Real.sqrt ((deriv (frankReadArcX L θ) t) ^ 2 +
    (deriv (frankReadArcY L θ) t) ^ 2)

/-- The oriented swept area by the planar Green integral. The horizontal closing
chord contributes zero. -/
noncomputable def frankReadSweptArea (L θ : ℝ) : ℝ :=
  (∫ t in -θ..θ, frankReadArcX L θ t * deriv (frankReadArcY L θ) t -
    frankReadArcY L θ t * deriv (frankReadArcX L θ) t) / 2

/-- Line energy minus the work of the constant glide force. -/
noncomputable def frankReadArcEnergy (T τ b L θ : ℝ) : ℝ :=
  T * frankReadArcLength L θ - τ * b * frankReadSweptArea L θ

open Real intervalIntegral

private lemma fr_arcX_deriv (L θ t : ℝ) :
    deriv (frankReadArcX L θ) t = frankReadArcRadius L θ * cos t :=
  ((hasDerivAt_sin t).const_mul (frankReadArcRadius L θ)).deriv

private lemma fr_arcY_deriv (L θ t : ℝ) :
    deriv (frankReadArcY L θ) t = frankReadArcRadius L θ * sin t := by
  have h := (((hasDerivAt_cos t).const_sub (cos θ)).const_mul (frankReadArcRadius L θ)).deriv
  change deriv (fun y => frankReadArcRadius L θ * (cos θ - cos y)) t = _
  simpa only [neg_neg] using h

private lemma fr_radius_positive (L θ : ℝ) (hL : 0 < L) (hθ : θ ∈ Ioo 0 π) :
    0 < frankReadArcRadius L θ :=
  div_pos hL (mul_pos two_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))

private lemma fr_factor_positive (L θ : ℝ) (hL : 0 < L) (hθ : θ ∈ Ioo 0 π) :
    0 < L * (sin θ - θ * cos θ) / sin θ ^ 3 := by
  let f : ℝ → ℝ := fun x => sin x - x * cos x
  have hf : StrictMonoOn f (Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
    · dsimp only [f]
      fun_prop
    · intro x hx
      have hx' : x ∈ Ioo 0 θ := by simpa only [interior_Icc] using hx
      have hd : deriv f x = x * sin x := by
        have h := ((hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x))).deriv
        change deriv f x = _ at h
        rw [h]
        ring
      rw [hd]
      exact mul_pos hx'.1 (sin_pos_of_pos_of_lt_pi hx'.1 (hx'.2.trans hθ.2))
  have hPos : 0 < sin θ - θ * cos θ := by
    have h := hf ⟨le_rfl, hθ.1.le⟩ ⟨hθ.1.le, le_rfl⟩ hθ.1
    simpa only [f, sin_zero, zero_mul, sub_zero] using h
  exact div_pos (mul_pos hL hPos) (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) 3)

/-- The actual pinned arc reaches both pins and its arc length and swept area
are the classical circular-segment expressions. -/
theorem frankRead_arc_geometry (L θ : ℝ) (hL : 0 < L) (hθ : θ ∈ Ioo 0 Real.pi) :
    frankReadArcX L θ (-θ) = -(L / 2) ∧ frankReadArcY L θ (-θ) = 0 ∧
    frankReadArcX L θ θ = L / 2 ∧ frankReadArcY L θ θ = 0 ∧
    frankReadArcLength L θ = 2 * frankReadArcRadius L θ * θ ∧
    frankReadSweptArea L θ = (frankReadArcRadius L θ) ^ 2 *
      (θ - Real.sin θ * Real.cos θ) := by
  let R := frankReadArcRadius L θ
  have hR : 0 < R := fr_radius_positive L θ hL hθ
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hEnds : R * sin θ = L / 2 := by
    dsimp only [R, frankReadArcRadius]
    field_simp [hsin.ne']
  have hLength (t : ℝ) :
      Real.sqrt ((deriv (frankReadArcX L θ) t) ^ 2 + (deriv (frankReadArcY L θ) t) ^ 2) = R := by
    rw [fr_arcX_deriv, fr_arcY_deriv]
    change Real.sqrt ((R * cos t) ^ 2 + (R * sin t) ^ 2) = R
    rw [show (R * cos t) ^ 2 + (R * sin t) ^ 2 = R ^ 2 by
      linear_combination R ^ 2 * cos_sq_add_sin_sq t, Real.sqrt_sq hR.le]
  have hSweep (t : ℝ) :
      frankReadArcX L θ t * deriv (frankReadArcY L θ) t -
        frankReadArcY L θ t * deriv (frankReadArcX L θ) t =
      R ^ 2 - (R ^ 2 * cos θ) * cos t := by
    rw [fr_arcX_deriv, fr_arcY_deriv]
    change R * sin t * (R * sin t) - R * (cos θ - cos t) * (R * cos t) = _
    linear_combination R ^ 2 * cos_sq_add_sin_sq t
  refine ⟨?_, ?_, hEnds, ?_, ?_, ?_⟩
  · change R * sin (-θ) = _
    rw [sin_neg, mul_neg, hEnds]
  · change R * (cos θ - cos (-θ)) = _
    rw [cos_neg, sub_self, mul_zero]
  · change R * (cos θ - cos θ) = _
    rw [sub_self, mul_zero]
  · rw [frankReadArcLength, intervalIntegral.integral_congr (fun t _ => hLength t),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hC : IntervalIntegrable (fun _ : ℝ => R ^ 2) volume (-θ) θ :=
      continuous_const.intervalIntegrable _ _
    have hCos : IntervalIntegrable (fun t => (R ^ 2 * cos θ) * cos t) volume (-θ) θ := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [frankReadSweptArea, intervalIntegral.integral_congr (fun t _ => hSweep t),
      intervalIntegral.integral_sub hC hCos, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos, sin_neg]
    ring

/-- First variation of the actual line-length minus swept-area energy. -/
theorem frankRead_arc_energy_first_variation (T τ b L θ : ℝ)
    (hL : 0 < L) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (frankReadArcEnergy T τ b L)
      (L * (Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 3 *
        (T * Real.sin θ - τ * b * (L / 2))) θ := by
  have hsin := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let R := frankReadArcRadius L
  have hR : HasDerivAt R (-(L * cos θ) / (2 * sin θ ^ 2)) θ := by
    have hd := (hasDerivAt_const θ L).fun_div
      ((hasDerivAt_sin θ).const_mul 2) (mul_ne_zero two_ne_zero hsin.ne')
    change HasDerivAt R _ θ at hd
    convert hd using 1
    field_simp [hsin.ne']
    <;> ring
  have hLength : HasDerivAt (fun x => 2 * R x * x)
      (L * (sin θ - θ * cos θ) / sin θ ^ 2) θ := by
    convert ((hR.const_mul 2).fun_mul (hasDerivAt_id' θ)) using 1
    dsimp only [R, frankReadArcRadius, id_eq]
    field_simp [hsin.ne']
    <;> ring
  have hBracket : HasDerivAt (fun x => x - sin x * cos x) (2 * sin θ ^ 2) θ := by
    convert ((hasDerivAt_id' θ).fun_sub
      ((hasDerivAt_sin θ).fun_mul (hasDerivAt_cos θ))) using 1
    change 2 * sin θ ^ 2 = 1 - (cos θ * cos θ + sin θ * -sin θ)
    nlinarith only [sin_sq_add_cos_sq θ]
  have hArea : HasDerivAt (fun x => (R x) ^ 2 * (x - sin x * cos x))
      (L ^ 2 / 2 * (sin θ - θ * cos θ) / sin θ ^ 3) θ := by
    convert ((hR.fun_pow 2).fun_mul hBracket) using 1
    have hTrig : sin θ ^ 3 - cos θ * (θ - sin θ * cos θ) = sin θ - θ * cos θ := by
      linear_combination sin θ * (sin_sq_add_cos_sq θ)
    have hSquare : R θ ^ 2 * (2 * sin θ ^ 2) = L ^ 2 / 2 := by
      dsimp only [R, frankReadArcRadius]
      field_simp [hsin.ne']
      <;> ring
    have hLinear : 2 * R θ * (-(L * cos θ) / (2 * sin θ ^ 2)) =
        -(L ^ 2 * cos θ) / (2 * sin θ ^ 3) := by
      dsimp only [R, frankReadArcRadius]
      field_simp [hsin.ne']
      <;> ring
    change L ^ 2 / 2 * (sin θ - θ * cos θ) / sin θ ^ 3 =
      (2 * R θ ^ (1 : ℕ) * (-(L * cos θ) / (2 * sin θ ^ 2))) * (θ - sin θ * cos θ) +
        R θ ^ 2 * (2 * sin θ ^ 2)
    rw [pow_one, hLinear, hSquare, ← hTrig]
    field_simp [hsin.ne']
    <;> ring
  have hClosed : (fun x => T * (2 * R x * x) -
        (τ * b) * ((R x) ^ 2 * (x - sin x * cos x))) =ᶠ[𝓝 θ]
      frankReadArcEnergy T τ b L := by
    have hm : ∀ᶠ x in 𝓝 θ, x ∈ Ioo 0 π := isOpen_Ioo.mem_nhds hθ
    filter_upwards [hm] with x hx
    have hg := frankRead_arc_geometry L x hL hx
    unfold frankReadArcEnergy
    rw [hg.2.2.2.2.1, hg.2.2.2.2.2]
  apply HasDerivAt.congr_of_eventuallyEq _ hClosed.symm
  convert ((hLength.const_mul T).fun_sub (hArea.const_mul (τ * b))) using 1
  field_simp [hsin.ne']
  <;> ring

/-- In this family the energy is stationary exactly when the native Frank–Read
force balance holds at the actual radius. -/
theorem frankRead_arc_stationary_iff_balance (T τ b L θ : ℝ)
    (hL : 0 < L) (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (frankReadArcEnergy T τ b L) θ = 0 ↔ τ * b * frankReadArcRadius L θ = T := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hf := fr_factor_positive L θ hL hθ
  rw [(frankRead_arc_energy_first_variation T τ b L θ hL hθ).deriv, mul_eq_zero]
  simp only [hf.ne', false_or, sub_eq_zero, frankReadArcRadius]
  constructor
  · intro he
    rw [← mul_div_assoc]
    apply (div_eq_iff (mul_ne_zero two_ne_zero hs.ne')).2
    linarith only [he]
  · intro he
    have h := (div_eq_iff (mul_ne_zero two_ne_zero hs.ne')).1
      (show (τ * b * L) / (2 * sin θ) = T by simpa only [mul_div_assoc] using he)
    linarith only [h]

private lemma fr_stationary_sin (T τ b L θ : ℝ) (hT : 0 < T) (hb : 0 < b)
    (hL : 0 < L) (hθ : θ ∈ Ioo 0 π) :
    deriv (frankReadArcEnergy T τ b L) θ = 0 ↔ sin θ = τ / criticalStress T b L := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd : 0 < criticalStress T b L := by unfold criticalStress; positivity
  rw [frankRead_arc_stationary_iff_balance T τ b L θ hL hθ, eq_div_iff hd.ne']
  change τ * b * (L / (2 * sin θ)) = T ↔ sin θ * (2 * T / (b * L)) = τ
  rw [← mul_div_assoc, div_eq_iff (mul_ne_zero two_ne_zero hs.ne')]
  have hRight : (sin θ * (2 * T / (b * L)) = τ) ↔ sin θ * (2 * T) = τ * (b * L) := by
    rw [← mul_div_assoc, div_eq_iff (mul_ne_zero hb.ne' hL.ne')]
  rw [hRight]
  constructor <;> intro h <;> linarith only [h]

/-- A stationary pinned arc exists precisely up to the native critical stress. -/
theorem frankRead_arc_stationary_iff_critical (T τ b L : ℝ)
    (hT : 0 < T) (hτ : 0 < τ) (hb : 0 < b) (hL : 0 < L) :
    (∃ θ ∈ Ioo 0 Real.pi, deriv (frankReadArcEnergy T τ b L) θ = 0) ↔
      τ ≤ criticalStress T b L := by
  have hc : 0 < criticalStress T b L := by unfold criticalStress; positivity
  constructor
  · rintro ⟨θ, hθ, hstationary⟩
    have hs := (fr_stationary_sin T τ b L θ hT hb hL hθ).1 hstationary
    have hRatio : τ / criticalStress T b L ≤ 1 := by rw [← hs]; exact sin_le_one θ
    simpa only [one_mul] using (div_le_iff₀ hc).1 hRatio
  · intro h
    have hratio : 0 < τ / criticalStress T b L := div_pos hτ hc
    have hle : τ / criticalStress T b L ≤ 1 :=
      (div_le_iff₀ hc).2 (by simpa only [one_mul] using h)
    let x := arcsin (τ / criticalStress T b L)
    have hx : x ∈ Ioo 0 π :=
      ⟨arcsin_pos.2 hratio, (arcsin_le_pi_div_two _).trans_lt (by linarith [pi_pos])⟩
    exact ⟨x, hx, (fr_stationary_sin T τ b L x hT hb hL hx).2
      (sin_arcsin (by linarith) hle)⟩

private lemma fr_second_at_stationary (T τ b L θ : ℝ) (hL : 0 < L)
    (hθ : θ ∈ Ioo 0 π) (hRoot : T * sin θ - τ * b * (L / 2) = 0) :
    deriv (deriv (frankReadArcEnergy T τ b L)) θ =
      (L * (sin θ - θ * cos θ) / sin θ ^ 3) * (T * cos θ) := by
  let f : ℝ → ℝ := fun x => L * (sin x - x * cos x) / sin x ^ 3
  let g : ℝ → ℝ := fun x => T * sin x - τ * b * (L / 2)
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hnum : DifferentiableAt ℝ (fun x => L * (sin x - x * cos x)) θ := by fun_prop
  have hden : DifferentiableAt ℝ (fun x => sin x ^ 3) θ := by fun_prop
  have hf : DifferentiableAt ℝ f θ := hnum.div hden (pow_ne_zero 3 hs.ne')
  have hg : HasDerivAt g (T * cos θ) θ := ((hasDerivAt_sin θ).const_mul T).sub_const _
  have he : deriv (frankReadArcEnergy T τ b L) =ᶠ[𝓝 θ] (fun x => f x * g x) := by
    have hm : ∀ᶠ x in 𝓝 θ, x ∈ Ioo 0 π := isOpen_Ioo.mem_nhds hθ
    filter_upwards [hm] with x hx
    exact (frankRead_arc_energy_first_variation T τ b L x hL hx).deriv
  rw [he.deriv_eq, (hf.hasDerivAt.fun_mul hg).deriv]
  have hg_zero : g θ = 0 := hRoot
  rw [hg_zero, mul_zero, zero_add]

/-- Below the critical stress, the two stationary branches have opposite
nonzero second variations in the circular-arc parameter. -/
theorem frankRead_arc_subcritical_second_variations (T τ b L : ℝ)
    (hT : 0 < T) (hτ : 0 < τ) (hb : 0 < b) (hL : 0 < L)
    (hSubcritical : τ < criticalStress T b L) :
    let θlo := Real.arcsin (τ / criticalStress T b L)
    let θhi := Real.pi - θlo
    0 < θlo ∧ θlo < Real.pi / 2 ∧ Real.pi / 2 < θhi ∧ θhi < Real.pi ∧
    (∀ θ ∈ Ioo 0 Real.pi, deriv (frankReadArcEnergy T τ b L) θ = 0 ↔
      θ = θlo ∨ θ = θhi) ∧
    0 < deriv (deriv (frankReadArcEnergy T τ b L)) θlo ∧
    deriv (deriv (frankReadArcEnergy T τ b L)) θhi < 0 := by
  let r := τ / criticalStress T b L
  let lo := arcsin r
  let hi := π - lo
  have hc : 0 < criticalStress T b L := by unfold criticalStress; positivity
  have hr0 : 0 < r := div_pos hτ hc
  have hr1 : r < 1 := (div_lt_iff₀ hc).2 (by simpa only [one_mul] using hSubcritical)
  have hl : 0 < lo := arcsin_pos.2 hr0
  have hlu : lo < π / 2 := arcsin_lt_pi_div_two.2 hr1
  have hhl : π / 2 < hi := by dsimp only [hi]; linarith
  have hhu : hi < π := by dsimp only [hi]; linarith
  have hlo : lo ∈ Ioo 0 π := ⟨hl, by linarith [pi_pos]⟩
  have hhi : hi ∈ Ioo 0 π := ⟨pi_div_two_pos.trans hhl, hhu⟩
  have hsin_lo : sin lo = r := sin_arcsin (by linarith) hr1.le
  have hsin_hi : sin hi = r := (sin_pi_sub lo).trans hsin_lo
  have hloc : lo ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_div_two_pos], hlu.le⟩
  have hAll (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
      deriv (frankReadArcEnergy T τ b L) θ = 0 ↔ θ = lo ∨ θ = hi := by
    rw [fr_stationary_sin T τ b L θ hT hb hL hθ]
    change sin θ = r ↔ _
    constructor
    · intro h
      by_cases hw : θ ≤ π / 2
      · have hθc : θ ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [hθ.1, pi_div_two_pos], hw⟩
        exact Or.inl (strictMonoOn_sin.injOn hθc hloc (h.trans hsin_lo.symm))
      · have hθc : π - θ ∈ Icc (-(π / 2)) (π / 2) :=
          ⟨by linarith [hθ.2, pi_div_two_pos], by linarith [lt_of_not_ge hw]⟩
        have he := strictMonoOn_sin.injOn hθc hloc ((sin_pi_sub θ).trans (h.trans hsin_lo.symm))
        right
        dsimp only [hi]
        linarith
    · rintro (rfl | rfl)
      · exact hsin_lo
      · exact hsin_hi
  have hSecond (θ : ℝ) (hθ : θ ∈ Ioo 0 π) (he : θ = lo ∨ θ = hi) :
      deriv (deriv (frankReadArcEnergy T τ b L)) θ =
        (L * (sin θ - θ * cos θ) / sin θ ^ 3) * (T * cos θ) := by
    have h := (hAll θ hθ).2 he
    rw [(frankRead_arc_energy_first_variation T τ b L θ hL hθ).deriv] at h
    exact fr_second_at_stationary T τ b L θ hL hθ
      ((mul_eq_zero.1 h).resolve_left (fr_factor_positive L θ hL hθ).ne')
  have hcos : 0 < cos lo := cos_pos_of_mem_Ioo ⟨by linarith [pi_div_two_pos], hlu⟩
  refine ⟨hl, hlu, hhl, hhu, hAll, ?_, ?_⟩
  · rw [hSecond lo hlo (Or.inl rfl)]
    exact mul_pos (fr_factor_positive L lo hL hlo) (mul_pos hT hcos)
  · rw [hSecond hi hhi (Or.inr rfl)]
    apply mul_neg_of_pos_of_neg (fr_factor_positive L hi hL hhi)
    change T * cos (π - lo) < 0
    rw [cos_pi_sub]
    exact mul_neg_of_pos_of_neg hT (neg_neg_of_pos hcos)

end Coelestis.Elasticity
