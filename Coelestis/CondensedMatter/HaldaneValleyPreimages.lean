import Coelestis.CondensedMatter.HaldaneExteriorGauge

/-!
# CD-14 · Pole preimages in the Haldane phase-angle square

Use the phase angles in `[-π,π] × [-π,π]`, with the orientation in which
the first angle precedes the second. The two zeros of the in-plane Bloch
coefficients are strictly in the interior. Their angular Jacobians and
masses have explicit values. In the interior mass regime, the normalized
Bloch texture takes each polar value at exactly one of these two valleys.

The poles here refer to the texture `d / |d|` for the Pauli coefficients
`d`. The relationship between the signed pole count and the occupied-band
Berry integral requires a degree or winding argument.
Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

private theorem cos_valley : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private theorem sin_valley : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private theorem angle_eq_valley_or_neg (a : ℝ) (ha : a ∈ Set.Icc (-Real.pi) Real.pi)
    (hcos : Real.cos a = -(1 / 2 : ℝ)) :
    a = 2 * Real.pi / 3 ∨ a = -(2 * Real.pi / 3) := by
  have hAbs : |a| = 2 * Real.pi / 3 := by
    apply Real.strictAntiOn_cos.injOn ⟨abs_nonneg _, abs_le.mpr ha⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [Real.cos_abs, hcos, cos_valley]
  exact (abs_eq (by positivity : 0 ≤ 2 * Real.pi / 3)).mp hAbs

/-- Exact phase-angle zeros of the two in-plane coefficients. -/
theorem haldane_angle_planar_zero_iff (k : ℝ × ℝ)
    (hk₁ : k.1 ∈ Set.Icc (-Real.pi) Real.pi) (hk₂ : k.2 ∈ Set.Icc (-Real.pi) Real.pi) :
    (haldaneAngleX k = 0 ∧ haldaneAngleY k = 0) ↔
      k = (2 * Real.pi / 3, -(2 * Real.pi / 3)) ∨
        k = (-(2 * Real.pi / 3), 2 * Real.pi / 3) := by
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨hcos₁, hcos₂, _, _, _, _⟩ := haldane_valley_mass_orientation 0 0
      (Real.cos k.1) (Real.sin k.1) (Real.cos k.2) (Real.sin k.2)
      (by linarith [Real.sin_sq_add_cos_sq k.1]) (by linarith [Real.sin_sq_add_cos_sq k.2])
      hx hy
    have hSinPos : 0 < Real.sin (2 * Real.pi / 3) := by rw [sin_valley]; positivity
    unfold haldaneAngleY at hy
    rcases angle_eq_valley_or_neg k.1 hk₁ hcos₁ with h₁ | h₁ <;>
      rcases angle_eq_valley_or_neg k.2 hk₂ hcos₂ with h₂ | h₂
    · rw [h₁, h₂] at hy
      linarith
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)
    · rw [h₁, h₂, Real.sin_neg] at hy
      linarith
  · rintro (rfl | rfl) <;>
      simp only [haldaneAngleX, haldaneAngleY, Real.cos_neg, Real.sin_neg, cos_valley] <;>
      constructor <;> ring

/-- The determinant of the in-plane Jacobian in the ordered coordinates
`(k₁,k₂)` at the two valleys is, respectively, `±√3/2`. -/
theorem haldane_valley_angle_jacobian (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let k₁ := ε * (2 * Real.pi / 3)
    let k₂ := -k₁
    deriv (fun t => haldaneAngleX (t, k₂)) k₁ *
        deriv (fun t => haldaneAngleY (k₁, t)) k₂ -
      deriv (fun t => haldaneAngleX (k₁, t)) k₂ *
        deriv (fun t => haldaneAngleY (t, k₂)) k₁ = ε * (Real.sqrt 3 / 2) := by
  dsimp
  have dx (a b : ℝ) :
      deriv (fun t => haldaneAngleX (t, b)) a = -Real.sin a :=
    (((Real.hasDerivAt_cos a).const_add 1).add_const (Real.cos b)).deriv
  have dx' (a b : ℝ) :
      deriv (fun t => haldaneAngleX (a, t)) b = -Real.sin b :=
    ((Real.hasDerivAt_cos b).const_add (1 + Real.cos a)).deriv
  have dy (a b : ℝ) :
      deriv (fun t => haldaneAngleY (t, b)) a = Real.cos a :=
    ((Real.hasDerivAt_sin a).add_const (Real.sin b)).deriv
  have dy' (a b : ℝ) :
      deriv (fun t => haldaneAngleY (a, t)) b = Real.cos b :=
    ((Real.hasDerivAt_sin b).const_add (Real.sin a)).deriv
  rw [dx, dy', dx', dy]
  rcases hε with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, neg_neg, Real.sin_neg, Real.cos_neg, cos_valley, sin_valley] <;>
    ring

/-- In the opposite-mass regime, the normalized texture's north pole
occurs at the positively oriented valley for positive `c` and at the
negatively oriented valley for negative `c`. Its south pole occurs at
the other valley. -/
theorem haldane_interior_pole_preimages (m c : ℝ) (hInterior : m ^ 2 < 27 * c ^ 2)
    (k : ℝ × ℝ) (hk₁ : k.1 ∈ Set.Icc (-Real.pi) Real.pi)
    (hk₂ : k.2 ∈ Set.Icc (-Real.pi) Real.pi) :
    let t := if 0 < c then 2 * Real.pi / 3 else -(2 * Real.pi / 3)
    let radius := haldaneAngleRadius m c k
    ((haldaneAngleX k / radius = 0 ∧ haldaneAngleY k / radius = 0 ∧
      haldaneAngleZ m c k / radius = 1) ↔ k = (t, -t)) ∧
    ((haldaneAngleX k / radius = 0 ∧ haldaneAngleY k / radius = 0 ∧
      haldaneAngleZ m c k / radius = -1) ↔ k = (-t, t)) := by
  dsimp
  have hGap : m ^ 2 ≠ 27 * c ^ 2 := ne_of_lt hInterior
  have hRadius : 0 < haldaneAngleRadius m c k := by
    unfold haldaneAngleRadius
    apply Real.sqrt_pos.mpr
    by_contra! h
    have hX : haldaneAngleX k = 0 := by
      by_contra hx
      nlinarith only [h, sq_pos_of_ne_zero hx, sq_nonneg (haldaneAngleY k),
        sq_nonneg (haldaneAngleZ m c k)]
    have hY : haldaneAngleY k = 0 := by
      by_contra hy
      nlinarith only [h, sq_nonneg (haldaneAngleX k), sq_pos_of_ne_zero hy,
        sq_nonneg (haldaneAngleZ m c k)]
    have hZ : haldaneAngleZ m c k = 0 := by
      by_contra hz
      nlinarith only [h, sq_nonneg (haldaneAngleX k), sq_nonneg (haldaneAngleY k),
        sq_pos_of_ne_zero hz]
    apply hGap
    exact (haldane_gap_closes_iff m c).mp ⟨Real.cos k.1, Real.sin k.1,
      Real.cos k.2, Real.sin k.2, by linarith [Real.sin_sq_add_cos_sq k.1],
      by linarith [Real.sin_sq_add_cos_sq k.2], hX, hY, hZ⟩
  have hPlanar := haldane_angle_planar_zero_iff k hk₁ hk₂
  have hRabs (hx : haldaneAngleX k = 0) (hy : haldaneAngleY k = 0) :
      haldaneAngleRadius m c k = |haldaneAngleZ m c k| := by
    simp [haldaneAngleRadius, hx, hy, Real.sqrt_sq_eq_abs]
  have hMassPlus (hk : k = (2 * Real.pi / 3, -(2 * Real.pi / 3))) :
      haldaneAngleZ m c k = m + 3 * Real.sqrt 3 * c := by
    rw [hk]
    simp only [haldaneAngleZ, haldaneMass, Real.cos_neg, Real.sin_neg, cos_valley, sin_valley]
    ring
  have hMassMinus (hk : k = (-(2 * Real.pi / 3), 2 * Real.pi / 3)) :
      haldaneAngleZ m c k = m - 3 * Real.sqrt 3 * c := by
    rw [hk]
    simp only [haldaneAngleZ, haldaneMass, Real.cos_neg, Real.sin_neg, cos_valley, sin_valley]
    ring
  let a := 3 * Real.sqrt 3 * c
  have ha : a ^ 2 = 27 * c ^ 2 := by
    dsimp [a]
    linear_combination 9 * c ^ 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hBound : |m| < |a| := by
    by_contra! hn
    have hsq := mul_self_le_mul_self (abs_nonneg a) hn
    simp only [← pow_two, sq_abs, ha] at hsq
    linarith
  have hSigns : (0 < m + a ↔ 0 < c) ∧ (0 < m - a ↔ ¬ 0 < c) := by
    have hS : 0 < 3 * Real.sqrt (3 : ℝ) := by positivity
    by_cases hc : 0 < c
    · have hp : 0 < a := mul_pos hS hc
      rw [abs_of_pos hp] at hBound
      have hl := neg_abs_le m
      have hu := le_abs_self m
      simp only [hc, iff_true, not_true_eq_false, iff_false]
      exact ⟨by linarith, by linarith⟩
    · have hn : c < 0 := lt_of_le_of_ne (le_of_not_gt hc) (by
        rintro rfl
        nlinarith [sq_nonneg m])
      have hNeg : a < 0 := mul_neg_of_pos_of_neg hS hn
      rw [abs_of_neg hNeg] at hBound
      have hl := neg_abs_le m
      have hu := le_abs_self m
      simp only [hc, iff_false, not_false_eq_true, iff_true]
      exact ⟨by linarith, by linarith⟩
  have hNorth :
      (haldaneAngleX k / haldaneAngleRadius m c k = 0 ∧
       haldaneAngleY k / haldaneAngleRadius m c k = 0 ∧
       haldaneAngleZ m c k / haldaneAngleRadius m c k = 1) ↔
      haldaneAngleX k = 0 ∧ haldaneAngleY k = 0 ∧ 0 < haldaneAngleZ m c k := by
    simp only [div_eq_zero_iff, hRadius.ne', or_false]
    constructor
    · rintro ⟨hx, hy, hz⟩
      have he := (div_eq_iff hRadius.ne').mp hz
      exact ⟨hx, hy, by linarith⟩
    · rintro ⟨hx, hy, hz⟩
      rw [hRabs hx hy, abs_of_pos hz, div_self hz.ne']
      exact ⟨hx, hy, rfl⟩
  have hSouth :
      (haldaneAngleX k / haldaneAngleRadius m c k = 0 ∧
       haldaneAngleY k / haldaneAngleRadius m c k = 0 ∧
       haldaneAngleZ m c k / haldaneAngleRadius m c k = -1) ↔
      haldaneAngleX k = 0 ∧ haldaneAngleY k = 0 ∧ haldaneAngleZ m c k < 0 := by
    simp only [div_eq_zero_iff, hRadius.ne', or_false]
    constructor
    · rintro ⟨hx, hy, hz⟩
      have he := (div_eq_iff hRadius.ne').mp hz
      exact ⟨hx, hy, by linarith⟩
    · rintro ⟨hx, hy, hz⟩
      rw [hRabs hx hy, abs_of_neg hz, div_neg, div_self hz.ne]
      exact ⟨hx, hy, rfl⟩
  have hNz (hx : haldaneAngleX k = 0) (hy : haldaneAngleY k = 0) :
      haldaneAngleZ m c k ≠ 0 := by
    intro hz
    simp [hRabs hx hy, hz] at hRadius
  rw [hNorth, hSouth]
  by_cases hc : 0 < c
  · have hPlus : 0 < m + a := hSigns.1.mpr hc
    have hMinus : ¬ 0 < m - a := fun hm => (hSigns.2.mp hm) hc
    simp only [hc, ite_true]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨hx, hy, hz⟩
      rcases hPlanar.mp ⟨hx, hy⟩ with hp | hm
      · exact hp
      · exact (hMinus ((hMassMinus hm) ▸ hz)).elim
    · intro hp
      obtain ⟨hx, hy⟩ := hPlanar.mpr (Or.inl hp)
      exact ⟨hx, hy, (hMassPlus hp).symm ▸ hPlus⟩
    · rintro ⟨hx, hy, hz⟩
      rcases hPlanar.mp ⟨hx, hy⟩ with hp | hm
      · exact (not_lt_of_ge ((hMassPlus hp).symm ▸ hPlus).le hz).elim
      · exact hm
    · intro hm
      obtain ⟨hx, hy⟩ := hPlanar.mpr (Or.inr hm)
      exact ⟨hx, hy, lt_of_le_of_ne ((hMassMinus hm).symm ▸ le_of_not_gt hMinus) (hNz hx hy)⟩
  · have hPlus : ¬ 0 < m + a := fun hp => hc (hSigns.1.mp hp)
    have hMinus : 0 < m - a := hSigns.2.mpr hc
    simp only [hc, ite_false, neg_neg]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨hx, hy, hz⟩
      rcases hPlanar.mp ⟨hx, hy⟩ with hp | hm
      · exact (hPlus ((hMassPlus hp) ▸ hz)).elim
      · exact hm
    · intro hm
      obtain ⟨hx, hy⟩ := hPlanar.mpr (Or.inr hm)
      exact ⟨hx, hy, (hMassMinus hm).symm ▸ hMinus⟩
    · rintro ⟨hx, hy, hz⟩
      rcases hPlanar.mp ⟨hx, hy⟩ with hp | hm
      · exact hp
      · exact (not_lt_of_ge ((hMassMinus hm).symm ▸ hMinus).le hz).elim
    · intro hp
      obtain ⟨hx, hy⟩ := hPlanar.mpr (Or.inl hp)
      exact ⟨hx, hy, lt_of_le_of_ne ((hMassPlus hp).symm ▸ le_of_not_gt hPlus) (hNz hx hy)⟩

end Coelestis.CondensedMatter
