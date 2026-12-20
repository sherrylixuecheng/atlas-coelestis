import CoelestisStatements.CondensedMatter.GLWholeLineEnergy

/-!
# CD-20 · Coercivity on a unit interval of intermediate amplitude

If the amplitude stays between 1/4 and 3/4 for one unit of distance, then
the magnetic first-order equation drives the vector potential upward at a
uniform rate. A polynomial test function vanishing at the ends gives a
uniform positive bound on the integrated sum of the magnetic residual
squared and the vector potential squared. No boundary conditions on the
vector potential are used.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.CondensedMatter

/-- A field whose target derivative is at least 1/4 cannot keep both its
value and its derivative residual small on a full unit interval. -/
theorem gl_unit_window_residual_lower (a : ℝ) (A dA g : ℝ → ℝ)
    (hA : ∀ x, HasDerivAt A (dA x) x) (hdA : Continuous dA)
    (hg : Continuous g) (hgMin : ∀ x ∈ Icc a (a + 1), 1 / 4 ≤ g x) :
    1 / 1024 ≤ ∫ x in a..(a + 1), (dA x - g x) ^ 2 + A x ^ 2 := by
  let w (x : ℝ) := (x - a) * (1 - (x - a))
  let dw (x : ℝ) := 1 - 2 * (x - a)
  let p (x : ℝ) := (x - a) ^ 2 / 2 - (x - a) ^ 3 / 3
  let r (x : ℝ) := dA x - g x
  let C (x : ℝ) := dw x * A x + w x * dA x
  let Q (x : ℝ) := r x ^ 2 + A x ^ 2
  have hAw : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hw : Continuous w := by unfold w; fun_prop
  have hC : Continuous C := by unfold C dw; fun_prop
  have hQ : Continuous Q := by unfold Q r; fun_prop
  have hder (x : ℝ) : HasDerivAt w (dw x) x := by
    have hx := (hasDerivAt_id x).sub_const a
    refine (hx.fun_mul (hx.const_sub 1)).congr_deriv ?_
    simp only [dw, id_eq, mul_one, mul_neg, one_mul]
    ring
  have hp (x : ℝ) : HasDerivAt p (w x) x := by
    have hx := (hasDerivAt_id x).sub_const a
    refine (((hx.fun_pow 2).div_const 2).sub ((hx.fun_pow 3).div_const 3)).congr_deriv ?_
    simp only [w, id_eq, Nat.cast_ofNat, mul_one]
    ring
  have hIw : (∫ x in a..(a + 1), w x) = 1 / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hp x) (hw.intervalIntegrable _ _)]
    norm_num [p, show a + 1 - a = 1 by ring]
  have hIC : (∫ x in a..(a + 1), C x) = 0 := by
    have hCA (x : ℝ) : HasDerivAt (fun x => w x * A x) (C x) x :=
      (hder x).fun_mul (hA x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hCA x) (hC.intervalIntegrable _ _)]
    simp [w, show a + 1 - a = 1 by ring]
  have hl : a ≤ a + 1 := by linarith
  have hL : Continuous (fun x => (1 / 4 : ℝ) * w x) := continuous_const.mul hw
  have hR : Continuous (fun x => C x + 16 * Q x + 5 / 256) :=
    (hC.add (continuous_const.mul hQ)).add continuous_const
  have hmon := intervalIntegral.integral_mono_on (μ := volume) hl
    (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _)
    (show ∀ x ∈ Icc a (a + 1), (1 / 4 : ℝ) * w x ≤ C x + 16 * Q x + 5 / 256 from by
      intro x hx
      have ht : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have ht' : 0 ≤ 1 - (x - a) := by linarith [hx.2]
      have hw₀ : 0 ≤ w x := mul_nonneg ht ht'
      have hw₁ : w x ≤ 1 / 4 := by dsimp [w]; nlinarith [sq_nonneg (x - a - 1 / 2)]
      have hws : w x ^ 2 ≤ 1 / 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hw₁) (show 0 ≤ 1 / 4 + w x by linarith)]
      have hds : dw x ^ 2 ≤ 1 := by
        have h := mul_nonneg ht ht'
        dsimp [dw]
        nlinarith
      have hgw := mul_le_mul_of_nonneg_left (hgMin x hx) hw₀
      have hcross₁ : 0 ≤ 16 * (r x) ^ 2 + w x * r x + w x ^ 2 / 64 := by
        nlinarith [sq_nonneg (4 * r x + w x / 8)]
      have hcross₂ : 0 ≤ 16 * (A x) ^ 2 + dw x * A x + dw x ^ 2 / 64 := by
        nlinarith [sq_nonneg (4 * A x + dw x / 8)]
      have hidentity : C x = dw x * A x + w x * r x + w x * g x := by
        unfold C r
        ring
      unfold Q
      linarith)
  have h16 : Continuous (fun x => (16 : ℝ) * Q x) := hQ.const_mul 16
  have hC16 : Continuous (fun x => C x + 16 * Q x) := hC.add h16
  rw [intervalIntegral.integral_const_mul, hIw,
    intervalIntegral.integral_add (hC16.intervalIntegrable a (a + 1))
      (continuous_const.intervalIntegrable a (a + 1)),
    intervalIntegral.integral_add (hC.intervalIntegrable a (a + 1))
      (h16.intervalIntegrable a (a + 1)),
    intervalIntegral.integral_const_mul, hIC, intervalIntegral.integral_const] at hmon
  change 1 / 1024 ≤ ∫ x in a..(a + 1), Q x
  norm_num [show a + 1 - a = 1 by ring] at hmon
  linarith

set_option maxHeartbeats 800000 in
/-- A positive gradient coefficient gives a positive lower bound independent
of the interface. Either the amplitude changes appreciably within a unit
window or the magnetic residual bound applies throughout that window. -/
theorem gl_interface_uniform_positive (κ : ℝ) (hk : 0 < (κ ^ 2)⁻¹ - 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ E ∈ glInterfaceEnergies κ, ε ≤ E := by
  let c : ℝ := (κ ^ 2)⁻¹ - 2
  have hc : 0 < c := hk
  let d : ℝ := min (1 / 32) (c / 64)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd32 : d ≤ 1 / 32 := min_le_left _ _
  have hd64 : d ≤ c / 64 := min_le_right _ _
  refine ⟨d / 1024, by positivity, ?_⟩
  intro E hE
  obtain ⟨f, df, A, dA, hf, ha, cf, ca, fl, fr, _, _, _, bl, br, he⟩ := hE
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hca : Continuous A := continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt
  obtain ⟨a, ha₀⟩ := mem_range_of_exists_le_of_exists_ge hcf
    (show ∃ x, f x ≤ (1 / 2 : ℝ) from
      (fr.eventually_le_const (by norm_num)).exists)
    (show ∃ x, (1 / 2 : ℝ) ≤ f x from
      (fl.eventually_const_le (by norm_num)).exists)
  let g (x : ℝ) := (1 - f x ^ 2) / Real.sqrt 2
  let r (x : ℝ) := dA x - g x
  let s (x : ℝ) := Real.sqrt 2 * df x + A x * f x
  let Q (x : ℝ) := (r x ^ 2 + s x ^ 2) + c * df x ^ 2
  have hg : Continuous g := by unfold g; fun_prop
  have hr : Continuous r := ca.sub hg
  have hs : Continuous s := by unfold s; fun_prop
  have hQ : Continuous Q := ((hr.pow 2).add (hs.pow 2)).add (continuous_const.mul (cf.pow 2))
  have hQ₀ (x : ℝ) : 0 ≤ Q x :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hk.le (sq_nonneg _))
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwin : ∃ b ∈ Icc a (a + 1), d / 1024 ≤ ∫ x in a..b, Q x := by
    by_cases h : ∀ x ∈ Icc a (a + 1), 1 / 4 ≤ f x ∧ f x ≤ 3 / 4
    · have hgMin (x : ℝ) (hx : x ∈ Icc a (a + 1)) : 1 / 4 ≤ g x := by
        obtain ⟨hlo, hhi⟩ := h x hx
        have hrt : Real.sqrt 2 ≤ 7 / 4 :=
          (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [hsq]; norm_num)
        have hff : f x ^ 2 ≤ (3 / 4) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhi 2
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hR := gl_unit_window_residual_lower a A dA g ha ca hg hgMin
      have hD : Continuous (fun x => d * (r x ^ 2 + A x ^ 2)) :=
        continuous_const.mul ((hr.pow 2).add (hca.pow 2))
      have hm := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a + 1 by linarith)
        (hD.intervalIntegrable _ _) (hQ.intervalIntegrable _ _)
        (show ∀ x ∈ Icc a (a + 1), d * (r x ^ 2 + A x ^ 2) ≤ Q x from by
          intro x hx
          have hf₀ : (1 / 4 : ℝ) ≤ f x := (h x hx).1
          have hff : (1 / 4 : ℝ) ^ 2 ≤ f x ^ 2 := pow_le_pow_left₀ (by norm_num) hf₀ 2
          have hAs := mul_le_mul_of_nonneg_left hff (sq_nonneg (A x))
          have heq : s x - Real.sqrt 2 * df x = A x * f x := by unfold s; ring
          have hsq' : (Real.sqrt 2 * df x) ^ 2 = 2 * df x ^ 2 := by rw [mul_pow, hsq]
          have hbound : A x ^ 2 ≤ 32 * s x ^ 2 + 64 * df x ^ 2 := by
            have hcross := sq_nonneg (s x + Real.sqrt 2 * df x)
            have hid : (A x * f x) ^ 2 + (s x + Real.sqrt 2 * df x) ^ 2 =
                2 * s x ^ 2 + 4 * df x ^ 2 := by
              rw [← heq]
              linear_combination 2 * hsq'
            rw [mul_pow] at hid
            linarith only [hAs, hcross, hid]
          have hsum : r x ^ 2 + A x ^ 2 ≤
              32 * (r x ^ 2 + s x ^ 2) + 64 * df x ^ 2 := by
            linarith [sq_nonneg (r x)]
          calc
            _ ≤ d * (32 * (r x ^ 2 + s x ^ 2) + 64 * df x ^ 2) :=
              mul_le_mul_of_nonneg_left hsum hd.le
            _ ≤ Q x := by
              have h₁ := mul_le_mul_of_nonneg_right (show d * 32 ≤ 1 by linarith)
                (add_nonneg (sq_nonneg (r x)) (sq_nonneg (s x)))
              have h₂ := mul_le_mul_of_nonneg_right (show d * 64 ≤ c by linarith)
                (sq_nonneg (df x))
              unfold Q
              linarith only [h₁, h₂])
      rw [intervalIntegral.integral_const_mul] at hm
      exact ⟨a + 1, ⟨by linarith, le_rfl⟩, by
        have hh := (mul_le_mul_of_nonneg_left hR hd.le).trans hm
        linarith⟩
    · classical
      obtain ⟨b, hbad⟩ := not_forall.mp h
      have hb : b ∈ Icc a (a + 1) := by
        by_contra hn
        exact hbad (fun hb => (hn hb).elim)
      have hbOut (hlo : 1 / 4 ≤ f b) : 3 / 4 < f b :=
        lt_of_not_ge (fun hhi => hbad (fun _ => ⟨hlo, hhi⟩))
      have hsign : ∃ u : ℝ, u ^ 2 = 1 ∧ 1 / 4 ≤ u * (f b - f a) := by
        by_cases hbLow : f b < 1 / 4
        · exact ⟨-1, by norm_num, by linarith⟩
        · have hbHigh : 3 / 4 < f b := hbOut (le_of_not_gt hbLow)
          exact ⟨1, by norm_num, by linarith⟩
      obtain ⟨u, hu, hstep⟩ := hsign
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hf x) (cf.intervalIntegrable (μ := volume) a b)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hb.1
        (((cf.const_mul (u / 2)).sub continuous_const).intervalIntegrable _ _)
        ((cf.pow 2).intervalIntegrable _ _)
        (show ∀ x ∈ Icc a b, (u / 2) * df x - 1 / 16 ≤ df x ^ 2 from by
          intro x _
          nlinarith [sq_nonneg (df x - u / 4)])
      change (∫ x in a..b, (u / 2) * df x - 1 / 16) ≤ ∫ x in a..b, df x ^ 2 at hmono
      rw [intervalIntegral.integral_sub
          ((cf.const_mul (u / 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hFTC] at hmono
      have hgrad : 1 / 16 ≤ ∫ x in a..b, df x ^ 2 := by
        simp only [smul_eq_mul] at hmono
        linarith [hb.2]
      have hmonoQ := intervalIntegral.integral_mono_on (μ := volume) hb.1
        ((continuous_const.mul (cf.pow 2)).intervalIntegrable _ _)
        (hQ.intervalIntegrable _ _)
        (show ∀ x ∈ Icc a b, c * df x ^ 2 ≤ Q x from fun x _ =>
          le_add_of_nonneg_left (add_nonneg (sq_nonneg (r x)) (sq_nonneg (s x))))
      change (∫ x in a..b, c * df x ^ 2) ≤ ∫ x in a..b, Q x at hmonoQ
      rw [intervalIntegral.integral_const_mul] at hmonoQ
      have hh := (mul_le_mul_of_nonneg_left hgrad hc.le).trans hmonoQ
      exact ⟨b, hb, by linarith⟩
  obtain ⟨b, hb, hwin⟩ := hwin
  let B (n : ℕ) := Real.sqrt 2 *
    (A (n : ℝ) * f (n : ℝ) ^ 2 - A (-(n : ℝ)) * f (-(n : ℝ)) ^ 2)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB : Tendsto B atTop (𝓝 0) := by
    have hl := bl.comp (tendsto_neg_atTop_atBot.comp hN)
    simpa only [B, Function.comp_apply, sub_self, mul_zero] using
      ((br.comp hN).sub hl).const_mul (Real.sqrt 2)
  have hlim : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ), Q x) atTop (𝓝 E) := by
    refine (show Tendsto (fun n : ℕ => (∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) + B n) atTop (𝓝 E) from
      by simpa only [add_zero] using he.add hB).congr ?_
    intro n
    have hident := glPlanar_integrated_bogomolny κ (-(n : ℝ)) (n : ℝ) f df A dA hf ha cf ca
    change (∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) + B n =
      (∫ x in -(n : ℝ)..(n : ℝ), (r x ^ 2 + s x ^ 2) + c * df x ^ 2)
    have hres : Continuous (fun x => r x ^ 2 + s x ^ 2) := (hr.pow 2).add (hs.pow 2)
    have hgradient : Continuous (fun x => c * df x ^ 2) := (cf.pow 2).const_mul c
    rw [intervalIntegral.integral_add (hres.intervalIntegrable _ _)
        (hgradient.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    exact hident
  apply ge_of_tendsto hlim
  filter_upwards [hN.eventually (eventually_ge_atTop (max (-a) b))] with n hn
  have hnA : -(n : ℝ) ≤ a := by linarith [(le_max_left (-a) b).trans hn]
  have hnB : b ≤ (n : ℝ) := (le_max_right (-a) b).trans hn
  exact hwin.trans (intervalIntegral.integral_mono_interval hnA hb.1 hnB
    (Eventually.of_forall hQ₀) (hQ.intervalIntegrable _ _))

end Coelestis.CondensedMatter
