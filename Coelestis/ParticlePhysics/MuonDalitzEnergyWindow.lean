import Coelestis.ParticlePhysics.MuonDalitzJacobian
import Coelestis.ParticlePhysics.MuonDecay
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PP-17 · Angular measure transport and the integrated muon width

For massless final states in the muon rest frame, take the normalized
angular density after spatial momentum conservation and overall-angle
integration as in PP-54. The total-energy defect is
E + B + √(E² + B² + 2 E B c) − m, with relative cosine −1 < c < 1.
At positive E and B it transports the angular density to the constant
density m²/(128π³) on (2 max(E,B) − m, 2(E+B) − m). The equal-energy
case is included because the recoil only vanishes at an excluded endpoint.

Replace the energy delta by a normalized symmetric window of half-width ε.
For the massless Fermi weight, its fully integrated width tends to
G² m⁵/(192π³). The proof takes the limit after both energy integrals and
treats the Dalitz boundaries as null sets. The angular normalization and
spin-averaged Fermi weight are inputs to this phase-space result. The same
polynomial in y extends the on-shell Fermi weight to the full energy square
at positive window width, including its signed values for y > 1.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- The regularized width with a symmetric total-energy window. The selected
daughter energies are mx/2 and my/2, with 0 < x,y < 2. For 0 < ε < m,
the window has no support when either selected daughter's energy is at least m. -/
noncomputable def muonEnergyWindowWidth (G m ε : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 2, ∫ y in Ioo (0 : ℝ) 2,
    (1 / (2 * m)) * (16 * G ^ 2 * m ^ 4 * (y * (1 - y))) *
      ∫ c in Ioo (-1 : ℝ) 1,
        muonAngularWeight m (m * x / 2) (m * y / 2) c *
          (Ioo (-ε) ε).indicator (fun _ => 1 / (2 * ε))
            (m * x / 2 + m * y / 2 + muonRecoilEnergy (m * x / 2) (m * y / 2) c - m)

/-- The energy-defect coordinate transports the angular density to a flat
density on its image interval, for arbitrary test integrands. -/
theorem muon_angular_energy_pushforward (m E B : ℝ) (hE : 0 < E) (hB : 0 < B)
    (f : ℝ → ℝ) :
    (∫ c in Ioo (-1 : ℝ) 1, muonAngularWeight m E B c *
      f (E + B + muonRecoilEnergy E B c - m)) =
      (m ^ 2 / (128 * Real.pi ^ 3)) *
        ∫ w in Ioo (2 * max E B - m) (2 * (E + B) - m), f w := by
  let R := muonRecoilEnergy E B
  let W (c : ℝ) := E + B + R c - m
  have hMul : 0 < 2 * E * B := by positivity
  have hRad (c : ℝ) (hc : c ∈ Ioo (-1 : ℝ) 1) :
      0 < E ^ 2 + B ^ 2 + 2 * E * B * c := by
    nlinarith [mul_pos hMul (show 0 < c + 1 by linarith [hc.1]), sq_nonneg (E - B)]
  have hR (c : ℝ) (hc : c ∈ Ioo (-1 : ℝ) 1) : 0 < R c :=
    Real.sqrt_pos.2 (hRad c hc)
  have hSq (c : ℝ) (hc : c ∈ Ioo (-1 : ℝ) 1) :
      R c ^ 2 = E ^ 2 + B ^ 2 + 2 * E * B * c :=
    Real.sq_sqrt (hRad c hc).le
  have hMax : E + B + |E - B| = 2 * max E B := by
    rcases le_total E B with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  have hImage : W '' Ioo (-1 : ℝ) 1 =
      Ioo (2 * max E B - m) (2 * (E + B) - m) := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hlo : |E - B| < R c := by
        apply (sq_lt_sq₀ (abs_nonneg _) (hR c hc).le).1
        rw [sq_abs, hSq c hc]
        nlinarith [mul_pos hMul (show 0 < c + 1 by linarith [hc.1])]
      have hhi : R c < E + B := by
        apply (sq_lt_sq₀ (hR c hc).le (by positivity : 0 ≤ E + B)).1
        rw [hSq c hc]
        nlinarith [mul_pos hMul (sub_pos.2 hc.2)]
      change 2 * max E B - m < E + B + R c - m ∧ E + B + R c - m < 2 * (E + B) - m
      constructor <;> linarith
    · intro hw
      let r := w + m - E - B
      have hlo : |E - B| < r := by dsimp [r]; linarith [hw.1]
      have hhi : r < E + B := by dsimp [r]; linarith [hw.2]
      have hr : 0 < r := (abs_nonneg _).trans_lt hlo
      let c := (r ^ 2 - E ^ 2 - B ^ 2) / (2 * E * B)
      have hc : c ∈ Ioo (-1 : ℝ) 1 := by
        constructor
        · apply (lt_div_iff₀ hMul).2
          have hs := (sq_lt_sq₀ (abs_nonneg _) hr.le).2 hlo
          rw [sq_abs] at hs
          nlinarith
        · apply (div_lt_iff₀ hMul).2
          have hs := (sq_lt_sq₀ hr.le (by positivity : 0 ≤ E + B)).2 hhi
          nlinarith
      have hArg : E ^ 2 + B ^ 2 + 2 * E * B * c = r ^ 2 := by
        dsimp [c]
        field_simp [hE.ne', hB.ne']
        ring
      refine ⟨c, hc, ?_⟩
      change E + B + Real.sqrt (E ^ 2 + B ^ 2 + 2 * E * B * c) - m = w
      rw [hArg, Real.sqrt_sq hr.le]
      dsimp [r]
      ring
  have hInj : InjOn W (Ioo (-1 : ℝ) 1) := by
    intro a ha b hb hab
    have hEq : R a = R b := by dsimp [W] at hab; linarith
    have hArg := congrArg (fun z : ℝ => z ^ 2) hEq
    rw [hSq a ha, hSq b hb] at hArg
    apply (mul_left_cancel₀ hMul.ne')
    linarith
  have hDeriv (c : ℝ) (hc : c ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt W (E * B / R c) c := by
    have h := ((hasDerivAt_id c).const_mul (2 * E * B)).const_add (E ^ 2 + B ^ 2)
    have hR' : HasDerivAt R (E * B / R c) c := by
      apply (h.sqrt (hRad c hc).ne').congr_deriv
      simp only [id_eq, mul_one, R, muonRecoilEnergy]
      ring
    exact (hR'.const_add (E + B)).sub_const m
  have hChange := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo
      (fun c hc => (hDeriv c hc).hasDerivWithinAt) hInj f
  rw [hImage] at hChange
  rw [hChange, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro c hc
  dsimp only
  rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos hE hB) (hR c hc))]
  unfold muonAngularWeight
  dsimp only [W, R]
  field_simp [Real.pi_ne_zero, (hR c hc).ne']
  ring

private noncomputable def muonWindowFraction (m ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (min (m * (p.1 + p.2 - 1)) ε - max (m * (max p.1 p.2 - 1)) (-ε)) 0 / (2 * ε)

private theorem muon_window_fraction_bounds (m ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) :
    0 ≤ muonWindowFraction m ε p ∧ muonWindowFraction m ε p ≤ 1 := by
  unfold muonWindowFraction
  refine ⟨div_nonneg (le_max_right _ _) (by positivity), (div_le_iff₀ (by positivity)).2 ?_⟩
  apply max_le
  · linarith [min_le_right (m * (p.1 + p.2 - 1)) ε,
      le_max_right (m * (max p.1 p.2 - 1)) (-ε)]
  · positivity

private theorem muon_integral_window (L U ε : ℝ) :
    (∫ w in Ioo L U, (Ioo (-ε) ε).indicator (fun _ => 1 / (2 * ε)) w) =
      max (min U ε - max L (-ε)) 0 / (2 * ε) := by
  rw [integral_indicator_const _ measurableSet_Ioo, measureReal_restrict_apply measurableSet_Ioo,
    inter_comm, Ioo_inter_Ioo, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal']
  simp [smul_eq_mul, div_eq_mul_inv]

private theorem muon_window_rate_eq (G m ε : ℝ) (hm : 0 < m) :
    muonEnergyWindowWidth G m ε =
      ∫ x in Ioo (0 : ℝ) 2, ∫ y in Ioo (0 : ℝ) 2,
        muonDalitzDensity G m y * muonWindowFraction m ε (x, y) := by
  unfold muonEnergyWindowWidth
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hE : 0 < m * x / 2 := div_pos (mul_pos hm hx.1) (by norm_num)
  have hB : 0 < m * y / 2 := div_pos (mul_pos hm hy.1) (by norm_num)
  have hlo : 2 * max (m * x / 2) (m * y / 2) - m = m * (max x y - 1) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (by gcongr)]
      ring
    · rw [max_eq_left h, max_eq_left (by gcongr)]
      ring
  have hhi : 2 * (m * x / 2 + m * y / 2) - m = m * (x + y - 1) := by ring
  dsimp only
  rw [muon_angular_energy_pushforward m _ _ hE hB, hlo, hhi, muon_integral_window]
  unfold muonDalitzDensity muonWindowFraction
  ring

private def muonDalitzTriangle : Set (ℝ × ℝ) :=
  {p | p.1 < 1 ∧ 1 - p.1 < p.2 ∧ p.2 < 1}

private theorem muon_triangle_measurable : MeasurableSet muonDalitzTriangle := by
  unfold muonDalitzTriangle
  exact (measurableSet_lt measurable_fst measurable_const).inter
    ((measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

private theorem muon_window_fraction_tendsto (m : ℝ) (hm : 0 < m) (p : ℝ × ℝ)
    (hx : p.1 ≠ 1) (hy : p.2 ≠ 1) (hs : p.2 ≠ 1 - p.1) :
    Tendsto (fun ε => muonWindowFraction m ε p) (𝓝[>] 0)
      (𝓝 (muonDalitzTriangle.indicator (fun _ => 1) p)) := by
  let L := m * (max p.1 p.2 - 1)
  let U := m * (p.1 + p.2 - 1)
  have hlo : L < 0 ↔ p.1 < 1 ∧ p.2 < 1 := by
    dsimp [L]
    rw [← mul_zero m, mul_lt_mul_iff_right₀ hm, sub_neg, max_lt_iff]
  have hhi : 0 < U ↔ 1 - p.1 < p.2 := by
    dsimp [U]
    rw [mul_pos_iff_of_pos_left hm]
    constructor <;> intro h <;> linarith
  have hL : L ≠ 0 := by
    dsimp [L]
    apply mul_ne_zero hm.ne'
    rcases le_total p.1 p.2 with h | h
    · simpa only [max_eq_right h, sub_ne_zero] using hy
    · simpa only [max_eq_left h, sub_ne_zero] using hx
  have hU : U ≠ 0 := mul_ne_zero hm.ne' (by intro hh; apply hs; linarith)
  by_cases h : p ∈ muonDalitzTriangle
  · rw [indicator_of_mem h]
    obtain ⟨hx', hs', hy'⟩ := h
    have hL' := hlo.mpr ⟨hx', hy'⟩
    have hU' := hhi.mpr hs'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min (neg_pos.2 hL') hU'))] with ε hε hb
    have hε' : 0 < ε := hε
    change ε < min (-L) U at hb
    have hh := lt_min_iff.mp hb
    change 1 = max (min U ε - max L (-ε)) 0 / (2 * ε)
    rw [min_eq_right hh.2.le, max_eq_right (by linarith [hh.1] : L ≤ -ε),
      max_eq_left (by linarith), show ε - -ε = 2 * ε by ring, div_self (by positivity)]
  · rw [indicator_of_notMem h]
    have hn : 0 < L ∨ U < 0 := by
      by_contra! hh
      have ⟨hx', hy'⟩ := hlo.mp (lt_of_le_of_ne hh.1 hL)
      have hs' := hhi.mp (lt_of_le_of_ne hh.2 hU.symm)
      exact h ⟨hx', hs', hy'⟩
    refine tendsto_const_nhds.congr' ?_
    rcases hn with hL' | hU'
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL')] with ε hε
      change ε < L at hε
      change 0 = max (min U ε - max L (-ε)) 0 / (2 * ε)
      rw [max_eq_right (by linarith [min_le_right U ε, le_max_left L (-ε)]), zero_div]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_pos.2 hU'))] with ε hε
      change ε < -U at hε
      change 0 = max (min U ε - max L (-ε)) 0 / (2 * ε)
      rw [max_eq_right (by linarith [min_le_left U ε, le_max_right L (-ε)]), zero_div]

private theorem muon_dalitz_product_integral (G m : ℝ) :
    (∫ x in Ioo (0 : ℝ) 2, ∫ y in Ioo (0 : ℝ) 2,
      muonDalitzTriangle.indicator (fun p => muonDalitzDensity G m p.2) (x, y)) =
      muonDecayWidth (muonDalitzDensity G m) := by
  let D := muonDalitzDensity G m
  have hInner (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (∫ y in Ioo (0 : ℝ) 2, muonDalitzTriangle.indicator (fun p => D p.2) (x, y)) =
        muonElectronSpectrum D x := by
    have hEq : (fun y => muonDalitzTriangle.indicator (fun p => D p.2) (x, y)) =
        (Ioo (1 - x) 1).indicator D := by
      funext y
      have he : (x, y) ∈ muonDalitzTriangle ↔ y ∈ Ioo (1 - x) 1 := by
        simp [muonDalitzTriangle, hx.2]
      by_cases hy : y ∈ Ioo (1 - x) 1
      · simp only [indicator_of_mem hy, indicator_of_mem (he.mpr hy)]
      · simp only [indicator_of_notMem hy, indicator_of_notMem (mt he.mp hy)]
    rw [hEq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo (by linarith [hx.2]) (by norm_num)),
      muonElectronSpectrum, intervalIntegral.integral_of_le (by linarith [hx.1]),
      integral_Ioc_eq_integral_Ioo]
  have hOuter (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 2) :
      (∫ y in Ioo (0 : ℝ) 2, muonDalitzTriangle.indicator (fun p => D p.2) (x, y)) =
      (Ioo (0 : ℝ) 1).indicator (muonElectronSpectrum D) x := by
    by_cases hx' : x < 1
    · rw [indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx.1, hx'⟩)]
      exact hInner x ⟨hx.1, hx'⟩
    · rw [indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun h => hx' h.2)]
      have hNeg (y : ℝ) : (x, y) ∉ muonDalitzTriangle := fun h => hx' h.1
      simp only [indicator_of_notMem (hNeg _), integral_zero]
  change (∫ x in Ioo (0 : ℝ) 2, ∫ y in Ioo (0 : ℝ) 2,
    muonDalitzTriangle.indicator (fun p => D p.2) (x, y)) = muonDecayWidth D
  rw [setIntegral_congr_fun measurableSet_Ioo hOuter,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo le_rfl (by norm_num)), muonDecayWidth,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

/-- The shrinking energy window gives the integrated massless tree-level
Fermi width, with both reduced-energy variables already integrated. -/
theorem muon_energy_window_width_tendsto (G m : ℝ) (hm : 0 < m) :
    Tendsto (muonEnergyWindowWidth G m) (𝓝[>] 0)
      (𝓝 (G ^ 2 * m ^ 5 / (192 * Real.pi ^ 3))) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 2)
  let ν := μ.prod μ
  let D := muonDalitzDensity G m
  let F (ε : ℝ) (p : ℝ × ℝ) := D p.2 * muonWindowFraction m ε p
  let F₀ := muonDalitzTriangle.indicator (fun p => D p.2)
  have hContinuous : Continuous D := by unfold D muonDalitzDensity; fun_prop
  have hD : Integrable D μ := hContinuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF (ε : ℝ) : Measurable (F ε) := by
    unfold F muonWindowFraction
    fun_prop
  have hDom : Integrable (fun p : ℝ × ℝ => ‖D p.2‖) ν := hD.norm.comp_snd μ
  have hBound (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) : ‖F ε p‖ ≤ ‖D p.2‖ := by
    obtain ⟨hn, h1⟩ := muon_window_fraction_bounds m ε hε p
    simp only [F, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg hn]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hAeNe (a : ℝ) : ∀ᵐ z ∂μ, z ≠ a := by
    apply ae_iff.mpr
    simp
  have hGood : ∀ᵐ p ∂ν, p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.2 ≠ 1 - p.1 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hAeNe 1] with x hx
      filter_upwards [hAeNe 1, hAeNe (1 - x)] with y hy hxy
      exact ⟨hx, hy, hxy⟩
    · exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
          (measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst)).compl)
  have hPoint : ∀ᵐ p ∂ν, Tendsto (fun ε => F ε p) (𝓝[>] 0) (𝓝 (F₀ p)) := by
    filter_upwards [hGood] with p hp
    have h := (muon_window_fraction_tendsto m hm p hp.1 hp.2.1 hp.2.2).const_mul (D p.2)
    by_cases hs : p ∈ muonDalitzTriangle
    · simpa only [F, F₀, indicator_of_mem hs, mul_one] using h
    · simpa only [F, F₀, indicator_of_notMem hs, mul_zero] using h
  have hLim : Tendsto (fun ε => ∫ p, F ε p ∂ν) (𝓝[>] 0) (𝓝 (∫ p, F₀ p ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ => ‖D p.2‖)
      (Eventually.of_forall fun ε => (hF ε).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Eventually.of_forall fun p => hBound ε hε p)
      hDom hPoint
  have hF₀Int : Integrable F₀ ν := (hD.comp_snd μ).indicator muon_triangle_measurable
  have hLimValue : (∫ p, F₀ p ∂ν) = G ^ 2 * m ^ 5 / (192 * Real.pi ^ 3) := by
    rw [integral_prod F₀ hF₀Int]
    exact (muon_dalitz_product_integral G m).trans (muon_fermi_width G m D hm rfl)
  rw [hLimValue] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hInt : Integrable (F ε) ν :=
    hDom.mono' (hF ε).aestronglyMeasurable (Eventually.of_forall (hBound ε hε))
  rw [integral_prod (F ε) hInt]
  exact (muon_window_rate_eq G m ε hm).symm

end Coelestis.ParticlePhysics
