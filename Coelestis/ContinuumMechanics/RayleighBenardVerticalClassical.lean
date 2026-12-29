import Coelestis.ContinuumMechanics.RayleighBenardVerticalReconstruction

/-!
# FL-20 · Classical vertical evolution at positive time

For a fixed horizontal wavenumber, arbitrary square-integrable initial data
define a strongly continuous odd-extension trajectory. At positive time the
trajectory has real representatives that satisfy the pressure-eliminated
Boussinesq equations and the free isothermal conditions. The weighted narrow
time-strip bounds justify spatial and temporal differentiation of the modal
series. Horizontal Fourier synthesis is a separate step.
-/

set_option autoImplicit false

open Filter MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped NNReal ENNReal Topology

namespace Coelestis.ContinuumMechanics

private noncomputable def rayleighFrequency (n : ℕ) : ℝ := (n.succ : ℝ) * Real.pi

private noncomputable def rayleighVerticalMultiplier (k : ℝ) (n : ℕ) : ℝ :=
  -(k ^ 2 + rayleighFrequency n ^ 2)

private noncomputable def verticalSineFlow (A : ℕ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∑' n, A n t * Real.sin (rayleighFrequency n * z)

private def SineStripBound (A : ℕ → ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) (τ R : ℝ), 0 < τ →
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc τ R →
      rayleighFrequency n ^ j * |A n t| ≤ b n

private theorem rayleighFrequency_one_le (n : ℕ) : 1 ≤ rayleighFrequency n := by
  have hn : 1 ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hπ : 1 ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  exact le_trans hn (le_mul_of_one_le_right (by positivity) hπ)

private theorem summable_at_strip (A : ℕ → ℝ → ℝ) (hA : SineStripBound A)
    (j : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable (fun n => rayleighFrequency n ^ j * |A n t|) := by
  obtain ⟨B, hB, hb⟩ := hA j t t ht
  exact hB.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg
    (zero_le_one.trans (rayleighFrequency_one_le n)) _) (abs_nonneg _)) (fun n => hb n t ⟨le_rfl, le_rfl⟩)

private theorem add_strip_bound {A B : ℕ → ℝ → ℝ} (hA : SineStripBound A)
    (hB : SineStripBound B) : SineStripBound (fun n t => A n t + B n t) := by
  intro j τ R hτ
  obtain ⟨a, ha, hab⟩ := hA j τ R hτ
  obtain ⟨b, hb, hbb⟩ := hB j τ R hτ
  refine ⟨fun n => a n + b n, ha.add hb, ?_⟩
  intro n t ht
  have hf : 0 ≤ rayleighFrequency n := zero_le_one.trans (rayleighFrequency_one_le n)
  calc
    _ ≤ rayleighFrequency n ^ j * (|A n t| + |B n t|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hf _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hab n t ht) (hbb n t ht)

private theorem const_mul_strip_bound {A : ℕ → ℝ → ℝ} (hA : SineStripBound A) (c : ℝ) :
    SineStripBound (fun n t => c * A n t) := by
  intro j τ R hτ
  obtain ⟨a, ha, hab⟩ := hA j τ R hτ
  refine ⟨fun n => |c| * a n, ha.mul_left _, ?_⟩
  intro n t ht
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hab n t ht) (abs_nonneg _)

private theorem vertical_multiplier_strip_bound (k : ℝ) {A : ℕ → ℝ → ℝ}
    (hA : SineStripBound A) : SineStripBound (fun n t => rayleighVerticalMultiplier k n * A n t) := by
  intro j τ R hτ
  obtain ⟨a, ha, hab⟩ := hA (j + 2) τ R hτ
  refine ⟨fun n => (1 + k ^ 2) * a n, ha.mul_left _, ?_⟩
  intro n t ht
  have hfreq := rayleighFrequency_one_le n
  have hf : 0 ≤ rayleighFrequency n := zero_le_one.trans hfreq
  have hsq : 1 ≤ rayleighFrequency n ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hfreq 2
  have hq : |rayleighVerticalMultiplier k n| ≤ (1 + k ^ 2) * rayleighFrequency n ^ 2 := by
    rw [rayleighVerticalMultiplier, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hsq)]
  calc
    _ = (rayleighFrequency n ^ j * |A n t|) * |rayleighVerticalMultiplier k n| := by
      rw [abs_mul]; ring
    _ ≤ (rayleighFrequency n ^ j * |A n t|) * ((1 + k ^ 2) * rayleighFrequency n ^ 2) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg (pow_nonneg hf _) (abs_nonneg _))
    _ = (1 + k ^ 2) * (rayleighFrequency n ^ (j + 2) * |A n t|) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hab n t ht) (by positivity)

private theorem sine_flow_summable (A : ℕ → ℝ → ℝ) (hA : SineStripBound A)
    (t : ℝ) (ht : 0 < t) (z : ℝ) :
    Summable (fun n => A n t * Real.sin (rayleighFrequency n * z)) :=
  (show Summable (fun n => |A n t|) by simpa using summable_at_strip A hA 0 t ht).of_norm_bounded
    fun n => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private theorem sine_flow_const_mul (A : ℕ → ℝ → ℝ) (c t z : ℝ) :
    verticalSineFlow (fun n s => c * A n s) t z = c * verticalSineFlow A t z := by
  simp only [verticalSineFlow, mul_assoc, tsum_mul_left]

private theorem sine_flow_add (A B : ℕ → ℝ → ℝ) (hA : SineStripBound A) (hB : SineStripBound B)
    (t : ℝ) (ht : 0 < t) (z : ℝ) :
    verticalSineFlow (fun n s => A n s + B n s) t z =
      verticalSineFlow A t z + verticalSineFlow B t z := by
  simpa only [verticalSineFlow, add_mul] using
    (sine_flow_summable A hA t ht z).tsum_add (sine_flow_summable B hB t ht z)

private theorem sine_flow_plates (A : ℕ → ℝ → ℝ) (t : ℝ) :
    verticalSineFlow A t 0 = 0 ∧ verticalSineFlow A t 1 = 0 := by
  have h (n : ℕ) : Real.sin (rayleighFrequency n * 1) = 0 := by
    rw [mul_one]
    exact Real.sin_nat_mul_pi n.succ
  simp only [verticalSineFlow, mul_zero, Real.sin_zero, h, tsum_zero, and_self]

set_option maxHeartbeats 800000 in
private theorem sine_flow_spatial (k : ℝ) (A : ℕ → ℝ → ℝ) (hA : SineStripBound A)
    (t : ℝ) (ht : 0 < t) :
    Differentiable ℝ (verticalSineFlow A t) ∧
      Differentiable ℝ (deriv (verticalSineFlow A t)) ∧
      rayleighBenardVertical k (verticalSineFlow A t) =
        verticalSineFlow (fun n s => rayleighVerticalMultiplier k n * A n s) t := by
  let g := fun n z => A n t * Real.sin (rayleighFrequency n * z)
  let g' := fun n z => A n t * rayleighFrequency n * Real.cos (rayleighFrequency n * z)
  let g'' := fun n z => -(A n t * rayleighFrequency n ^ 2) * Real.sin (rayleighFrequency n * z)
  have hb' (n : ℕ) (z : ℝ) : ‖g' n z‖ ≤ rayleighFrequency n ^ 1 * |A n t| := by
    have hn : 0 ≤ rayleighFrequency n := zero_le_one.trans (rayleighFrequency_one_le n)
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hn, pow_one]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hn) (Real.abs_cos_le_one _)).trans_eq
      (mul_comm _ _)
  have hb'' (n : ℕ) (z : ℝ) : ‖g'' n z‖ ≤ rayleighFrequency n ^ 2 * |A n t| := by
    dsimp only [g'']
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (rayleighFrequency n))]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (Real.abs_sin_le_one _)).trans_eq (mul_comm _ _)
  have hd₁ (z : ℝ) : HasDerivAt (verticalSineFlow A t) (∑' n, g' n z) z := by
    refine hasDerivAt_tsum (g := g) (g' := g') (y₀ := 0)
      (summable_at_strip A hA 1 t ht) (fun n y => ?_)
      hb' (sine_flow_summable A hA t ht 0) z
    have h := (((hasDerivAt_id y).const_mul (rayleighFrequency n)).sin.const_mul (A n t))
    refine h.congr_deriv ?_
    simp only [g', id_eq, mul_one]
    ring
  have hd₁Eq : deriv (verticalSineFlow A t) = fun z => ∑' n, g' n z :=
    funext fun z => (hd₁ z).deriv
  have hd₂ (z : ℝ) : HasDerivAt (deriv (verticalSineFlow A t)) (∑' n, g'' n z) z := by
    rw [hd₁Eq]
    refine hasDerivAt_tsum (g := g') (g' := g'') (y₀ := 0)
      (summable_at_strip A hA 2 t ht) (fun n y => ?_) hb''
      ((summable_at_strip A hA 1 t ht).of_norm_bounded fun n => hb' n 0) z
    have h := (((hasDerivAt_id y).const_mul (rayleighFrequency n)).cos.const_mul
      (A n t * rayleighFrequency n))
    refine h.congr_deriv ?_
    simp only [g'', id_eq, mul_one]
    ring
  refine ⟨fun z => (hd₁ z).differentiableAt, fun z => (hd₂ z).differentiableAt, ?_⟩
  funext z
  rw [rayleighBenardVertical, (hd₂ z).deriv]
  have hg'' : Summable (fun n => g'' n z) :=
    (summable_at_strip A hA 2 t ht).of_norm_bounded (fun n => hb'' n z)
  have hg : Summable (fun n => A n t * Real.sin (rayleighFrequency n * z)) :=
    sine_flow_summable A hA t ht z
  simp only [verticalSineFlow]
  rw [← tsum_mul_left, ← hg''.tsum_sub (hg.mul_left (k ^ 2))]
  congr 1
  funext n
  dsimp only [g'', rayleighVerticalMultiplier]
  ring

set_option maxHeartbeats 800000 in
private theorem sine_flow_time (A B : ℕ → ℝ → ℝ) (hA : SineStripBound A) (hB : SineStripBound B)
    (hD : ∀ n s, 0 < s → HasDerivAt (A n) (B n s) s) (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => verticalSineFlow A s z) (verticalSineFlow B t z) t := by
  obtain ⟨b, hb, hbound⟩ := hB 0 (t / 2) (2 * t) (half_pos ht)
  have htime : t ∈ Ioo (t / 2) (2 * t) := ⟨half_lt_self ht, by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n s => A n s * Real.sin (rayleighFrequency n * z))
    (g' := fun n s => B n s * Real.sin (rayleighFrequency n * z))
    (y₀ := t) (y := t) hb isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n s hs => (hD n s ((half_pos ht).trans hs.1)).mul_const _) (fun n s hs => ?_)
    htime (sine_flow_summable A hA t ht z) htime
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (by simpa only [pow_zero, one_mul] using hbound n s ⟨hs.1.le, hs.2.le⟩)

private theorem sine_flow_circle (A : ℕ → ℝ → ℝ) (hA : SineStripBound A)
    (t : ℝ) (ht : 0 < t) :
    ∃ F : C(AddCircle (2 : ℝ), ℂ),
      HasSum (fun n => (A n t : ℂ) • sineCircleMode n) F ∧
      ∀ z : ℝ, F (z : AddCircle (2 : ℝ)) = (verticalSineFlow A t z : ℂ) := by
  have hF : Summable (fun n => (A n t : ℂ) • sineCircleMode n) :=
    (show Summable (fun n => |A n t|) by simpa using summable_at_strip A hA 0 t ht).of_norm_bounded
      fun n => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_sineCircleMode_le n)
  refine ⟨_, hF.hasSum, ?_⟩
  intro z
  have hsumF := (ContinuousMap.evalCLM ℂ (z : AddCircle (2 : ℝ))).hasSum hF.hasSum
  have hsumf := Complex.ofRealCLM.hasSum (sine_flow_summable A hA t ht z).hasSum
  simp only [ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul, sineCircleMode_coe,
    PDE.Representations.intervalDirichletSineMode] at hsumF
  have hsumf' : HasSum (fun n => (A n t : ℂ) * (Real.sin (rayleighFrequency n * z) : ℂ))
      (verticalSineFlow A t z : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, verticalSineFlow, Complex.ofReal_mul] using hsumf
  exact hsumF.unique hsumf'

/-- The fixed-horizontal strong initial-value solution is classical at positive time
and attains the prescribed initial profiles in the (L²) norm of their odd extensions. -/
theorem rayleigh_benard_vertical_classical_ivp (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (w₀ θ₀ : ℝ → ℝ)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioc 0 1)))
    (hθ₀ : MemLp θ₀ 2 (volume.restrict (Ioc 0 1))) :
    ∃ (w θ : ℝ → ℝ → ℝ) (U V : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))),
      Continuous U ∧ Continuous V ∧
      U 0 = oddIntervalL2 w₀ hw₀ ∧ V 0 = oddIntervalL2 θ₀ hθ₀ ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) →
        ∃ F G : C(AddCircle (2 : ℝ), ℂ),
          ContinuousMap.toLp 2 haarAddCircle ℂ F = U t ∧
          ContinuousMap.toLp 2 haarAddCircle ℂ G = V t ∧
          ∀ z : ℝ, F (z : AddCircle (2 : ℝ)) = (w t z : ℂ) ∧
            G (z : AddCircle (2 : ℝ)) = (θ t z : ℂ)) ∧
      ∀ t > 0,
        w t 0 = 0 ∧ w t 1 = 0 ∧ θ t 0 = 0 ∧ θ t 1 = 0 ∧
        rayleighBenardVertical k (w t) 0 = 0 ∧ rayleighBenardVertical k (w t) 1 = 0 ∧
        (∀ z, DifferentiableAt ℝ (w t) z ∧ DifferentiableAt ℝ (deriv (w t)) z ∧
          DifferentiableAt ℝ (θ t) z ∧ DifferentiableAt ℝ (deriv (θ t)) z ∧
          DifferentiableAt ℝ (rayleighBenardVertical k (w t)) z ∧
          DifferentiableAt ℝ (deriv (rayleighBenardVertical k (w t))) z ∧
          HasDerivAt (fun s => rayleighBenardVertical k (w s) z)
            (Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z -
              Pr * Ra * k ^ 2 * θ t z) t ∧
          HasDerivAt (fun s => θ s z) (rayleighBenardVertical k (θ t) z + w t z) t) := by
  obtain ⟨W, T, U, V, hInit, hODE, hU, hV, hU₀, hV₀, hSum⟩ :=
    rayleigh_benard_vertical_l2_reconstruction k Pr Ra hPr w₀ θ₀ hw₀ hθ₀
  let Mw := 2 * ‖oddIntervalL2 w₀ hw₀‖
  let Mθ := 2 * ‖oddIntervalL2 θ₀ hθ₀‖
  have hW (n : ℕ) : Continuous (W n) :=
    continuous_iff_continuousAt.mpr (fun t => ((hODE n t).1).continuousAt)
  have hT (n : ℕ) : Continuous (T n) :=
    continuous_iff_continuousAt.mpr (fun t => ((hODE n t).2).continuousAt)
  have hWm : 0 ≤ Mw := by dsimp [Mw]; positivity
  have hTm : 0 ≤ Mθ := by dsimp [Mθ]; positivity
  have hB (n : ℕ) : |W n 0| ≤ Mw + Mθ ∧ |T n 0| ≤ Mw + Mθ := by
    rw [(hInit n).1, (hInit n).2]
    exact ⟨(norm_intervalCoefficient_le hw₀ n).trans (le_add_of_nonneg_right hTm),
      (norm_intervalCoefficient_le hθ₀ n).trans (le_add_of_nonneg_left hWm)⟩
  have hMajor (j : ℕ) (τ R : ℝ) (hτ : 0 < τ) :=
    rayleigh_benard_vertical_strip_majorant k Pr Ra hPr W T hW hT
      (fun n s _ => hODE n s) (Mw + Mθ) (add_nonneg hWm hTm) hB τ R hτ j
  have hWS : SineStripBound W := by
    intro j τ R hτ
    obtain ⟨b, hb, h⟩ := hMajor j τ R hτ
    exact ⟨b, hb, fun n t ht => (h n t ht).1⟩
  have hTS : SineStripBound T := by
    intro j τ R hτ
    obtain ⟨b, hb, h⟩ := hMajor j τ R hτ
    exact ⟨b, hb, fun n t ht => (h n t ht).2⟩
  let LW := fun n t => rayleighVerticalMultiplier k n * W n t
  let L₂W := fun n t => rayleighVerticalMultiplier k n * LW n t
  let LT := fun n t => rayleighVerticalMultiplier k n * T n t
  let DtLW := fun n t => Pr * L₂W n t + (-(Pr * Ra * k ^ 2)) * T n t
  let DtT := fun n t => LT n t + W n t
  have hLWS : SineStripBound LW := vertical_multiplier_strip_bound k hWS
  have hL₂WS : SineStripBound L₂W := vertical_multiplier_strip_bound k hLWS
  have hLTS : SineStripBound LT := vertical_multiplier_strip_bound k hTS
  have hDtLWS : SineStripBound DtLW := add_strip_bound (const_mul_strip_bound hL₂WS _)
    (const_mul_strip_bound hTS _)
  have hDtTS : SineStripBound DtT := add_strip_bound hLTS hWS
  have hDtLW (n : ℕ) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (LW n) (DtLW n t) t := by
    have hq : 0 < k ^ 2 + rayleighFrequency n ^ 2 := by
      have hpos : 0 < rayleighFrequency n := zero_lt_one.trans_le (rayleighFrequency_one_le n)
      exact add_pos_of_nonneg_of_pos (sq_nonneg k) (sq_pos_of_pos hpos)
    have hd := ((hODE n t).1.const_mul (rayleighVerticalMultiplier k n))
    refine hd.congr_deriv ?_
    dsimp only [DtLW, L₂W, LW, rayleighVerticalMultiplier]
    change -(k ^ 2 + rayleighFrequency n ^ 2) *
      (-(Pr * (k ^ 2 + rayleighFrequency n ^ 2)) * W n t +
        (Pr * Ra * k ^ 2 / (k ^ 2 + rayleighFrequency n ^ 2)) * T n t) = _
    field_simp [hq.ne']
    ring
  have hDtT (n : ℕ) (t : ℝ) (ht : 0 < t) : HasDerivAt (T n) (DtT n t) t :=
    (hODE n t).2.congr_deriv (by dsimp only [DtT, LT, rayleighVerticalMultiplier, rayleighFrequency]; ring)
  let w := verticalSineFlow W
  let θ := verticalSineFlow T
  refine ⟨w, θ, U, V, hU, hV, hU₀, hV₀, ?_, ?_⟩
  · intro t ht
    obtain ⟨F, hFsum, hF⟩ := sine_flow_circle W hWS t ht
    obtain ⟨G, hGsum, hG⟩ := sine_flow_circle T hTS t ht
    have hF' := (ContinuousMap.toLp 2 haarAddCircle ℂ).hasSum hFsum
    have hG' := (ContinuousMap.toLp 2 haarAddCircle ℂ).hasSum hGsum
    simp only [map_smul] at hF' hG'
    exact ⟨F, G, hF'.unique (hSum t).1, hG'.unique (hSum t).2, fun z => ⟨hF z, hG z⟩⟩
  · intro t ht
    obtain ⟨hw, hw', hLw⟩ := sine_flow_spatial k W hWS t ht
    obtain ⟨hθ, hθ', hLθ⟩ := sine_flow_spatial k T hTS t ht
    obtain ⟨hLwd, hLwd', hL₂w⟩ := sine_flow_spatial k LW hLWS t ht
    have hLw_at (s : ℝ) (hs : 0 < s) :
        rayleighBenardVertical k (w s) = verticalSineFlow LW s :=
      (sine_flow_spatial k W hWS s hs).2.2
    have hwPlate := sine_flow_plates W t
    have hθPlate := sine_flow_plates T t
    have hLwPlate := sine_flow_plates LW t
    refine ⟨hwPlate.1, hwPlate.2, hθPlate.1, hθPlate.2,
      by rw [hLw]; exact hLwPlate.1, by rw [hLw]; exact hLwPlate.2, ?_⟩
    intro z
    refine ⟨hw z, hw' z, hθ z, hθ' z, ?_, ?_, ?_, ?_⟩
    · rw [hLw]
      exact hLwd z
    · rw [hLw]
      exact hLwd' z
    · have hd := sine_flow_time LW DtLW hLWS hDtLWS hDtLW t z ht
      have he : (fun s => verticalSineFlow LW s z) =ᶠ[𝓝 t]
          (fun s => rayleighBenardVertical k (w s) z) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact congrFun (hLw_at s hs).symm z
      refine (hd.congr_of_eventuallyEq he.symm).congr_deriv ?_
      change verticalSineFlow DtLW t z =
        Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z -
          Pr * Ra * k ^ 2 * θ t z
      rw [hLw, hL₂w]
      dsimp only [DtLW]
      rw [sine_flow_add _ _ (const_mul_strip_bound hL₂WS _) (const_mul_strip_bound hTS _) t ht z,
        sine_flow_const_mul, sine_flow_const_mul]
      dsimp only [θ]
      ring
    · have hd := sine_flow_time T DtT hTS hDtTS hDtT t z ht
      refine hd.congr_deriv ?_
      change verticalSineFlow DtT t z = rayleighBenardVertical k (verticalSineFlow T t) z +
        verticalSineFlow W t z
      rw [hLθ]
      exact sine_flow_add LT W hLTS hWS t ht z

end Coelestis.ContinuumMechanics
