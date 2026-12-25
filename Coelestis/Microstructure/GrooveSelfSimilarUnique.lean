import Coelestis.Microstructure.GrooveExistence
import Coelestis.Microstructure.GrooveEnergyDifferentiation

/-!
# MK-22 · Self-similar t^(1/4) Mullins groove, unique in a finite-energy class

Setting: the small-slope surface-diffusion equation `h_t = -B h_xxxx` on the half-line
`x ≥ 0`, `B > 0`, flat initial surface, prescribed root slope `s`, zero root flux
(`h_xxx(0) = 0`) and decay at infinity (`GrooveSolution`).

Version: the linearized (small-slope, isotropic) groove of Mullins (1957). The groove
built in `GrooveExistence` from the biharmonic kernel is
`h(t,x) = (Bt)^(1/4) Y(x/(Bt)^(1/4))` with a C⁴ profile `Y` that solves
`4 Y'''' + Y - η Y' = 0`, has `Y'(0) = s`, `Y'''(0) = 0` and decays. Hence
`h(c⁴t, cx) = c h(t,x)`: width and depth grow as t^(1/4).

Uniqueness class (`GrooveEnergyClass`): a groove solution whose spatial derivatives of
order ≤ 3 decay at infinity, whose derivatives of order ≤ 4 are bounded, locally
uniformly in time, by one bounded integrable envelope on `x > 0`, and whose squared
spatial energy tends to zero as `t → 0⁺`. For two members the difference satisfies the
hypotheses of MK-44.2 (`groove_homogeneous_unique_of_dominated_time`), so they agree on
`t > 0, x > 0`. The constructed groove is a member: its profile and the first four
profile derivatives are `O((1 + η)⁻²)` because the kernel and its first two derivatives
are Schwartz functions.

Proof sketch: scaling `grooveScale B (c⁴t) = c · grooveScale B t`; Schwartz decay of the
kernel gives polynomial decay of `Y, …, Y''''` (the profile itself through the reduced
ODE `Y = ηY' - 4Y''''`); the envelope on the time ball `(t/2, 3t/2)` is
`A · (1 + |x|/L₂)⁻²`; the initial energy is at most `(L C)² ∫ (1+|x|)⁻²` once `L ≤ 1`.

Not covered: uniqueness outside the stated finite-energy class; the nonlinear
(large-slope) groove; evaporation-condensation (t^(1/2)) and volume-diffusion (t^(1/3))
grooving; anisotropic surface energy.
Catalogue ids: MK-22.2–MK-22.6. Written by Claude Opus 5.5 medium; MK-22.6 is a thin wrapper of
`groove_solution_exists` (`GrooveExistence`, GPT-6.2 Sol medium).
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Real Set Filter MeasureTheory
open scoped SchwartzMap Topology

/-- Finite-energy class in which the half-line groove problem is uniquely solvable:
decay of the derivatives of order ≤ 3, a bounded integrable envelope for the derivatives of
order ≤ 4 that is uniform on a time ball around each positive time, and vanishing initial
squared energy. -/
def GrooveEnergyClass (B slope : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  GrooveSolution B slope h ∧
  (∀ t > 0, ∀ k ≤ 3, Tendsto (iteratedDeriv k (h t)) atTop (𝓝 0)) ∧
  (∀ t > 0, ∃ δ, 0 < δ ∧ δ < t ∧ ∃ (b : ℝ → ℝ) (M : ℝ), IntegrableOn b (Ioi 0) ∧
    ∀ x > 0, b x ≤ M ∧ ∀ s ∈ Metric.ball t δ, ∀ k ≤ 4, |iteratedDeriv k (h s) x| ≤ b x) ∧
  Tendsto (fun t => ∫ x in Ioi 0, h t x ^ 2) (𝓝[>] 0) (𝓝 0)

private lemma groove_scale_mul {B c t : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (ht : 0 ≤ t) :
    grooveScale B (c ^ 4 * t) = c * grooveScale B t := by
  unfold grooveScale
  rw [show B * (c ^ 4 * t) = c ^ 4 * (B * t) by ring,
    Real.mul_rpow (by positivity) (mul_nonneg hB ht)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  norm_num

/-- The kernel-built groove is invariant under the surface-diffusion scaling `(t, x) ↦ (c⁴t, cx)`. -/
theorem groove_from_kernel_self_similar (K : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (s c t x : ℝ)
    (hc : 0 < c) (ht : 0 ≤ t) :
    grooveFromKernel K B s (c ^ 4 * t) (c * x) = c * grooveFromKernel K B s t x := by
  unfold grooveFromKernel
  rw [groove_scale_mul hB hc ht, mul_div_mul_left _ _ hc.ne']
  ring

private lemma groove_class_sq_integrable {B slope : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : GrooveEnergyClass B slope g) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun x => g t x ^ 2) (Ioi 0) := by
  obtain ⟨δ, hδ, -, b, M, hb, hbM⟩ := hg.2.2.1 t ht
  have htb : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  refine Integrable.mono' (hb.const_mul M) ?_ ?_
  · exact ((hg.1.1 t ht).continuous.pow 2).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    obtain ⟨hbx, hder⟩ := hbM x hx
    have h0 := hder t htb 0 (by norm_num)
    rw [iteratedDeriv_zero] at h0
    have hb0 : 0 ≤ b x := (abs_nonneg _).trans h0
    rw [Real.norm_eq_abs, abs_pow, pow_two]
    calc |g t x| * |g t x| ≤ b x * M :=
          mul_le_mul h0 (h0.trans hbx) (abs_nonneg _) hb0
      _ = M * b x := mul_comm _ _

/-- Two members of the finite-energy class with the same data agree at positive times. -/
theorem groove_energy_class_unique {B slope : ℝ} (hB : 0 ≤ B) {g h : ℝ → ℝ → ℝ}
    (hg : GrooveEnergyClass B slope g) (hh : GrooveEnergyClass B slope h) :
    ∀ t > 0, ∀ x > 0, g t x = h t x := by
  obtain ⟨solg, gfar, genv, ginit⟩ := hg
  obtain ⟨solh, hfar, henv, hinit⟩ := hh
  let D : ℕ → ℝ → ℝ → ℝ := fun k t x => iteratedDeriv k (g t) x - iteratedDeriv k (h t) x
  let u : ℝ → ℝ → ℝ := fun t x => g t x - h t x
  have huD : ∀ t, u t = D 0 t := fun t => funext fun x => by simp [u, D]
  have hDer : ∀ t > 0, ∀ k < 4, ∀ x, HasDerivAt (D k t) (D (k + 1) t x) x := by
    intro t ht k hk x
    have hk' : (k : WithTop ℕ∞) < 4 := by exact_mod_cast hk
    have hgk := (solg.1 t ht).differentiable_iteratedDeriv k hk'
    have hhk := (solh.1 t ht).differentiable_iteratedDeriv k hk'
    have hsub := (hgk x).hasDerivAt.sub (hhk x).hasDerivAt
    show HasDerivAt (fun y => iteratedDeriv k (g t) y - iteratedDeriv k (h t) y)
      (iteratedDeriv (k + 1) (g t) x - iteratedDeriv (k + 1) (h t) x) x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact hsub
  have hDcont : ∀ t > 0, ∀ k ≤ 4, Continuous (D k t) := by
    intro t ht k hk
    have hk' : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hk
    exact ((solg.1 t ht).continuous_iteratedDeriv k hk').sub
      ((solh.1 t ht).continuous_iteratedDeriv k hk')
  -- a common envelope for products of difference derivatives
  have hEnv : ∀ t > 0, ∃ δ, 0 < δ ∧ δ < t ∧ ∃ (e : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      IntegrableOn e (Ioi 0) ∧ ∀ x > 0, ∀ s ∈ Metric.ball t δ, ∀ i ≤ 4, ∀ j ≤ 4,
        |D i s x * D j s x| ≤ M * e x := by
    intro t ht
    obtain ⟨δ₁, hδ₁, hδ₁t, b₁, M₁, hb₁, hB₁⟩ := genv t ht
    obtain ⟨δ₂, hδ₂, hδ₂t, b₂, M₂, hb₂, hB₂⟩ := henv t ht
    have hM₁ : 0 ≤ M₁ := by
      obtain ⟨h1, h2⟩ := hB₁ 1 one_pos
      exact ((abs_nonneg _).trans (h2 t (Metric.mem_ball_self hδ₁) 0 (by norm_num))).trans h1
    have hM₂ : 0 ≤ M₂ := by
      obtain ⟨h1, h2⟩ := hB₂ 1 one_pos
      exact ((abs_nonneg _).trans (h2 t (Metric.mem_ball_self hδ₂) 0 (by norm_num))).trans h1
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans_lt hδ₁t,
      fun x => b₁ x + b₂ x, M₁ + M₂, add_nonneg hM₁ hM₂, hb₁.add hb₂, ?_⟩
    intro x hx s hs i hi j hj
    have hs₁ : s ∈ Metric.ball t δ₁ := Metric.ball_subset_ball (min_le_left _ _) hs
    have hs₂ : s ∈ Metric.ball t δ₂ := Metric.ball_subset_ball (min_le_right _ _) hs
    obtain ⟨hx₁, hd₁⟩ := hB₁ x hx
    obtain ⟨hx₂, hd₂⟩ := hB₂ x hx
    have hD : ∀ k ≤ 4, |D k s x| ≤ b₁ x + b₂ x := fun k hk =>
      (abs_sub _ _).trans (add_le_add (hd₁ s hs₁ k hk) (hd₂ s hs₂ k hk))
    have he0 : 0 ≤ b₁ x + b₂ x := (abs_nonneg _).trans (hD 0 (by norm_num))
    rw [abs_mul]
    calc |D i s x| * |D j s x| ≤ (b₁ x + b₂ x) * (M₁ + M₂) :=
          mul_le_mul (hD i hi) ((hD j hj).trans (add_le_add hx₁ hx₂)) (abs_nonneg _) he0
      _ = (M₁ + M₂) * (b₁ x + b₂ x) := mul_comm _ _
  have hProd : ∀ t > 0, ∀ i ≤ 4, ∀ j ≤ 4,
      IntegrableOn (fun x => D i t x * D j t x) (Ioi 0) := by
    intro t ht i hi j hj
    obtain ⟨δ, hδ, -, e, M, -, he, hbound⟩ := hEnv t ht
    refine Integrable.mono' (he.const_mul M)
      (((hDcont t ht i hi).mul (hDcont t ht j hj)).aestronglyMeasurable) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      hbound x hx t (Metric.mem_ball_self hδ) i hi j hj
  have hFar : ∀ t > 0, ∀ k ≤ 3, Tendsto (D k t) atTop (𝓝 0) := by
    intro t ht k hk
    simpa only [sub_zero] using (gfar t ht k hk).sub (hfar t ht k hk)
  have hL2 : ∀ t > 0, IntegrableOn (fun x => u t x ^ 2) (Ioi 0) := by
    intro t ht
    simpa only [huD, pow_two] using hProd t ht 0 (by norm_num) 0 (by norm_num)
  refine groove_homogeneous_unique_of_dominated_time B hB u (D 1) (D 2) (D 3) (D 4)
    ?_ ?_ ?_ ?_ hL2 ?_ ?_ ?_ ?_ ?_ |> fun hzero t ht x hx => sub_eq_zero.mp (hzero t ht x hx)
  · intro t ht x _
    rw [huD]
    exact ⟨hDer t ht 0 (by norm_num) x, hDer t ht 1 (by norm_num) x,
      hDer t ht 2 (by norm_num) x, hDer t ht 3 (by norm_num) x⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · simp only [D, iteratedDeriv_one, (solg.2.2.2.1 t ht).1, (solh.2.2.2.1 t ht).1, sub_self]
    · simp only [D, (solg.2.2.2.1 t ht).2, (solh.2.2.2.1 t ht).2, sub_self]
  · intro t ht
    rw [huD]
    exact ⟨hProd t ht 0 (by norm_num) 4 le_rfl, hProd t ht 1 (by norm_num) 3 (by norm_num),
      hProd t ht 2 (by norm_num) 2 (by norm_num)⟩
  · intro t ht
    rw [huD]
    refine ⟨?_, ?_⟩
    · show Tendsto (fun x => D 0 t x * D 3 t x) atTop (𝓝 0)
      simpa only [mul_zero] using (hFar t ht 0 (by norm_num)).mul (hFar t ht 3 le_rfl)
    · show Tendsto (fun x => D 1 t x * D 2 t x) atTop (𝓝 0)
      simpa only [mul_zero] using (hFar t ht 1 (by norm_num)).mul (hFar t ht 2 (by norm_num))
  · intro s hs
    rw [huD]
    exact (hDcont s hs 0 (by norm_num)).aestronglyMeasurable
  · intro t ht
    exact (hDcont t ht 4 le_rfl).aestronglyMeasurable
  · intro s hs x hx
    apply ((solg.2.2.2.2 s hs x hx).sub (solh.2.2.2.2 s hs x hx)).congr_deriv
    simp only [D]
    ring
  · intro t ht
    obtain ⟨δ, hδ, hδt, e, M, hM, he, hbound⟩ := hEnv t ht
    refine ⟨δ, fun x => 2 * B * M * e x, hδ, hδt, (he.const_mul (2 * B * M)), ?_⟩
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx s hs => ?_
    have hb := hbound x hx s hs 0 (by norm_num) 4 le_rfl
    rw [Real.norm_eq_abs, show u s x = D 0 s x by rw [huD]]
    rw [show -2 * B * (D 0 s x * D 4 s x) = -(2 * B) * (D 0 s x * D 4 s x) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * B)]
    calc 2 * B * |D 0 s x * D 4 s x| ≤ 2 * B * (M * e x) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * B * M * e x := by ring
  · -- vanishing initial energy of the difference
    have hupper : Tendsto (fun t => 2 * (∫ x in Ioi 0, g t x ^ 2) + 2 * ∫ x in Ioi 0, h t x ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (ginit.const_mul 2).add (hinit.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hg2 := groove_class_sq_integrable ⟨solg, gfar, genv, ginit⟩ t ht
      have hh2 := groove_class_sq_integrable ⟨solh, hfar, henv, hinit⟩ t ht
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hg2.const_mul 2)
        (hh2.const_mul 2)]
      refine integral_mono (hL2 t ht) ((hg2.const_mul 2).add (hh2.const_mul 2)) fun x => ?_
      simp only [u]
      nlinarith [sq_nonneg (g t x + h t x)]

/-! ### The kernel-built groove lies in the finite-energy class -/

private lemma groove_tail_hasDerivAt {g : ℝ → ℝ} (hc : Continuous g) (hi : Integrable g)
    (x : ℝ) : HasDerivAt (grooveTail g) (-g x) x := by
  have hlocal :
      grooveTail g =ᶠ[𝓝 x] (fun z => (∫ y in z..x, g y) + grooveTail g x) :=
    Eventually.of_forall fun z =>
      (intervalIntegral.integral_interval_add_Ioi (a := z) (b := x)
        hi.integrableOn hi.integrableOn).symm
  exact ((intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const
    (grooveTail g x)).congr_of_eventuallyEq hlocal

/-- The weight `(1 + |x|)⁻²`. -/
private noncomputable def gw (x : ℝ) : ℝ := 1 / (1 + |x|) ^ 2

private lemma gw_nonneg (x : ℝ) : 0 ≤ gw x := by unfold gw; positivity

private lemma gw_le_one (x : ℝ) : gw x ≤ 1 := by
  unfold gw
  exact div_le_one_of_le₀ (one_le_pow₀ (by linarith [abs_nonneg x])) (by positivity)

private lemma groove_weight_integrable : Integrable gw := by
  unfold gw
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hpos : 0 < 1 + |x| := by positivity
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg hpos.le, one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma groove_weight_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n m : ℕ} (hnm : n ≤ m) :
    1 / (1 + b) ^ m ≤ 1 / (1 + a) ^ n := by
  have h1a : 1 ≤ 1 + a := by linarith
  have h1b : 1 ≤ 1 + b := by linarith
  calc 1 / (1 + b) ^ m ≤ 1 / (1 + b) ^ n :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1b hnm)
    _ ≤ 1 / (1 + a) ^ n :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) n)

private lemma groove_from_kernel_energy_class {K : ℝ → ℝ} (hc : ContDiff ℝ 2 K)
    (hi : Integrable K) (hm : Integrable (fun y => y * K y)) (hzero : deriv K 0 = 0)
    (hmass : grooveTail K 0 = 1/2)
    (hode : ∀ x, HasDerivAt (deriv (deriv K)) (x * K x / 4) x)
    (hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0))
    (hbound : ∃ C, ∀ y ≥ 0, |K y| ≤ C * (1 / (1 + y) ^ 5) ∧
      |deriv K y| ≤ C * (1 / (1 + y) ^ 2) ∧ |deriv (deriv K) y| ≤ C * (1 / (1 + y) ^ 2))
    {B : ℝ} (hB : 0 < B) (s : ℝ) : GrooveEnergyClass B s (grooveFromKernel K B s) := by
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := by
    have h := (hC 0 le_rfl).1
    norm_num at h
    exact (abs_nonneg _).trans h
  let Y := grooveProfile K s
  let L := grooveScale B
  have hwInt := groove_weight_integrable
  obtain ⟨hY4, -, -, hReduced⟩ := groove_profile_ode hc hi hm hzero hmass hode hdecay s
  have hY1 : deriv Y = fun x => 2 * s * grooveTail K x :=
    funext fun x => (groove_profile_deriv hc.continuous hi hm s x).deriv
  have hY2 : deriv (deriv Y) = fun x => -(2 * s) * K x := by
    rw [hY1]
    funext x
    exact ((groove_tail_hasDerivAt hc.continuous hi x).const_mul (2 * s)).deriv.trans (by ring)
  have hShift (n : ℕ) (x : ℝ) : iteratedDeriv (n + 2) Y x = -(2 * s) * iteratedDeriv n K x := by
    rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ', hY2,
      iteratedDeriv_const_mul_field]
  -- tail bound from the kernel decay
  set I := ∫ x, gw x with hIdef
  have hI0 : 0 ≤ I := integral_nonneg gw_nonneg
  have hTail : ∀ η ≥ 0, |grooveTail K η| ≤ C * I * (1 / (1 + η) ^ 3) := by
    intro η hη
    have hmaj : Integrable (fun y => C * (1 / (1 + η) ^ 3) * gw y) (volume.restrict (Ioi η)) :=
      (hwInt.const_mul _).integrableOn
    have hle := norm_integral_le_of_norm_le hmaj (ae_restrict_of_forall_mem measurableSet_Ioi
      fun y (hy : η < y) => by
        have hy0 : 0 ≤ y := hη.trans hy.le
        rw [Real.norm_eq_abs]
        refine (hC y hy0).1.trans ?_
        simp only [gw, abs_of_nonneg hy0]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC0
        have h1y : 0 < 1 + y := by linarith
        rw [div_mul_div_comm, one_mul]
        exact one_div_le_one_div_of_le (by positivity)
          (by rw [show 5 = 3 + 2 by rfl, pow_add]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)))
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    rw [integral_const_mul]
    have hsub : ∫ y in Ioi η, gw y ≤ I :=
      setIntegral_le_integral hwInt (Eventually.of_forall gw_nonneg)
    calc C * (1 / (1 + η) ^ 3) * ∫ y in Ioi η, gw y ≤ C * (1 / (1 + η) ^ 3) * I :=
          mul_le_mul_of_nonneg_left hsub (mul_nonneg hC0 (by positivity))
      _ = C * I * (1 / (1 + η) ^ 3) := by ring
  -- profile bound
  obtain ⟨C', hC'def⟩ : ∃ C', C' = 2 * |s| * C * (I + 4) := ⟨_, rfl⟩
  have hsC : 0 ≤ 2 * |s| * C := mul_nonneg (by positivity) hC0
  have hC'0 : 0 ≤ C' := by rw [hC'def]; exact mul_nonneg hsC (by linarith)
  have hsC' : 2 * |s| * C ≤ C' := by
    rw [hC'def]; nlinarith [mul_nonneg hsC hI0]
  have hK : ∀ n ≤ 2, ∀ η ≥ 0, |iteratedDeriv (n + 2) Y η| ≤ 2 * |s| * C * (1 / (1 + η) ^ 2) := by
    intro n hn η hη
    rw [hShift, abs_mul, abs_neg, abs_mul, abs_two]
    have hKn : |iteratedDeriv n K η| ≤ C * (1 / (1 + η) ^ 2) := by
      interval_cases n
      · rw [iteratedDeriv_zero]
        exact (hC η hη).1.trans (mul_le_mul_of_nonneg_left
          (groove_weight_mono hη le_rfl (by norm_num)) hC0)
      · rw [iteratedDeriv_one]; exact (hC η hη).2.1
      · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hC η hη).2.2
    calc 2 * |s| * |iteratedDeriv n K η| ≤ 2 * |s| * (C * (1 / (1 + η) ^ 2)) :=
          mul_le_mul_of_nonneg_left hKn (by positivity)
      _ = 2 * |s| * C * (1 / (1 + η) ^ 2) := by ring
  have hY1b : ∀ η ≥ 0, |deriv Y η| ≤ 2 * |s| * C * I * (1 / (1 + η) ^ 3) := by
    intro η hη
    rw [hY1]
    simp only
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |s| * |grooveTail K η| ≤ 2 * |s| * (C * I * (1 / (1 + η) ^ 3)) :=
          mul_le_mul_of_nonneg_left (hTail η hη) (by positivity)
      _ = 2 * |s| * C * I * (1 / (1 + η) ^ 3) := by ring
  have hProfile : ∀ k ≤ 4, ∀ η ≥ 0, |iteratedDeriv k Y η| ≤ C' * (1 / (1 + η) ^ 2) := by
    intro k hk η hη
    have hw0 : 0 ≤ 1 / (1 + η) ^ 2 := by positivity
    have hKC : ∀ n ≤ 2, |iteratedDeriv (n + 2) Y η| ≤ C' * (1 / (1 + η) ^ 2) := fun n hn =>
      (hK n hn η hη).trans (mul_le_mul_of_nonneg_right hsC' hw0)
    interval_cases k
    · rw [iteratedDeriv_zero]
      have hode' := hReduced η
      have hY : Y η = η * deriv Y η - 4 * iteratedDeriv 4 Y η := by linarith
      have h4 := hK 2 le_rfl η hη
      have h1 := hY1b η hη
      have hη3 : η * (1 / (1 + η) ^ 3) ≤ 1 / (1 + η) ^ 2 := by
        have hpos : 0 < 1 + η := by linarith
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hpos 2, pow_pos hpos 3]
      have hcoef : 0 ≤ 2 * |s| * C * I := mul_nonneg hsC hI0
      have hmul := mul_le_mul_of_nonneg_left hη3 hcoef
      rw [hY]
      calc |η * deriv Y η - 4 * iteratedDeriv 4 Y η|
          ≤ η * |deriv Y η| + 4 * |iteratedDeriv 4 Y η| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ η * (2 * |s| * C * I * (1 / (1 + η) ^ 3)) + 4 * (2 * |s| * C * (1 / (1 + η) ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hη) (mul_le_mul_of_nonneg_left h4 (by norm_num))
        _ ≤ C' * (1 / (1 + η) ^ 2) := by
            rw [hC'def]; nlinarith [hmul]
    · rw [iteratedDeriv_one]
      refine (hY1b η hη).trans ?_
      have hI' : 2 * |s| * C * I ≤ C' := by rw [hC'def]; nlinarith [hsC]
      exact mul_le_mul hI' (groove_weight_mono hη le_rfl (by norm_num)) (by positivity) hC'0
    · exact hKC 0 (by norm_num)
    · exact hKC 1 (by norm_num)
    · exact hKC 2 le_rfl
  -- spatial derivatives of the scaled groove
  have hsol := groove_solution_from_kernel hc hi hm hzero hmass hode hdecay hB s
  have hpos : ∀ t > 0, 0 < L t := fun t ht => Real.rpow_pos_of_pos (mul_pos hB ht) _
  have hspatial : ∀ t x : ℝ, ∀ n ≤ 4, iteratedDeriv n (grooveFromKernel K B s t) x =
      L t * ((L t)⁻¹ ^ n * iteratedDeriv n Y (x / L t)) := by
    intro t x n hn
    have hn' : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
    change iteratedDeriv n (fun y => L t * Y (y / L t)) x = _
    simp_rw [div_eq_inv_mul]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (hY4.of_le hn')]
  have hDerBound : ∀ t > 0, ∀ x ≥ 0, ∀ n ≤ 4, |iteratedDeriv n (grooveFromKernel K B s t) x| ≤
      L t * (L t)⁻¹ ^ n * (C' * (1 / (1 + x / L t) ^ 2)) := by
    intro t ht x hx n hn
    have hL := hpos t ht
    rw [hspatial t x n hn, abs_mul, abs_mul, abs_of_pos hL, abs_pow, abs_inv, abs_of_pos hL,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hProfile n hn _ (div_nonneg hx hL.le)) (by positivity)
  refine ⟨hsol, ?_, ?_, ?_⟩
  · -- decay of the derivatives at infinity
    intro t ht k hk
    have hL := hpos t ht
    have h1 : Tendsto (fun x => (1 + x / L t) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_div_const hL))
    have h2 : Tendsto (fun x => 1 / (1 + x / L t) ^ 2) atTop (𝓝 0) := by
      exact Tendsto.congr (fun x => by simp [one_div]) h1.inv_tendsto_atTop
    have hmaj : Tendsto (fun x => L t * (L t)⁻¹ ^ k * (C' * (1 / (1 + x / L t) ^ 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (h2.const_mul C').const_mul (L t * (L t)⁻¹ ^ k)
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    exact hDerBound t ht x hx k (by omega)
  · -- a bounded integrable envelope on the time ball (t/2, 3t/2)
    intro t ht
    have hL₁ : 0 < L (t / 2) := hpos _ (by linarith)
    have hL₂ : 0 < L (3 * t / 2) := hpos _ (by linarith)
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → L a ≤ L b := fun a b ha hab =>
      Real.rpow_le_rpow (mul_nonneg hB.le ha) (mul_le_mul_of_nonneg_left hab hB.le)
        (by norm_num)
    have hA : 0 < L (3 * t / 2) * (1 + (L (t / 2))⁻¹) ^ 4 := by positivity
    refine ⟨t / 2, by linarith, by linarith,
      fun x => L (3 * t / 2) * (1 + (L (t / 2))⁻¹) ^ 4 * C' * gw (x / L (3 * t / 2)),
      L (3 * t / 2) * (1 + (L (t / 2))⁻¹) ^ 4 * C', ?_, ?_⟩
    · exact ((hwInt.comp_div hL₂.ne').const_mul _).integrableOn
    · intro x hx
      refine ⟨mul_le_of_le_one_right (mul_nonneg hA.le hC'0) (gw_le_one _), ?_⟩
      intro r hr k hk
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      have hr0 : 0 < r := by linarith
      have hLr := hpos r hr0
      have hL1r : L (t / 2) ≤ L r := hmono _ _ (by linarith) (by linarith)
      have hLr2 : L r ≤ L (3 * t / 2) := hmono _ _ hr0.le (by linarith)
      refine (hDerBound r hr0 x hx.le k hk).trans ?_
      have hinv : (L r)⁻¹ ≤ 1 + (L (t / 2))⁻¹ := by
        have := inv_anti₀ hL₁ hL1r
        linarith [inv_pos.mpr hL₁]
      have hpow : (L r)⁻¹ ^ k ≤ (1 + (L (t / 2))⁻¹) ^ 4 :=
        (pow_le_pow_left₀ (by positivity) hinv k).trans
          (pow_le_pow_right₀ (by linarith [inv_pos.mpr hL₁]) hk)
      have hfac : L r * (L r)⁻¹ ^ k ≤ L (3 * t / 2) * (1 + (L (t / 2))⁻¹) ^ 4 :=
        mul_le_mul hLr2 hpow (by positivity) hL₂.le
      have hwx : 1 / (1 + x / L r) ^ 2 ≤ gw (x / L (3 * t / 2)) := by
        unfold gw
        rw [abs_of_nonneg (div_nonneg hx.le hL₂.le)]
        exact groove_weight_mono (div_nonneg hx.le hL₂.le)
          (div_le_div_of_nonneg_left hx.le hLr hLr2) le_rfl
      calc L r * (L r)⁻¹ ^ k * (C' * (1 / (1 + x / L r) ^ 2))
          ≤ L (3 * t / 2) * (1 + (L (t / 2))⁻¹) ^ 4 * (C' * gw (x / L (3 * t / 2))) :=
            mul_le_mul hfac (mul_le_mul_of_nonneg_left hwx hC'0)
              (mul_nonneg hC'0 (by positivity)) hA.le
        _ = L (3 * t / 2) * (1 + (L (t / 2))⁻¹) ^ 4 * C' * gw (x / L (3 * t / 2)) := by ring
  · -- vanishing initial energy
    have hL0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous L :=
        (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
      have hzeroL : L 0 = 0 := by simp [L, grooveScale, Real.zero_rpow]
      simpa only [hzeroL] using
        (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hmaj : Tendsto (fun t => (L t * C') ^ 2 * I) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hL0.mul_const C').pow 2).mul_const I
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, hL0.eventually (Iic_mem_nhds one_pos)] with t ht hL1
    have hLt := hpos t ht
    have hpt : ∀ x ≥ 0, grooveFromKernel K B s t x ^ 2 ≤ (L t * C') ^ 2 * gw x := by
      intro x hx
      have hb := hDerBound t ht x hx 0 (by norm_num)
      rw [iteratedDeriv_zero, pow_zero, mul_one] at hb
      have hwx : 1 / (1 + x / L t) ^ 2 ≤ gw x := by
        unfold gw
        rw [abs_of_nonneg hx]
        exact groove_weight_mono hx (le_div_self hx hLt hL1) le_rfl
      have h1 : |grooveFromKernel K B s t x| ≤ L t * C' * gw x := by
        refine hb.trans (le_of_le_of_eq
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwx hC'0) hLt.le) ?_)
        ring
      calc grooveFromKernel K B s t x ^ 2 = |grooveFromKernel K B s t x| ^ 2 := (sq_abs _).symm
        _ ≤ (L t * C' * gw x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (L t * C') ^ 2 * (gw x * gw x) := by ring
        _ ≤ (L t * C') ^ 2 * gw x :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (gw_nonneg x) (gw_le_one x))
              (sq_nonneg _)
    have hint : IntegrableOn (fun x => grooveFromKernel K B s t x ^ 2) (Ioi 0) :=
      Integrable.mono' ((hwInt.const_mul ((L t * C') ^ 2)).integrableOn)
        ((hsol.1 t ht).continuous.pow 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpt x (le_of_lt hx))
    calc ∫ x in Ioi 0, grooveFromKernel K B s t x ^ 2
        ≤ ∫ x in Ioi 0, (L t * C') ^ 2 * gw x :=
          setIntegral_mono_on hint (hwInt.const_mul _).integrableOn measurableSet_Ioi
            fun x hx => hpt x (le_of_lt hx)
      _ = (L t * C') ^ 2 * ∫ x in Ioi 0, gw x := integral_const_mul _ _
      _ ≤ (L t * C') ^ 2 * I :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hwInt (Eventually.of_forall gw_nonneg)) (sq_nonneg _)

/-- MK-22 headline. For every `B > 0` and root slope `s` there is a groove solution of the
finite-energy class that is self-similar, `h(t,x) = (Bt)^(1/4) Y(x/(Bt)^(1/4))` with a decaying
C⁴ profile solving `4 Y'''' + Y - η Y' = 0`, `Y'(0) = s`, `Y'''(0) = 0`; it is invariant under
the scaling `(t, x) ↦ (c⁴t, cx)`, so width and depth grow as t^(1/4); and it is the only
solution in the class. -/
theorem groove_self_similar_unique {B : ℝ} (hB : 0 < B) (s : ℝ) :
    ∃ h : ℝ → ℝ → ℝ, GrooveEnergyClass B s h ∧
      (∃ Y : ℝ → ℝ, ContDiff ℝ 4 Y ∧ deriv Y 0 = s ∧ iteratedDeriv 3 Y 0 = 0 ∧
        Tendsto Y atTop (𝓝 0) ∧ (∀ η, 4 * iteratedDeriv 4 Y η + Y η - η * deriv Y η = 0) ∧
        ∀ t x, h t x = (B * t) ^ (1 / 4 : ℝ) * Y (x / (B * t) ^ (1 / 4 : ℝ))) ∧
      (∀ c > 0, ∀ t > 0, ∀ x, h (c ^ 4 * t) (c * x) = c * h t x) ∧
      ∀ g, GrooveEnergyClass B s g → ∀ t > 0, ∀ x > 0, g t x = h t x := by
  let c := 2 * π
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let dilation := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  let unitMultiplier := grooveMultiplier 1 (le_refl 1)
  let dilated := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ dilation unitMultiplier
  let f : 𝓢(ℝ, ℂ) := dilated.postcompCLM Complex.ofRealCLM
  have hvalue (x : ℝ) : f x = (Real.exp (-((c * x)^4)) : ℂ) := by
    change (grooveWeight 1 (dilation x) : ℂ) = _
    rw [ContinuousLinearEquiv.unitsEquivAut_apply]
    simp [grooveWeight, mul_comm c x]
  have hzero : f 0 = 1 := by rw [hvalue]; simp
  have heven (x : ℝ) : f (-x) = f x := by
    rw [hvalue, hvalue]
    congr 2
    ring
  have hderiv (x : ℝ) : HasDerivAt f (-4 * (2 * (π : ℂ))^4 * x^3 * f x) x := by
    have hreal := ((((hasDerivAt_id x).const_mul c).pow 4).neg).exp
    have hcomplex := hreal.ofReal_comp
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one, Nat.reduceSub, Nat.cast_ofNat] at hcomplex
    rw [show (fun y : ℝ => (Real.exp (-((c * y)^4)) : ℂ)) = (f : ℝ → ℂ) by
      exact funext fun y => (hvalue y).symm] at hcomplex
    apply hcomplex.congr_deriv
    rw [hvalue]
    dsimp [c]
    push_cast
    ring
  let K := grooveRealKernel f
  have hmoment : Integrable (fun x => x * K x) := by
    have h := (SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x) K).integrable (μ := volume)
    simpa only [SchwartzMap.smulLeftCLM_apply Function.HasTemperateGrowth.id',
      Pi.smul_def, smul_eq_mul] using h
  have hFourierDeriv (g : 𝓢(ℝ, ℂ)) :
      deriv (grooveRealKernel g) = (grooveRealKernel (grooveFreq g) : ℝ → ℝ) :=
    funext fun x => (groove_real_kernel_deriv g x).deriv
  have hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0) := by
    change Tendsto (deriv (deriv (grooveRealKernel f))) atTop (𝓝 0)
    rw [hFourierDeriv, hFourierDeriv]
    exact (grooveRealKernel (grooveFreq (grooveFreq f))).tendsto_cocompact.mono_left
      atTop_le_cocompact
  obtain ⟨htail, hroot⟩ := groove_kernel_mass f hzero heven
  -- Schwartz decay of the kernel and its first two derivatives
  have hSchwartz (g : 𝓢(ℝ, ℝ)) (k : ℕ) : ∃ C, ∀ y ≥ 0, |g y| ≤ C * (1 / (1 + y) ^ k) := by
    refine ⟨2 ^ k * ((Finset.Iic (k, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) g,
      fun y hy => ?_⟩
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl g y
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy] at h
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨C₀, hC₀⟩ := hSchwartz K 5
  obtain ⟨C₁, hC₁⟩ := hSchwartz (grooveRealKernel (grooveFreq f)) 2
  obtain ⟨C₂, hC₂⟩ := hSchwartz (grooveRealKernel (grooveFreq (grooveFreq f))) 2
  have hbound : ∃ C, ∀ y ≥ 0, |K y| ≤ C * (1 / (1 + y) ^ 5) ∧
      |deriv K y| ≤ C * (1 / (1 + y) ^ 2) ∧ |deriv (deriv K) y| ≤ C * (1 / (1 + y) ^ 2) := by
    refine ⟨max C₀ (max C₁ C₂), fun y hy => ⟨?_, ?_, ?_⟩⟩
    · exact (hC₀ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · change |deriv (grooveRealKernel f) y| ≤ _
      rw [hFourierDeriv]
      exact (hC₁ y hy).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · change |deriv (deriv (grooveRealKernel f)) y| ≤ _
      rw [hFourierDeriv, hFourierDeriv]
      exact (hC₂ y hy).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  have hcls := groove_from_kernel_energy_class (K.smooth 2) K.integrable hmoment hroot htail
    (groove_fourier_ode f hderiv) hdecay hbound hB s
  obtain ⟨hY4, hY1, hY3, hYode⟩ := groove_profile_ode (K.smooth 2) K.integrable hmoment hroot
    htail (groove_fourier_ode f hderiv) hdecay s
  refine ⟨grooveFromKernel K B s, hcls, ⟨grooveProfile K s, hY4, hY1, hY3,
    groove_profile_decay K.integrable hmoment s, hYode, fun t x => rfl⟩, ?_, ?_⟩
  · intro c hc t ht x
    exact groove_from_kernel_self_similar K hB.le s c t x hc ht.le
  · intro g hg t ht x hx
    exact groove_energy_class_unique hB.le hg hcls t ht x hx

/-- Every member of the finite-energy class is self-similar: width and depth scale as t^(1/4). -/
theorem groove_energy_class_self_similar {B s : ℝ} (hB : 0 < B) {g : ℝ → ℝ → ℝ}
    (hg : GrooveEnergyClass B s g) (c t x : ℝ) (hc : 0 < c) (ht : 0 < t) (hx : 0 < x) :
    g (c ^ 4 * t) (c * x) = c * g t x := by
  obtain ⟨h, -, -, hscale, huniq⟩ := groove_self_similar_unique hB s
  rw [huniq g hg _ (by positivity) _ (by positivity), huniq g hg t ht x hx]
  exact hscale c hc t ht x

/-- MK-22.6. For every `B > 0` and every root slope `s` the linearized half-line groove problem
has a solution (`GrooveSolution`). Wrapper of `groove_solution_exists` (`GrooveExistence`,
proof by GPT-6.2 Sol medium), formerly MK-22.1. -/
theorem gsu_groove_solution_exists {B : ℝ} (hB : 0 < B) (s : ℝ) :
    ∃ h : ℝ → ℝ → ℝ, GrooveSolution B s h :=
  groove_solution_exists hB s

end Coelestis.Microstructure
