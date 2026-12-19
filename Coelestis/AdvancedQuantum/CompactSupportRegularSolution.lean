import Mathlib

/-!
# QA-07 · Regular solution and Jost function for a potential continuous on `[0, R]`

**Theory.** For the s-wave radial Schrödinger equation `-φ'' + V φ = k² φ` with a potential
supported in `[0, R]`, the regular solution `φ(k, r)` (`φ(k, 0) = 0`, `φ'(k, 0) = 1`) exists, is
unique, and is an entire function of the momentum `k`. The Jost function
`F(k) = W(φ, e^{ikr})(R)` is the Wronskian of the regular solution with the outgoing exterior wave at
the edge. It is entire, has no zero at real `k > 0` when `V` is real, and its zeros at `k = iκ` are
exactly the edge data matching a decaying exterior `c e^{-κ r}`. This is the analytic part of
Levinson's theorem for a general compactly supported potential.

**Setting and assumptions.**
* `V : ℝ → ℂ` is continuous on `[0, R]` (`ContinuousOn V (Icc 0 R)`) and `0 ≤ R`. Values of `V`
  outside `[0, R]` are not used: the construction works with `clampedPotential R V`, which agrees
  with `V` on `[0, R]` and is extended by constants outside.
* The equation is written as the first-order system `(φ, φ')' = (φ', (V - k²) φ)`
  (`radialSystem` at energy `E = k ^ 2`).
* Where stated, `V` is real on `[0, R]` (`(V r).im = 0`).

**Construction.** Picard–Volterra series `Y = ∑ Zₙ` with `Z₀ = (0, 1)` and
`Zₙ₊₁(E, r) = ∫₀ʳ A(E, s) Zₙ(E, s) ds`. The bound `‖Zₙ(E, r)‖ ≤ ((1 + M + ‖E‖)|r|)ⁿ / n!` gives
locally uniform convergence in `(E, r)`; each term is jointly continuous and holomorphic in `E`
(differentiation under the integral sign), so the sum is holomorphic and jointly continuous.
Uniqueness is Grönwall uniqueness for a Lipschitz linear field (`ODE_solution_unique`).

**Results.**
* `regularSolution_zero`, `regularSolution_ode`, `regularSolution_hasDerivAt`: initial data and
  the differential equation (on `[0, R]` with `V`, on all of `ℝ` with the clamped potential).
* `regularSolution_unique`: any solution on `[0, R]` with the same initial data (one-sided
  derivatives within `[0, R]` suffice) equals the regular solution.
* `regularSolution_differentiable`: `φ(·, r)` and `φ'(·, r)` are entire in `k`.
* `regularSolution_continuous`: both are jointly continuous in `(k, r)`.
* `regularSolution_neg`, `regularSolution_conj`: evenness in `k`, and `φ(k̄) = conj φ(k)` for real `V`.
* `jostFunction_differentiable`: `F` is entire.
* `jostFunction_eq_edge`: `F(k) = e^{ikR} (φ(R) · ik - φ'(R))`, i.e. `e^{ikR}` times the edge
  Jost value `radialEdgeJost` of the unbuilt draft `CompactSupportJostMatching`.
* `jostFunction_ne_zero_of_real`: for real `V` and real `k > 0`, `F(k) ≠ 0`.
* `jostFunction_imaginary_eq_zero_iff(_decaying)`: `F(iκ) = 0` iff `φ'(R) = -κ φ(R)`, iff the
  edge data are those of `c e^{-κ r}`; for `κ > 0` this is a bound state at energy `-κ²`.
* `jostFunction_conj`: `F(-k̄) = conj F(k)` for real `V`.

**Not covered.** The phase shift and its continuity in `k`; finiteness of the zeros of `F` in the
closed upper half-plane; large-`|k|` asymptotics of `F`; the argument
principle / winding-number count that constitutes Levinson's theorem itself; the half-bound state
at `k = 0`; potentials that are not compactly supported; higher partial waves.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- First-order form of `u'' = (W - E) u`: the field `(u, u') ↦ (u', (W s - E) u)`. -/
def radialSystem (W : ℝ → ℂ) (E : ℂ) (s : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2, (W s - E) * z.1)

/-- The `n`-th Picard–Volterra term, starting from the initial data `(0, 1)`. -/
noncomputable def volterraTerm (W : ℝ → ℂ) : ℕ → ℂ → ℝ → ℂ × ℂ
  | 0 => fun _ _ => (0, 1)
  | n + 1 => fun E r => ∫ s in (0 : ℝ)..r, radialSystem W E s (volterraTerm W n E s)

/-- The sum of the Volterra series: the pair `(u, u')` of the regular solution at energy `E`. -/
noncomputable def volterraPair (W : ℝ → ℂ) (E : ℂ) (r : ℝ) : ℂ × ℂ :=
  ∑' n, volterraTerm W n E r

/-! ### Helper lemmas -/

private lemma radialSystem_norm_le {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (s : ℝ)
    (z : ℂ × ℂ) : ‖radialSystem W E s z‖ ≤ (1 + M + ‖E‖) * ‖z‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  rw [radialSystem, norm_prod_le_iff]
  refine ⟨?_, ?_⟩
  · dsimp only
    nlinarith [norm_nonneg E]
  · dsimp only
    rw [norm_mul]
    have hWE : ‖W s - E‖ ≤ M + ‖E‖ := (norm_sub_le _ _).trans (by linarith [hWb s])
    calc ‖W s - E‖ * ‖z.1‖ ≤ (M + ‖E‖) * ‖z‖ :=
          mul_le_mul hWE h1 (norm_nonneg _) (by linarith [norm_nonneg E])
      _ ≤ (1 + M + ‖E‖) * ‖z‖ := by nlinarith

private lemma radialSystem_sub (W : ℝ → ℂ) (E : ℂ) (s : ℝ) (z w : ℂ × ℂ) :
    radialSystem W E s z - radialSystem W E s w = radialSystem W E s (z - w) := by
  ext
  · simp [radialSystem]
  · simp [radialSystem]; ring

private lemma radialSystem_continuous {W : ℝ → ℂ} (hW : Continuous W) {X : Type*} [TopologicalSpace X]
    {e : X → ℂ} {s : X → ℝ} {z : X → ℂ × ℂ} (he : Continuous e) (hs : Continuous s)
    (hz : Continuous z) : Continuous fun x => radialSystem W (e x) (s x) (z x) := by
  unfold radialSystem
  exact hz.snd.prodMk (((hW.comp hs).sub he).mul hz.fst)

private lemma volterraTerm_continuous {W : ℝ → ℂ} (hW : Continuous W) :
    ∀ n, Continuous fun p : ℂ × ℝ => volterraTerm W n p.1 p.2
  | 0 => continuous_const
  | n + 1 => by
    have ih := volterraTerm_continuous hW n
    change Continuous fun p : ℂ × ℝ =>
      ∫ s in (0 : ℝ)..p.2, radialSystem W p.1 s (volterraTerm W n p.1 s)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (s : ℝ) => radialSystem W p.1 s (volterraTerm W n p.1 s))
      ?_ continuous_snd
    exact radialSystem_continuous hW (continuous_fst.comp continuous_fst) continuous_snd
      (ih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

private lemma abs_le_abs_of_mem_uIcc {r t : ℝ} (ht : t ∈ uIcc 0 r) : |t| ≤ |r| := by
  rcases mem_uIcc.mp ht with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

private lemma norm_integral_zero_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (C : ℝ) (n : ℕ) (hgb : ∀ s, ‖g s‖ ≤ C * |s| ^ n) (r : ℝ) :
    ‖∫ s in (0 : ℝ)..r, g s‖ ≤ C * |r| ^ (n + 1) / (n + 1) := by
  rcases le_total 0 r with hr | hr
  · have h := intervalIntegral.norm_integral_le_of_norm_le hr
      (g := fun s => C * s ^ n) (Eventually.of_forall fun t ht => by
        have := hgb t; rwa [abs_of_pos ht.1] at this)
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) _ _)
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonneg hr]
    simp [mul_div_assoc]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le hr
      (g := fun s => C * (-s) ^ n) (Eventually.of_forall fun t ht => by
        have := hgb t; rwa [abs_of_nonpos ht.2] at this)
      ((continuous_const.mul ((continuous_neg).pow n)).intervalIntegrable (μ := volume) _ _)
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun s : ℝ => s ^ n), integral_pow, abs_of_nonpos hr]
    simp [mul_div_assoc]

private lemma volterraTerm_norm_le {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) :
    ∀ n E r, ‖volterraTerm W n E r‖ ≤ ((1 + M + ‖E‖) * |r|) ^ n / n.factorial
  | 0, E, r => by simp [volterraTerm]
  | n + 1, E, r => by
    set B := 1 + M + ‖E‖
    have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
    have hB : 0 ≤ B := by positivity
    change ‖∫ s in (0 : ℝ)..r, radialSystem W E s (volterraTerm W n E s)‖ ≤ _
    have h := norm_integral_zero_le (B ^ (n + 1) / n.factorial) n (fun s => by
      calc ‖radialSystem W E s (volterraTerm W n E s)‖ ≤ B * ‖volterraTerm W n E s‖ :=
            radialSystem_norm_le hWb E s _
        _ ≤ B * ((B * |s|) ^ n / n.factorial) :=
            mul_le_mul_of_nonneg_left (volterraTerm_norm_le hW hWb n E s) hB
        _ = B ^ (n + 1) / n.factorial * |s| ^ n := by rw [mul_pow, pow_succ]; ring) r
    refine h.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, mul_pow, pow_succ]
    push_cast
    field_simp

private lemma volterraTerm_summable {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M)
    (E : ℂ) (r : ℝ) : Summable fun n => volterraTerm W n E r :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
    (fun n => volterraTerm_norm_le hW hWb n E r)

private lemma hasDerivAt_intervalIntegral_of_continuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {G G' : ℂ → ℝ → F}
    (hG : Continuous fun p : ℂ × ℝ => G p.1 p.2) (hG' : Continuous fun p : ℂ × ℝ => G' p.1 p.2)
    (hD : ∀ E s, HasDerivAt (fun E => G E s) (G' E s) E) (a b : ℝ) (E₀ : ℂ) :
    HasDerivAt (fun E => ∫ s in a..b, G E s) (∫ s in a..b, G' E₀ s) E₀ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall E₀ 1 |>.prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn hG'.continuousOn
  have hGs : ∀ E, Continuous (G E) := fun E => hG.comp (continuous_const.prodMk continuous_id)
  have hG's : ∀ E, Continuous (G' E) := fun E => hG'.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F' := G') (Metric.ball_mem_nhds E₀ one_pos)
    (Eventually.of_forall fun E => (hGs E).aestronglyMeasurable)
    ((hGs E₀).intervalIntegrable _ _) (hG's E₀).aestronglyMeasurable
    (Eventually.of_forall fun t ht E hE => hC (E, t)
      ⟨Metric.ball_subset_closedBall hE, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t _ E _ => hD E t)).2

private lemma hasDerivAt_fst' {f : ℂ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℂ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).1) f'.1 x :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_snd' {f : ℂ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℂ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).2) f'.2 x :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

private lemma volterraTerm_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) :
    ∀ n, ∃ D : ℂ → ℝ → ℂ × ℂ, (Continuous fun p : ℂ × ℝ => D p.1 p.2) ∧
      ∀ E r, HasDerivAt (fun E => volterraTerm W n E r) (D E r) E
  | 0 => ⟨fun _ _ => 0, continuous_const, fun _ _ => hasDerivAt_const _ _⟩
  | n + 1 => by
    obtain ⟨D, hDc, hD⟩ := volterraTerm_hasDerivAt hW n
    have hZ := volterraTerm_continuous hW n
    let G' : ℂ → ℝ → ℂ × ℂ := fun E s =>
      ((D E s).2, (W s - E) * (D E s).1 - (volterraTerm W n E s).1)
    have hG'c : Continuous fun p : ℂ × ℝ => G' p.1 p.2 :=
      hDc.snd.prodMk ((((hW.comp continuous_snd).sub continuous_fst).mul hDc.fst).sub hZ.fst)
    have hGc : Continuous fun p : ℂ × ℝ =>
        radialSystem W p.1 p.2 (volterraTerm W n p.1 p.2) :=
      radialSystem_continuous hW continuous_fst continuous_snd hZ
    refine ⟨fun E r => ∫ s in (0 : ℝ)..r, G' E s, ?_, fun E r => ?_⟩
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℂ × ℝ) (s : ℝ) => G' p.1 s)
        (hG'c.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
    · refine hasDerivAt_intervalIntegral_of_continuous hGc hG'c (fun E s => ?_) 0 r E
      have h1 := hasDerivAt_fst' (hD E s)
      have h2 := hasDerivAt_snd' (hD E s)
      have h3 := ((hasDerivAt_id E).const_sub (W s)).mul h1
      refine h2.prodMk (h3.congr_deriv ?_)
      simp
      ring

private lemma volterraTerm_differentiable {W : ℝ → ℂ} (hW : Continuous W) (n : ℕ) (r : ℝ) :
    Differentiable ℂ fun E => volterraTerm W n E r := by
  obtain ⟨D, -, hD⟩ := volterraTerm_hasDerivAt hW n
  exact fun E => (hD E r).differentiableAt

private lemma volterraTerm_norm_le_of_le {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) {K T : ℝ} (n : ℕ) {E : ℂ} {r : ℝ} (hE : ‖E‖ ≤ K) (hr : |r| ≤ T) :
    ‖volterraTerm W n E r‖ ≤ ((1 + M + K) * T) ^ n / n.factorial := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  have hE0 := norm_nonneg E
  refine (volterraTerm_norm_le hW hWb n E r).trans ?_
  have hK : 0 ≤ 1 + M + ‖E‖ := by linarith
  have hK' : 0 ≤ 1 + M + K := by linarith
  gcongr

private lemma volterraPair_differentiable {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (r : ℝ) : Differentiable ℂ fun E => volterraPair W E r := by
  intro E₀
  have hU : DifferentiableOn ℂ (fun E => volterraPair W E r) (Metric.ball 0 (‖E₀‖ + 1)) :=
    differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial _)
      (fun n => (volterraTerm_differentiable hW n r).differentiableOn) Metric.isOpen_ball
      (fun n E hE => volterraTerm_norm_le_of_le hW hWb n
        (by simpa using (mem_ball_zero_iff.mp hE).le) le_rfl)
  exact hU.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

private lemma volterraPair_continuous {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) : Continuous fun p : ℂ × ℝ => volterraPair W p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  have hU : ContinuousOn (fun p : ℂ × ℝ => volterraPair W p.1 p.2)
      (Metric.ball 0 (‖p₀‖ + 1)) := by
    refine continuousOn_tsum (fun n => (volterraTerm_continuous hW n).continuousOn)
      (Real.summable_pow_div_factorial ((1 + M + (‖p₀‖ + 1)) * (‖p₀‖ + 1))) ?_
    intro n p hp
    have hp' : ‖p‖ ≤ ‖p₀‖ + 1 := (mem_ball_zero_iff.mp hp).le
    exact volterraTerm_norm_le_of_le hW hWb n ((norm_fst_le p).trans hp')
      (by simpa [Real.norm_eq_abs] using (norm_snd_le p).trans hp')
  exact hU.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

private lemma volterraPair_integral_eq {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    volterraPair W E r = (0, 1) + ∫ s in (0 : ℝ)..r, radialSystem W E s (volterraPair W E s) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  set B := 1 + M + ‖E‖
  have hB : 0 ≤ B := by positivity
  have hY := volterraPair_continuous hW hWb
  have hYs : Continuous fun s => volterraPair W E s :=
    hY.comp (continuous_const.prodMk continuous_id)
  have hsum : HasSum (fun n => volterraTerm W (n + 1) E r)
      (∫ s in (0 : ℝ)..r, radialSystem W E s (volterraPair W E s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => B * ((B * |r|) ^ n / n.factorial)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · exact (radialSystem_continuous hW continuous_const continuous_id
        ((volterraTerm_continuous hW n).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun t ht => ?_
      calc ‖radialSystem W E t (volterraTerm W n E t)‖ ≤ B * ‖volterraTerm W n E t‖ :=
            radialSystem_norm_le hWb E t _
        _ ≤ B * ((B * |r|) ^ n / n.factorial) := by
            refine mul_le_mul_of_nonneg_left
              (volterraTerm_norm_le_of_le hW hWb n le_rfl
                (abs_le_abs_of_mem_uIcc (uIoc_subset_uIcc ht))) hB
    · exact Eventually.of_forall fun t _ =>
        (Real.summable_pow_div_factorial _).mul_left B
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ => ?_
      have h := (volterraTerm_summable hW hWb E t).hasSum
      have h1 : HasSum (fun n => (volterraTerm W n E t).1) (volterraPair W E t).1 :=
        h.mapL (ContinuousLinearMap.fst ℂ ℂ ℂ)
      have h2 : HasSum (fun n => (volterraTerm W n E t).2) (volterraPair W E t).2 :=
        h.mapL (ContinuousLinearMap.snd ℂ ℂ ℂ)
      exact h2.prodMk (h1.mul_left (W t - E))
  have hall := (hasSum_nat_add_iff (f := fun n => volterraTerm W n E r) 1).mp hsum
  rw [volterraPair, hall.tsum_eq]
  simp [volterraTerm, add_comm]

private lemma volterraPair_hasDerivAt {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (r : ℝ) :
    HasDerivAt (volterraPair W E) (radialSystem W E r (volterraPair W E r)) r := by
  have hYs : Continuous fun s => volterraPair W E s :=
    (volterraPair_continuous hW hWb).comp (continuous_const.prodMk continuous_id)
  have hF : Continuous fun s => radialSystem W E s (volterraPair W E s) :=
    radialSystem_continuous hW continuous_const continuous_id hYs
  have h := ((hF.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add ((0 : ℂ), (1 : ℂ))
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun x => volterraPair_integral_eq hW hWb E x)

private lemma volterraPair_zero (W : ℝ → ℂ) (E : ℂ) : volterraPair W E 0 = (0, 1) := by
  rw [volterraPair, tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [volterraTerm]

private lemma radialSystem_lipschitz {W : ℝ → ℂ} {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (t : ℝ) :
    LipschitzWith (Real.toNNReal (1 + M + ‖E‖)) (radialSystem W E t) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWb 0)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm, radialSystem_sub, Real.coe_toNNReal _ (by positivity)]
  exact radialSystem_norm_le hWb E t _

private lemma volterraPair_unique_univ {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ}
    (hWb : ∀ s, ‖W s‖ ≤ M) (E : ℂ) (g : ℝ → ℂ × ℂ)
    (hg : ∀ t, HasDerivAt g (radialSystem W E t (g t)) t) (t₀ : ℝ)
    (h₀ : g t₀ = volterraPair W E t₀) : g = volterraPair W E :=
  ODE_solution_unique_univ (s := fun _ => univ)
    (fun t => (radialSystem_lipschitz hWb E t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨volterraPair_hasDerivAt hW hWb E t, trivial⟩) h₀


private lemma hasDerivAt_real_fst {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_real_snd {f : ℝ → ℂ × ℂ} {f' : ℂ × ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

private lemma volterraPair_conj {W : ℝ → ℂ} (hW : Continuous W) {M : ℝ} (hWb : ∀ s, ‖W s‖ ≤ M)
    (hReal : ∀ s, conj (W s) = W s) (E : ℂ) (r : ℝ) :
    volterraPair W (conj E) r =
      (conj (volterraPair W E r).1, conj (volterraPair W E r).2) := by
  let g : ℝ → ℂ × ℂ := fun t => (conj (volterraPair W E t).1, conj (volterraPair W E t).2)
  have hg : ∀ t, HasDerivAt g (radialSystem W (conj E) t (g t)) t := by
    intro t
    have h := volterraPair_hasDerivAt hW hWb E t
    have h1 := (hasDerivAt_real_fst h).star
    have h2 := (hasDerivAt_real_snd h).star
    have h3 := h1.prodMk h2
    convert h3 using 1 <;> simp [g, radialSystem, hReal]
  have h0 : g 0 = volterraPair W (conj E) 0 := by
    simp [g, volterraPair_zero]
  have := volterraPair_unique_univ hW hWb (conj E) g hg 0 h0
  rw [← this]

/-! ### The regular solution for a potential continuous on `[0, R]` -/

/-- The potential extended continuously by constants outside `[0, R]`. -/
def clampedPotential (R : ℝ) (V : ℝ → ℂ) (s : ℝ) : ℂ :=
  V (max 0 (min R s))

/-- The regular solution `φ(k, r)`, from the Volterra series at energy `k ^ 2`. -/
noncomputable def regularSolution (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (volterraPair (clampedPotential R V) (k ^ 2) r).1

/-- The radial derivative `∂ᵣ φ(k, r)` of the regular solution. -/
noncomputable def regularSolutionDeriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  (volterraPair (clampedPotential R V) (k ^ 2) r).2

/-- Clamping the argument of a finite-support potential sends it into its defining interval. -/
lemma clampedPotential_arg_mem {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : max 0 (min R s) ∈ Icc 0 R :=
  ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

private lemma clampedPotential_continuous {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Continuous (clampedPotential R V) :=
  hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (clampedPotential_arg_mem hR)

private lemma clampedPotential_bounded {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : ∃ M, ∀ s, ‖clampedPotential R V s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact ⟨M, fun s => hM _ (clampedPotential_arg_mem hR s)⟩

private lemma clampedPotential_eq {R : ℝ} {V : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 R) :
    clampedPotential R V s = V s := by
  rw [clampedPotential, min_eq_right hs.2, max_eq_right hs.1]

private lemma clampedPotential_conj {R : ℝ} {V : ℝ → ℂ} (hR : 0 ≤ R)
    (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (s : ℝ) :
    conj (clampedPotential R V s) = clampedPotential R V s :=
  Complex.conj_eq_iff_im.mpr (hReal _ (clampedPotential_arg_mem hR s))

/-- Initial data of the regular solution: `φ(k, 0) = 0`, `φ'(k, 0) = 1`. -/
theorem regularSolution_zero (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    regularSolution R V k 0 = 0 ∧ regularSolutionDeriv R V k 0 = 1 := by
  simp [regularSolution, regularSolutionDeriv, volterraPair_zero]

/-- On all of `ℝ` the regular solution solves the radial equation with the clamped potential. -/
theorem regularSolution_hasDerivAt (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (r : ℝ) :
    HasDerivAt (regularSolution R V k) (regularSolutionDeriv R V k r) r ∧
      HasDerivAt (regularSolutionDeriv R V k)
        ((clampedPotential R V r - k ^ 2) * regularSolution R V k r) r := by
  obtain ⟨M, hM⟩ := clampedPotential_bounded hR hV
  have h := volterraPair_hasDerivAt (clampedPotential_continuous hR hV) hM (k ^ 2) r
  exact ⟨hasDerivAt_real_fst h, hasDerivAt_real_snd h⟩

/-- On `[0, R]` the regular solution solves `φ'' = (V - k²) φ`, i.e. `-φ'' + V φ = k² φ`. -/
theorem regularSolution_ode (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    HasDerivAt (regularSolution R V k) (regularSolutionDeriv R V k r) r ∧
      HasDerivAt (regularSolutionDeriv R V k) ((V r - k ^ 2) * regularSolution R V k r) r := by
  have h := regularSolution_hasDerivAt R V hR hV k r
  rw [clampedPotential_eq hr] at h
  exact h

/-- Uniqueness on `[0, R]`: any solution with `u(0) = 0`, `u'(0) = 1` is the regular solution. -/
theorem regularSolution_unique (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (u du : ℝ → ℂ) (hu0 : u 0 = 0) (hdu0 : du 0 = 1)
    (hu : ∀ r ∈ Icc 0 R, HasDerivWithinAt u (du r) (Icc 0 R) r)
    (hdu : ∀ r ∈ Icc 0 R, HasDerivWithinAt du ((V r - k ^ 2) * u r) (Icc 0 R) r) :
    ∀ r ∈ Icc 0 R, u r = regularSolution R V k r ∧ du r = regularSolutionDeriv R V k r := by
  obtain ⟨M, hM⟩ := clampedPotential_bounded hR hV
  have hW := clampedPotential_continuous hR hV
  let f : ℝ → ℂ × ℂ := fun t => (u t, du t)
  have hf : ContinuousOn f (Icc 0 R) := fun t ht =>
    (hu t ht).continuousWithinAt.prodMk (hdu t ht).continuousWithinAt
  have hf' : ∀ t ∈ Ico 0 R, HasDerivWithinAt f
      (radialSystem (clampedPotential R V) (k ^ 2) t (f t)) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc 0 R := Ico_subset_Icc_self ht
    have hnhds : Icc 0 R ∈ 𝓝[≥] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
    have h := ((hu t htI).prodMk (hdu t htI)).mono_of_mem_nhdsWithin hnhds
    convert h using 1
    simp [f, radialSystem, clampedPotential_eq htI]
  have hY := fun t => volterraPair_hasDerivAt hW hM (k ^ 2) t
  have hEq := ODE_solution_unique
    (fun t => radialSystem_lipschitz hM (k ^ 2) t) hf hf'
    (fun t _ => (hY t).continuousAt.continuousWithinAt)
    (fun t _ => (hY t).hasDerivWithinAt)
    (by simp [f, hu0, hdu0, volterraPair_zero])
  intro r hr
  have := hEq hr
  simp only [f, Prod.ext_iff] at this
  exact this

/-- For each fixed `r`, `φ(k, r)` and `φ'(k, r)` are entire functions of `k`. -/
theorem regularSolution_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (r : ℝ) :
    Differentiable ℂ (fun k => regularSolution R V k r) ∧
      Differentiable ℂ (fun k => regularSolutionDeriv R V k r) := by
  obtain ⟨M, hM⟩ := clampedPotential_bounded hR hV
  have h := (volterraPair_differentiable (clampedPotential_continuous hR hV) hM r).comp
    (differentiable_id.pow 2)
  exact ⟨h.fst, h.snd⟩

/-- The regular solution and its radial derivative are jointly continuous in `(k, r)`. -/
theorem regularSolution_continuous (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Continuous (fun p : ℂ × ℝ => regularSolution R V p.1 p.2) ∧
      Continuous (fun p : ℂ × ℝ => regularSolutionDeriv R V p.1 p.2) := by
  obtain ⟨M, hM⟩ := clampedPotential_bounded hR hV
  have h := (volterraPair_continuous (clampedPotential_continuous hR hV) hM).comp
    ((continuous_fst.pow 2).prodMk continuous_snd)
  exact ⟨h.fst, h.snd⟩

/-- The regular solution depends on `k` only through `k²`. -/
theorem regularSolution_neg (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) :
    regularSolution R V (-k) r = regularSolution R V k r ∧
      regularSolutionDeriv R V (-k) r = regularSolutionDeriv R V k r := by
  simp [regularSolution, regularSolutionDeriv]

/-- For a real potential, `φ(k̄, r) = conj φ(k, r)`. -/
theorem regularSolution_conj (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) (r : ℝ) :
    regularSolution R V (conj k) r = conj (regularSolution R V k r) ∧
      regularSolutionDeriv R V (conj k) r = conj (regularSolutionDeriv R V k r) := by
  obtain ⟨M, hM⟩ := clampedPotential_bounded hR hV
  have h := volterraPair_conj (clampedPotential_continuous hR hV) hM
    (clampedPotential_conj hR hReal) (k ^ 2) r
  simp only [regularSolution, regularSolutionDeriv, ← map_pow, h, and_self]

/-! ### The Jost function -/

/-- The Jost function `F(k) = W(φ, e^{ikr})(R) = φ(R) (ik e^{ikR}) - φ'(R) e^{ikR}`. -/
noncomputable def jostFunction (R : ℝ) (V : ℝ → ℂ) (k : ℂ) : ℂ :=
  regularSolution R V k R * (I * k * exp (I * k * R)) -
    regularSolutionDeriv R V k R * exp (I * k * R)

/-- The Jost function is `e^{ikR}` times the edge Wronskian `φ(R) · ik - φ'(R)`. -/
theorem jostFunction_eq_edge (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    jostFunction R V k =
      exp (I * k * R) * (regularSolution R V k R * (I * k) - regularSolutionDeriv R V k R) := by
  rw [jostFunction]; ring

/-- The Jost function is entire. -/
theorem jostFunction_differentiable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) : Differentiable ℂ (jostFunction R V) := by
  obtain ⟨h1, h2⟩ := regularSolution_differentiable R V hR hV R
  have he : Differentiable ℂ fun k : ℂ => exp (I * k * R) :=
    ((differentiable_const _).mul differentiable_id |>.mul (differentiable_const _)).cexp
  exact (h1.mul (((differentiable_const _).mul differentiable_id).mul he)).sub (h2.mul he)

/-- For a real potential the Jost function has no zero at real `k > 0`. -/
theorem jostFunction_ne_zero_of_real (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℝ)
    (hk : 0 < k) : jostFunction R V k ≠ 0 := by
  obtain ⟨M, hM⟩ := clampedPotential_bounded hR hV
  have hW := clampedPotential_continuous hR hV
  obtain ⟨hc1, hc2⟩ := regularSolution_conj R V hR hV hReal k R
  rw [Complex.conj_ofReal] at hc1 hc2
  have ha : (regularSolution R V k R).im = 0 := Complex.conj_eq_iff_im.mp hc1.symm
  have hb : (regularSolutionDeriv R V k R).im = 0 := Complex.conj_eq_iff_im.mp hc2.symm
  intro hF
  rw [jostFunction_eq_edge, mul_eq_zero] at hF
  rcases hF with hF | hF
  · exact Complex.exp_ne_zero _ hF
  have him := congrArg Complex.im hF
  have hre := congrArg Complex.re hF
  simp [Complex.mul_re, Complex.mul_im, ha, hb] at him hre
  have ha' : regularSolution R V k R = 0 := Complex.ext (him.resolve_right hk.ne') ha
  have hb' : regularSolutionDeriv R V k R = 0 := Complex.ext (by simpa using hre) hb
  have hzero : (fun _ : ℝ => (0 : ℂ × ℂ)) = volterraPair (clampedPotential R V) ((k : ℂ) ^ 2) :=
    volterraPair_unique_univ hW hM _ _ (fun t => by
      have h0 : radialSystem (clampedPotential R V) ((k : ℂ) ^ 2) t 0 = 0 := by
        ext <;> simp [radialSystem]
      rw [h0]
      exact hasDerivAt_const t (0 : ℂ × ℂ)) R
      (Prod.ext ha'.symm hb'.symm)
  have h0 := congrFun hzero 0
  rw [volterraPair_zero] at h0
  exact zero_ne_one (congrArg Prod.snd h0)

/-- At `k = iκ` the Jost function vanishes iff `φ'(R) = -κ φ(R)`. -/
theorem jostFunction_imaginary_eq_zero_iff (R : ℝ) (V : ℝ → ℂ) (κ : ℝ) :
    jostFunction R V (I * κ) = 0 ↔
      regularSolutionDeriv R V (I * κ) R = -(κ : ℂ) * regularSolution R V (I * κ) R := by
  have h : jostFunction R V (I * κ) = exp (I * (I * κ) * R) *
      (-(κ : ℂ) * regularSolution R V (I * κ) R - regularSolutionDeriv R V (I * κ) R) := by
    rw [jostFunction]
    linear_combination (regularSolution R V (I * κ) R * exp (I * (I * κ) * R) * κ) *
      Complex.I_mul_I
  rw [h, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), sub_eq_zero]
  exact eq_comm

/-- At `k = iκ` the Jost function vanishes iff the regular solution matches, in value and slope
at `R`, an exterior solution `c e^{-κ r}`; for `κ > 0` this is a bound state at energy `-κ²`. -/
theorem jostFunction_imaginary_eq_zero_iff_decaying (R : ℝ) (V : ℝ → ℂ) (κ : ℝ) :
    jostFunction R V (I * κ) = 0 ↔ ∃ c : ℂ,
      regularSolution R V (I * κ) R = c * exp (-(κ : ℂ) * R) ∧
        regularSolutionDeriv R V (I * κ) R = -(κ : ℂ) * (c * exp (-(κ : ℂ) * R)) := by
  rw [jostFunction_imaginary_eq_zero_iff]
  constructor
  · intro h
    refine ⟨regularSolution R V (I * κ) R * exp ((κ : ℂ) * R), ?_, ?_⟩
    · rw [mul_assoc, ← Complex.exp_add]; simp
    · rw [h, mul_assoc, ← Complex.exp_add]; simp
  · rintro ⟨c, h1, h2⟩
    rw [h2, h1]

/-- Reflection symmetry of the Jost function for a real potential: `F(-k̄) = conj F(k)`. -/
theorem jostFunction_conj (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ) :
    jostFunction R V (-conj k) = conj (jostFunction R V k) := by
  obtain ⟨h1, h2⟩ := regularSolution_conj R V hR hV hReal k R
  obtain ⟨n1, n2⟩ := regularSolution_neg R V (conj k) R
  simp only [jostFunction, n1, n2, h1, h2, map_sub, map_mul, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal]
  ring_nf

end Coelestis.AdvancedQuantum
