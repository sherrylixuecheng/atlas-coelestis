import Coelestis.ContinuumMechanics.HelmholtzLagrangianFlux

/-!
# FL-07 · Joint regularity of the Lagrangian flow map

**Theory.** Differentiable dependence of ODE solutions on initial data and parameters, applied to
the Lagrangian flow `∂ₜX = u(t, X)`, `X(0, a) = a`, of a velocity field. The flux, Cauchy and
Reynolds theorems of FL-07 and FL-25 take a jointly C² flow map as a hypothesis. This module
derives it from the velocity.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C¹ (for joint C¹ of `X`) or C²
(for joint C² of `X`), with spatial gradient bounded by a constant `K` (`hK`), so that each
`U(t, ·)` is globally `K`-Lipschitz and the flow exists for all times
(`HelmholtzLagrangianFlow`).

**Derived here.**
* Continuous dependence on a parameter (private `param_continuous`): solutions of
  `y' = f(t, y, p)` with a common initial value, `f` continuous and globally `K`-Lipschitz in
  `y`, are jointly continuous in `(t, p)`. Grönwall's inequality for approximate trajectories,
  uniform continuity of `f` on a compact neighbourhood of the trajectory, and time reflection.
* Differentiable dependence on a parameter (private `param_hasFDerivAt`): if moreover `f` is
  differentiable in `(y, p)` with jointly continuous derivative, the solution is differentiable
  in `p` with derivative the solution of the variational equation.
* `lagrangian_flow_contDiff_one`: for C¹ velocity, `X` is jointly C¹ with `∂ₜX = u(t, X)`,
  `∂ₐX = F`, and `F` is jointly continuous. The continuity of `X` and of the columns of `F`
  (solutions of the Jacobian equation `F' = ∇u(t, X) F`, which is linear and hence globally
  `K`-Lipschitz) comes from the parameter lemma; joint differentiability from continuous partial
  derivatives (Mathlib's `hasStrictFDerivAt_uncurry_coprod`).
* `lagrangian_flow_contDiff_two`: for C² velocity, the columns of `F` are jointly C¹. Their
  `a`-derivative solves the second variational equation, obtained from the parameter lemma
  applied to the Jacobian equation with parameter `a` (coefficient `∇u(t, X(t, a))`, C¹ in
  `(t, a)`). Hence `X` is jointly C².
* `lagrangian_flow_smooth`: the bundle used downstream: `X` jointly C², the flow equation in
  `fderiv` form, injectivity of each `X(t, ·)` (backward uniqueness) and `det ∂ₐX > 0`
  (Liouville, `flow_jacobian_pos`).

**Not covered.** Velocity fields without a global gradient bound (local flows); regularity
beyond C²; existence or regularity of Euler solutions.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Metric Filter Asymptotics
open scoped NNReal Topology

local notation "R3" => (Fin 3 → ℝ)

private lemma gronwall_scale (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

private lemma gronwall_one_nonneg {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gronwallBound 0 K 1 x := by
  have h := gronwallBound_mono (δ := 0) (K := K) (ε := 1) le_rfl zero_le_one hK hx
  rwa [gronwallBound_x0] at h

private lemma reflect_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {s : ℝ} (hf : HasDerivAt f f' (-s)) :
    HasDerivAt (fun r => f (-r)) (-f') s :=
  (hf.scomp s (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ f')

/-- Forward continuous dependence on a parameter, uniformly on a time interval. -/
private lemma param_cont_fwd (f : ℝ → R3 → R3 → R3) (K : ℝ≥0)
    (hfc : Continuous fun q : ℝ × R3 × R3 => f q.1 q.2.1 q.2.2)
    (hLip : ∀ t p, LipschitzWith K (fun y => f t y p))
    (y : R3 → ℝ → R3) (y0 : R3) (hy0 : ∀ p, y p 0 = y0)
    (hy : ∀ p t, HasDerivAt (y p) (f t (y p t) p) t)
    (p : R3) (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q, dist q p < δ → ∀ s ∈ Icc 0 T, dist (y q s) (y p s) ≤ ε := by
  have hyc : Continuous (y p) := continuous_iff_continuousAt.2 fun s => (hy p s).continuousAt
  set P := (fun s => ((s, y p s, p) : ℝ × R3 × R3)) '' Icc 0 T with hP
  have hPc : IsCompact P :=
    isCompact_Icc.image (continuous_id.prodMk (hyc.prodMk continuous_const))
  have hKc : IsCompact (cthickening 1 P) := hPc.cthickening
  have huc := hKc.uniformContinuousOn_of_continuous hfc.continuousOn
  set G := gronwallBound 0 K 1 T with hGdef
  have hG : 0 ≤ G := gronwall_one_nonneg K.2 hT
  set ε' := ε / (G + 1) with hε'def
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
  refine ⟨min η 1, lt_min hη one_pos, fun q hq s hs => ?_⟩
  have hbound : ∀ σ ∈ Icc 0 T, dist (f σ (y p σ) q) (f σ (y p σ) p) < ε' := by
    intro σ hσ
    have hmem : ((σ, y p σ, p) : ℝ × R3 × R3) ∈ P := ⟨σ, hσ, rfl⟩
    have hd : dist ((σ, y p σ, q) : ℝ × R3 × R3) (σ, y p σ, p) = dist q p := by
      simp [Prod.dist_eq]
    have h1 : ((σ, y p σ, q) : ℝ × R3 × R3) ∈ cthickening 1 P :=
      mem_cthickening_of_dist_le _ _ _ _ hmem
        (by rw [hd]; exact (hq.trans_le (min_le_right _ _)).le)
    have h2 : ((σ, y p σ, p) : ℝ × R3 × R3) ∈ cthickening 1 P :=
      mem_cthickening_of_dist_le _ _ _ _ hmem (by rw [dist_self]; norm_num)
    have hlt : dist ((σ, y p σ, q) : ℝ × R3 × R3) (σ, y p σ, p) < η := by
      rw [hd]; exact hq.trans_le (min_le_left _ _)
    have h4 := hη' ((σ, y p σ, q) : ℝ × R3 × R3) h1 ((σ, y p σ, p) : ℝ × R3 × R3) h2 hlt
    exact h4
  have hdist := dist_le_of_approx_trajectories_ODE (v := fun σ w => f σ w q) (K := K)
    (fun σ => hLip σ q)
    (f := y q) (f' := fun σ => f σ (y q σ) q) (εf := 0)
    (g := y p) (g' := fun σ => f σ (y p σ) p) (εg := ε') (δ := 0) (a := 0) (b := T)
    (fun σ _ => (hy q σ).continuousAt.continuousWithinAt)
    (fun σ _ => (hy q σ).hasDerivWithinAt)
    (fun σ _ => by rw [dist_self])
    (fun σ _ => (hy p σ).continuousAt.continuousWithinAt)
    (fun σ _ => (hy p σ).hasDerivWithinAt)
    (fun σ hσ => by rw [dist_comm]; exact (hbound σ (Ico_subset_Icc_self hσ)).le)
    (by rw [hy0, hy0, dist_self]) s hs
  rw [zero_add, sub_zero, gronwall_scale] at hdist
  refine hdist.trans ?_
  have hmono : gronwallBound 0 K 1 s ≤ G :=
    gronwallBound_mono (δ := 0) (K := K) (ε := 1) le_rfl zero_le_one K.2 hs.2
  calc ε' * gronwallBound 0 K 1 s ≤ ε' * G := mul_le_mul_of_nonneg_left hmono hε'.le
    _ ≤ ε := by
      rw [hε'def, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith

/-- **Continuous dependence on a parameter.** Solutions of `y' = f(t, y, p)` with a common
initial value, for a field continuous in `(t, y, p)` and globally `K`-Lipschitz in `y`, depend
jointly continuously on `(t, p)`. -/
private lemma param_continuous (f : ℝ → R3 → R3 → R3) (K : ℝ≥0)
    (hfc : Continuous fun q : ℝ × R3 × R3 => f q.1 q.2.1 q.2.2)
    (hLip : ∀ t p, LipschitzWith K (fun y => f t y p))
    (y : R3 → ℝ → R3) (y0 : R3) (hy0 : ∀ p, y p 0 = y0)
    (hy : ∀ p t, HasDerivAt (y p) (f t (y p t) p) t) :
    Continuous fun q : ℝ × R3 => y q.2 q.1 := by
  have hfc' : Continuous fun q : ℝ × R3 × R3 => -f (-q.1) q.2.1 q.2.2 :=
    (hfc.comp ((continuous_fst.neg).prodMk continuous_snd)).neg
  have hLip' : ∀ t p, LipschitzWith K (fun w => -f (-t) w p) := fun t p =>
    LipschitzWith.of_dist_le_mul fun x z => by
      rw [dist_neg_neg]; exact (hLip (-t) p).dist_le_mul x z
  have hy' : ∀ p t, HasDerivAt (fun s => y p (-s)) (-f (-t) (y p (-t)) p) t :=
    fun p t => reflect_hasDerivAt (hy p (-t))
  rw [continuous_iff_continuousAt]
  rintro ⟨t, p⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set T := |t| + 1 with hTdef
  have hT : 0 ≤ T := by positivity
  obtain ⟨δ1, hδ1, h1⟩ := param_cont_fwd f K hfc hLip y y0 hy0 hy p T hT (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := param_cont_fwd (fun s w p => -f (-s) w p) K hfc' hLip'
    (fun p s => y p (-s)) y0 (fun p => by simp [hy0]) hy' p T hT (ε / 2) (half_pos hε)
  obtain ⟨δ3, hδ3, h3⟩ := Metric.continuousAt_iff.1 (hy p t).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (min δ1 δ2) (min δ3 1), by positivity, ?_⟩
  rintro ⟨s, r⟩ hq
  rw [Prod.dist_eq] at hq
  have hs : dist s t < min δ3 1 := lt_of_le_of_lt (le_max_left _ _) (hq.trans_le (min_le_right _ _))
  have hr : dist r p < min δ1 δ2 :=
    lt_of_le_of_lt (le_max_right _ _) (hq.trans_le (min_le_left _ _))
  have hst : |s - t| < 1 := by
    rw [← Real.dist_eq]; exact hs.trans_le (min_le_right _ _)
  have hsT : |s| ≤ T := by
    have := abs_sub_abs_le_abs_sub s t
    rw [hTdef]; linarith
  have hmain : dist (y r s) (y p s) ≤ ε / 2 := by
    rcases le_total 0 s with hs0 | hs0
    · exact h1 r (hr.trans_le (min_le_left _ _)) s ⟨hs0, (le_abs_self s).trans hsT⟩
    · have h := h2 r (hr.trans_le (min_le_right _ _)) (-s)
        ⟨by linarith, (neg_le_abs s).trans hsT⟩
      simpa only [neg_neg] using h
  have h3' := h3 (hs.trans_le (min_le_left _ _))
  calc dist (y r s) (y p t) ≤ dist (y r s) (y p s) + dist (y p s) (y p t) := dist_triangle _ _ _
    _ < ε := by linarith

/-- Uniform first-order Taylor estimate along a compact piece of a curve in `ℝ³ × ℝ³`. -/
private lemma uniform_taylor2 (g : ℝ → R3 × R3 → R3) (Dg : ℝ → R3 × R3 → (R3 × R3 →L[ℝ] R3))
    (hD : ∀ t x, HasFDerivAt (g t) (Dg t x) x)
    (hDc : Continuous fun q : ℝ × (R3 × R3) => Dg q.1 q.2)
    (γ : ℝ → R3 × R3) (hγ : Continuous γ) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 t, ∀ w : R3 × R3, ‖w‖ ≤ δ →
      ‖g s (γ s + w) - g s (γ s) - Dg s (γ s) w‖ ≤ ε * ‖w‖ := by
  set P := (fun s => (s, γ s)) '' Icc 0 t with hP
  have hPc : IsCompact P := isCompact_Icc.image (continuous_id.prodMk hγ)
  have hKc : IsCompact (cthickening 1 P) := hPc.cthickening
  have huc := hKc.uniformContinuousOn_of_continuous hDc.continuousOn
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hδpos : 0 < min (η / 2) 1 := lt_min (half_pos hη) one_pos
  refine ⟨min (η / 2) 1, hδpos, fun s hs w hw => ?_⟩
  set δ₀ := min (η / 2) 1 with hδ₀
  have hmemP : (s, γ s) ∈ P := ⟨s, hs, rfl⟩
  have hbound : ∀ z ∈ closedBall (γ s) δ₀, ‖Dg s z - Dg s (γ s)‖ ≤ ε := by
    intro z hz
    have hdist : dist (s, z) (s, γ s) = dist z (γ s) := by
      simp [Prod.dist_eq]
    have hz' : dist z (γ s) ≤ δ₀ := hz
    have h1 : (s, z) ∈ cthickening 1 P :=
      mem_cthickening_of_dist_le _ _ _ _ hmemP
        (by rw [hdist]; exact hz'.trans (min_le_right _ _))
    have h2 : (s, γ s) ∈ cthickening 1 P :=
      mem_cthickening_of_dist_le _ _ _ _ hmemP (by rw [dist_self]; norm_num)
    have h3 : dist (s, z) (s, γ s) < η := by
      rw [hdist]; linarith [min_le_left (η / 2) 1]
    have h4 := hη' _ h1 _ h2 h3
    rw [dist_eq_norm] at h4
    exact h4.le
  have hf : ∀ z ∈ closedBall (γ s) δ₀,
      HasFDerivWithinAt (g s) (Dg s z) (closedBall (γ s) δ₀) z :=
    fun z _ => (hD s z).hasFDerivWithinAt
  have hy : γ s + w ∈ closedBall (γ s) δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbound
    (convex_closedBall _ _) (mem_closedBall_self hδpos.le) hy
  rwa [add_sub_cancel_left] at hmv

/-- Forward differentiable dependence on a parameter. -/
private lemma param_deriv_fwd (f : ℝ → R3 → R3 → R3) (K : ℝ≥0)
    (Df : ℝ → R3 × R3 → (R3 × R3 →L[ℝ] R3))
    (hDf : ∀ t v, HasFDerivAt (fun w : R3 × R3 => f t w.1 w.2) (Df t v) v)
    (hDfc : Continuous fun q : ℝ × (R3 × R3) => Df q.1 q.2)
    (hLip : ∀ t p, LipschitzWith K (fun y => f t y p))
    (y : R3 → ℝ → R3) (y0 : R3) (hy0 : ∀ p, y p 0 = y0)
    (hy : ∀ p t, HasDerivAt (y p) (f t (y p t) p) t)
    (p : R3) (z : ℝ → R3 →L[ℝ] R3) (hz0 : z 0 = 0)
    (hz : ∀ k t, HasDerivAt (fun s => z s k) (Df t (y p t, p) (z t k, k)) t)
    (t : ℝ) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, ‖k‖ ≤ δ → ‖y (p + k) t - y p t - z t k‖ ≤ ε * ‖k‖ := by
  have hyc : Continuous (y p) := continuous_iff_continuousAt.2 fun s => (hy p s).continuousAt
  set γ : ℝ → R3 × R3 := fun s => (y p s, p) with hγdef
  have hγ : Continuous γ := hyc.prodMk continuous_const
  have hDγ : Continuous fun s => Df s (γ s) := hDfc.comp (continuous_id.prodMk hγ)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hDγ.continuousOn
  set M := max C 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMb : ∀ s ∈ Icc 0 t, ‖Df s (γ s)‖ ≤ M := fun s hs => (hC s hs).trans (le_max_left _ _)
  set Cz := M * gronwallBound 0 M 1 t with hCzdef
  have hCz : 0 ≤ Cz := mul_nonneg hM0 (gronwall_one_nonneg hM0 ht)
  have hzb : ∀ k, ∀ s ∈ Icc 0 t, ‖z s k‖ ≤ ‖k‖ * Cz := by
    intro k
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => z s k)
      (f' := fun s => Df s (γ s) (z s k, k)) (δ := 0) (K := M) (ε := M * ‖k‖) (a := 0) (b := t)
      (fun s _ => (hz k s).continuousAt.continuousWithinAt)
      (fun s _ => (hz k s).hasDerivWithinAt) (by rw [hz0]; simp)
      (fun s hs => by
        have h1 := (Df s (γ s)).le_opNorm (z s k, k)
        have h2 : ‖((z s k, k) : R3 × R3)‖ ≤ ‖z s k‖ + ‖k‖ := by
          rw [Prod.norm_def]
          exact max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
        have h3 := hMb s (Ico_subset_Icc_self hs)
        calc ‖Df s (γ s) (z s k, k)‖ ≤ ‖Df s (γ s)‖ * ‖((z s k, k) : R3 × R3)‖ := h1
          _ ≤ M * (‖z s k‖ + ‖k‖) :=
            mul_le_mul h3 h2 (norm_nonneg _) hM0
          _ = M * ‖z s k‖ + M * ‖k‖ := by ring)
    intro s hs
    have h := hG s hs
    rw [sub_zero, gronwall_scale] at h
    refine h.trans ?_
    have hmono : gronwallBound 0 M 1 s ≤ gronwallBound 0 M 1 t :=
      gronwallBound_mono (δ := 0) (K := M) (ε := 1) le_rfl zero_le_one hM0 hs.2
    rw [hCzdef]
    calc M * ‖k‖ * gronwallBound 0 M 1 s ≤ M * ‖k‖ * gronwallBound 0 M 1 t :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg hM0 (norm_nonneg _))
      _ = ‖k‖ * (M * gronwallBound 0 M 1 t) := by ring
  have hwb : ∀ k, ∀ s ∈ Icc 0 t, ‖((z s k, k) : R3 × R3)‖ ≤ ‖k‖ * (Cz + 1) := by
    intro k s hs
    rw [Prod.norm_def]
    refine max_le ((hzb k s hs).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    · nlinarith [norm_nonneg k]
  set G1 := gronwallBound 0 K 1 t with hG1def
  have hG1 : 0 ≤ G1 := gronwall_one_nonneg K.2 ht
  have hden : 0 < (Cz + 1) * G1 + 1 := by nlinarith
  set ε' := ε / ((Cz + 1) * G1 + 1) with hε'def
  have hε' : 0 < ε' := div_pos hε hden
  obtain ⟨δ₀, hδ₀, hT⟩ := uniform_taylor2 (fun s w => f s w.1 w.2) Df hDf hDfc γ hγ t ε' hε'
  refine ⟨δ₀ / (Cz + 1), div_pos hδ₀ (by linarith), fun k hk => ?_⟩
  have hwk : ∀ s ∈ Icc 0 t, ‖((z s k, k) : R3 × R3)‖ ≤ δ₀ := by
    intro s hs
    calc ‖((z s k, k) : R3 × R3)‖ ≤ ‖k‖ * (Cz + 1) := hwb k s hs
      _ ≤ δ₀ / (Cz + 1) * (Cz + 1) := mul_le_mul_of_nonneg_right hk (by linarith)
      _ = δ₀ := div_mul_cancel₀ _ (by linarith)
  have hdist := dist_le_of_approx_trajectories_ODE (v := fun σ w => f σ w (p + k)) (K := K)
    (fun σ => hLip σ (p + k))
    (f := y (p + k)) (f' := fun σ => f σ (y (p + k) σ) (p + k)) (εf := 0)
    (g := fun σ => y p σ + z σ k)
    (g' := fun σ => f σ (y p σ) p + Df σ (γ σ) (z σ k, k))
    (εg := ε' * (‖k‖ * (Cz + 1))) (δ := 0) (a := 0) (b := t)
    (fun σ _ => (hy (p + k) σ).continuousAt.continuousWithinAt)
    (fun σ _ => (hy (p + k) σ).hasDerivWithinAt)
    (fun σ _ => by rw [dist_self])
    (fun σ _ => ((hy p σ).add (hz k σ)).continuousAt.continuousWithinAt)
    (fun σ _ => ((hy p σ).add (hz k σ)).hasDerivWithinAt)
    (fun σ hσ => by
      rw [dist_eq_norm]
      have hσ' := Ico_subset_Icc_self hσ
      have h := hT σ hσ' (z σ k, k) (hwk σ hσ')
      have hpt : γ σ + (z σ k, k) = (y p σ + z σ k, p + k) := rfl
      rw [hpt] at h
      calc ‖f σ (y p σ) p + Df σ (γ σ) (z σ k, k) - f σ (y p σ + z σ k) (p + k)‖
          = ‖f σ (y p σ + z σ k) (p + k) - f σ (y p σ) p - Df σ (γ σ) (z σ k, k)‖ := by
            rw [← norm_neg]; congr 1; abel
        _ ≤ ε' * ‖((z σ k, k) : R3 × R3)‖ := h
        _ ≤ ε' * (‖k‖ * (Cz + 1)) := mul_le_mul_of_nonneg_left (hwb k σ hσ') hε'.le)
    (show dist (y (p + k) 0) (y p 0 + z 0 k) ≤ 0 by rw [hy0, hy0, hz0]; simp)
    t ⟨ht, le_rfl⟩
  beta_reduce at hdist
  rw [zero_add, sub_zero, gronwall_scale, dist_eq_norm, ← sub_sub] at hdist
  refine hdist.trans ?_
  have hfrac : ε' * ((Cz + 1) * G1) ≤ ε := by
    rw [hε'def, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Cz + 1) hG1]
  calc ε' * (‖k‖ * (Cz + 1)) * G1 = (ε' * ((Cz + 1) * G1)) * ‖k‖ := by ring
    _ ≤ ε * ‖k‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)

/-- **Differentiable dependence on a parameter.** For `y' = f(t, y, p)` with a common initial
value, `f` differentiable in `(y, p)` with jointly continuous derivative `Df` and globally
`K`-Lipschitz in `y`, the solution is differentiable in `p` at every time; its derivative is
the solution `z` of the variational equation `z' = Df(t, y, p)(z, ·)`, `z(0) = 0`. -/
private lemma param_hasFDerivAt (f : ℝ → R3 → R3 → R3) (K : ℝ≥0)
    (Df : ℝ → R3 × R3 → (R3 × R3 →L[ℝ] R3))
    (hDf : ∀ t v, HasFDerivAt (fun w : R3 × R3 => f t w.1 w.2) (Df t v) v)
    (hDfc : Continuous fun q : ℝ × (R3 × R3) => Df q.1 q.2)
    (hLip : ∀ t p, LipschitzWith K (fun y => f t y p))
    (y : R3 → ℝ → R3) (y0 : R3) (hy0 : ∀ p, y p 0 = y0)
    (hy : ∀ p t, HasDerivAt (y p) (f t (y p t) p) t)
    (p : R3) (z : ℝ → R3 →L[ℝ] R3) (hz0 : z 0 = 0)
    (hz : ∀ k t, HasDerivAt (fun s => z s k) (Df t (y p t, p) (z t k, k)) t) (t : ℝ) :
    HasFDerivAt (fun q => y q t) (z t) p := by
  have hrem : ∀ ε > 0, ∃ δ > 0, ∀ k, ‖k‖ ≤ δ → ‖y (p + k) t - y p t - z t k‖ ≤ ε * ‖k‖ := by
    intro ε hε
    rcases le_total 0 t with ht | ht
    · exact param_deriv_fwd f K Df hDf hDfc hLip y y0 hy0 hy p z hz0 hz t ht ε hε
    · have h := param_deriv_fwd (fun s w q => -f (-s) w q) K (fun s v => -Df (-s) v)
        (fun s v => (hDf (-s) v).neg)
        ((hDfc.comp (continuous_fst.neg.prodMk continuous_snd)).neg)
        (fun s q => LipschitzWith.of_dist_le_mul fun x w => by
          rw [dist_neg_neg]; exact (hLip (-s) q).dist_le_mul x w)
        (fun q s => y q (-s)) y0 (fun q => by simp only [neg_zero]; exact hy0 q)
        (fun q s => reflect_hasDerivAt (hy q (-s)))
        p (fun s => z (-s)) (by simp only [neg_zero]; exact hz0)
        (fun k s => (reflect_hasDerivAt (hz k (-s))).congr_deriv
          (neg_apply _ _).symm)
        (-t) (by linarith) ε hε
      simpa only [neg_neg] using h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ'⟩ := hrem c hc
  filter_upwards [closedBall_mem_nhds (0 : R3) hδ] with k hk
  rw [mem_closedBall, dist_zero_right] at hk
  exact hδ' k hk

/-- A globally bounded spatial gradient makes every time slice globally Lipschitz. -/
private lemma lipschitz_of_grad_bound (U : ℝ × R3 → R3) (hU : Differentiable ℝ U) (K : ℝ≥0)
    (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) (t : ℝ) :
    LipschitzWith K (fun y => U (t, y)) :=
  lipschitzWith_of_nnNorm_fderiv_le
    (fun x => ((hU (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt)
    (fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hK t x)

private lemma fderiv_slice (U : ℝ × R3 → R3) (hU : Differentiable ℝ U) (t : ℝ) (x : R3) :
    fderiv ℝ (fun y => U (t, y)) x = (fderiv ℝ U (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3) :=
  ((hU (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

/-- The flow map is jointly continuous. -/
private lemma flow_continuous (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U) (K : ℝ≥0)
    (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K)
    (X : ℝ × R3 → R3) (hzero : ∀ a, X (0, a) = a)
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) :
    Continuous X := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hLipU := lipschitz_of_grad_bound U hUd K hK
  have hc := param_continuous (fun t w a => U (t, a + w)) K
    (hU.continuous.comp (continuous_fst.prodMk (continuous_snd.snd.add continuous_snd.fst)))
    (fun t a => LipschitzWith.of_dist_le_mul fun x z => by
      have h := (hLipU t).dist_le_mul (a + x) (a + z)
      rwa [dist_add_left] at h)
    (fun a t => X (t, a) - a) 0 (fun a => by simp [hzero])
    (fun a t => ((hpath t a).sub_const a).congr_deriv (by rw [add_sub_cancel]))
  refine (hc.add continuous_snd).congr fun q => ?_
  simp

/-- The spatial derivative of the flow map is jointly continuous. -/
private lemma flow_deriv_apply_continuous (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U) (K : ℝ≥0)
    (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K)
    (X : ℝ × R3 → R3) (hXc : Continuous X) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) (e : R3) :
    Continuous fun q : ℝ × R3 => F q.1 q.2 e := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  let A : ℝ → R3 → (R3 →L[ℝ] R3) := fun t a =>
    (fderiv ℝ U (t, X (t, a))).comp (ContinuousLinearMap.inr ℝ ℝ R3)
  have hA : Continuous fun q : ℝ × R3 => A q.1 q.2 :=
    ((hU.continuous_fderiv (by norm_num)).comp (continuous_fst.prodMk hXc)).clm_comp
      continuous_const
  have hAK : ∀ t a, ‖A t a‖₊ ≤ K := fun t a => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have h := hK t (X (t, a))
    rwa [fderiv_slice U hUd] at h
  exact param_continuous (fun t w a => A t a w) K
    ((hA.comp (continuous_fst.prodMk continuous_snd.snd)).clm_apply continuous_snd.fst)
    (fun t a => (A t a).lipschitzWith.weaken (hAK t a))
    (fun a t => F t a e) e (fun a => by simp [hF0])
    (fun a t => by
      have h := hFode t a e
      rw [fderiv_slice U hUd] at h
      exact h)

private lemma continuous_toSpanSingleton_comp {v : ℝ × R3 → R3} (hv : Continuous v) :
    Continuous fun q => ContinuousLinearMap.toSpanSingleton ℝ (v q) :=
  continuous_clm_apply.2 fun y => by
    have h : Continuous fun q : ℝ × R3 => y • v q :=
      (continuous_const : Continuous fun _ : ℝ × R3 => y).smul hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply] using h

/-- The full derivative of the flow map: `(s, k) ↦ s u(t, X) + F k`. -/
private lemma flow_hasFDerivAt (U : ℝ × R3 → R3) (hUc : Continuous U)
    (X : ℝ × R3 → R3) (hXc : Continuous X) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hFc : Continuous fun q : ℝ × R3 => F q.1 q.2)
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hFX : ∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) (q : ℝ × R3) :
    HasFDerivAt X ((ContinuousLinearMap.toSpanSingleton ℝ (U (q.1, X q))).coprod
      (F q.1 q.2)) q := by
  have hUX : Continuous fun v : ℝ × R3 => U (v.1, X v) := hUc.comp (continuous_fst.prodMk hXc)
  have h := hasStrictFDerivAt_uncurry_coprod (u := q) (f := fun t a => X (t, a))
    (f₁ := fun t a => ContinuousLinearMap.toSpanSingleton ℝ (U (t, X (t, a))))
    (f₂ := F) (Filter.Eventually.of_forall fun v => (hpath v.1 v.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun v => hFX v.1 v.2)
    (continuous_toSpanSingleton_comp hUX).continuousAt hFc.continuousAt
  exact h.hasFDerivAt

private lemma flow_deriv_continuous (U : ℝ × R3 → R3) (hUc : Continuous U)
    (X : ℝ × R3 → R3) (hXc : Continuous X) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hFc : Continuous fun q : ℝ × R3 => F q.1 q.2) :
    Continuous fun q : ℝ × R3 =>
      (ContinuousLinearMap.toSpanSingleton ℝ (U (q.1, X q))).coprod (F q.1 q.2) := by
  have hUX : Continuous fun v : ℝ × R3 => U (v.1, X v) := hUc.comp (continuous_fst.prodMk hXc)
  refine continuous_clm_apply.2 fun y => ?_
  have h := ((continuous_const : Continuous fun _ : ℝ × R3 => y.1).smul hUX).add
    (hFc.clm_apply (continuous_const : Continuous fun _ : ℝ × R3 => y.2))
  refine h.congr fun q => ?_
  simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- **The Lagrangian flow of a C¹ velocity with bounded gradient is jointly C¹.** The derived
flow map is C¹ in `(t, a)`, with `∂ₜX = u(t, X)` and `∂ₐX = F`, and `F` is jointly continuous. -/
theorem lagrangian_flow_contDiff_one (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      ContDiff ℝ 1 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      Continuous (fun q : ℝ × R3 => F q.1 q.2) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) := by
  obtain ⟨X, F, hzero, hpath, hF0, hFX, hFode, -⟩ :=
    lagrangian_flow_of_lipschitz_velocity U hU K hK
  have hXc := flow_continuous U hU K hK X hzero hpath
  have hFc : Continuous fun q : ℝ × R3 => F q.1 q.2 :=
    continuous_clm_apply.2 fun e => flow_deriv_apply_continuous U hU K hK X hXc F hF0 hFode e
  have hD := flow_hasFDerivAt U hU.continuous X hXc F hFc hpath hFX
  refine ⟨X, F, hzero, contDiff_one_iff_hasFDerivAt.2 ⟨_, flow_deriv_continuous U hU.continuous
    X hXc F hFc, hD⟩, fun t a => ?_, hpath, hFX, hFc, hF0, hFode⟩
  rw [(hD (t, a)).fderiv]
  simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- The coefficient `(t, w, a) ↦ ∇u(t, X(t, a)) w` of the Jacobian equation is C¹ when `u` is C²
and `X` is C¹. -/
private lemma jac_coeff_contDiff (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (fun q : ℝ × R3 × R3 => fderiv ℝ U (q.1, X (q.1, q.2.2)) ((0 : ℝ), q.2.1)) :=
  ((hU.fderiv_right (m := 1) (by norm_num)).comp
    (contDiff_fst.prodMk (hX.comp (contDiff_fst.prodMk contDiff_snd.snd)))).clm_apply
    ((contDiff_const : ContDiff ℝ 1 fun _ : ℝ × R3 × R3 => (0 : ℝ)).prodMk contDiff_snd.fst)

/-- For a C² velocity the columns of the spatial derivative `F` of the flow map are jointly C¹:
their `a`-derivative solves the second variational equation (differentiable dependence on a
parameter for the Jacobian equation). -/
private lemma flow_deriv_apply_contDiff (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U) (K : ℝ≥0)
    (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 1 X) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hFc : Continuous fun q : ℝ × R3 => F q.1 q.2)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) (e : R3) :
    ContDiff ℝ 1 (fun q : ℝ × R3 => F q.1 q.2 e) := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  set Φ : ℝ × R3 × R3 → R3 := fun q => fderiv ℝ U (q.1, X (q.1, q.2.2)) ((0 : ℝ), q.2.1)
    with hΦdef
  have hΦ : ContDiff ℝ 1 Φ := jac_coeff_contDiff U hU X hX
  let A : ℝ → R3 → (R3 →L[ℝ] R3) := fun t a =>
    (fderiv ℝ U (t, X (t, a))).comp (ContinuousLinearMap.inr ℝ ℝ R3)
  have hAΦ : ∀ t w a, Φ (t, w, a) = A t a w := fun t w a => rfl
  have hAK : ∀ t a, ‖A t a‖ ≤ K := fun t a => by
    have h := hK t (X (t, a))
    rwa [fderiv_slice U hUd] at h
  have hAK' : ∀ t a, ‖A t a‖₊ ≤ K := fun t a => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hAK t a
  let Df : ℝ → R3 × R3 → (R3 × R3 →L[ℝ] R3) := fun t v =>
    (fderiv ℝ Φ (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ (R3 × R3))
  have hDf : ∀ t v, HasFDerivAt (fun w : R3 × R3 => Φ (t, w.1, w.2)) (Df t v) v := fun t v =>
    ((hΦ.differentiable (by norm_num)) (t, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right t v)
  have hDfc : Continuous fun q : ℝ × (R3 × R3) => Df q.1 q.2 :=
    (hΦ.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hDfw : ∀ t w a u, Df t (w, a) (u, 0) = A t a u := by
    intro t w a u
    have h1 : HasFDerivAt (fun x : R3 => Φ (t, x, a))
        ((Df t (w, a)).comp (ContinuousLinearMap.inl ℝ R3 R3)) w :=
      by have h := (hDf t (w, a)).comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w a)
         exact h
    have h2 : HasFDerivAt (fun x : R3 => Φ (t, x, a)) (A t a) w := (A t a).hasFDerivAt
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : R3 →L[ℝ] R3 => L u) h3
    simpa using h4
  have hLipDf : ∀ t w a (c : R3), LipschitzWith K (fun x => Df t (w, a) (x, c)) :=
    fun t w a c => LipschitzWith.of_dist_le_mul fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Prod.mk_sub_mk, sub_self, hDfw]
      exact ((A t a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAK t a) (norm_nonneg _))
  have hFe : Continuous fun q : ℝ × R3 => F q.1 q.2 e := hFc.clm_apply continuous_const
  have hy : ∀ a t, HasDerivAt (fun s => F s a e) (Φ (t, F t a e, a)) t := by
    intro a t
    have h := hFode t a e
    rw [fderiv_slice U hUd] at h
    exact h
  have hvc : ∀ a (j : Fin 3), Continuous (Function.uncurry fun t x =>
      Df t (F t a e, a) (x, (Pi.single j 1 : R3))) := fun a j =>
    (hDfc.comp (continuous_fst.prodMk
      ((hFe.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_const))).clm_apply
      (continuous_snd.prodMk continuous_const)
  choose r hr0 hr using fun (a : R3) (j : Fin 3) =>
    exists_global_integral_curve (fun t x => Df t (F t a e, a) (x, (Pi.single j 1 : R3))) K
      (hvc a j) (fun t => hLipDf t _ a _) 0
  let Z : R3 → ℝ → (R3 →L[ℝ] R3) := fun a t =>
    ∑ j, (ContinuousLinearMap.proj j : R3 →L[ℝ] ℝ).smulRight (r a j t)
  have hZapp : ∀ a t k, Z a t k = ∑ j, k j • r a j t := by
    intro a t k
    simp [Z]
  have hZ0 : ∀ a, Z a 0 = 0 := by
    intro a
    ext k i
    rw [hZapp]
    simp [hr0]
  have hk : ∀ k : R3, ∑ j, k j • (Pi.single j (1 : ℝ) : R3) = k := by
    intro k
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hZode : ∀ a k t, HasDerivAt (fun s => Z a s k) (Df t (F t a e, a) (Z a t k, k)) t := by
    intro a k t
    have h := HasDerivAt.sum (u := Finset.univ) (fun j _ => (hr a j t).const_smul (k j))
    have hfun : (fun s => Z a s k) = fun s => ∑ j ∈ Finset.univ, k j • r a j s :=
      funext fun s => hZapp a s k
    rw [hfun]
    refine h.congr_deriv ?_
    have hpair : ((Z a t k, k) : R3 × R3) =
        ∑ j, k j • ((r a j t, (Pi.single j 1 : R3)) : R3 × R3) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, hZapp]
        simp only [Prod.smul_fst]
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
        exact (hk k).symm
    rw [hpair, map_sum]
    simp only [map_smul]
  have hderivF : ∀ t a, HasFDerivAt (fun b => F t b e) (Z a t) a := fun t a =>
    param_hasFDerivAt (fun t w a => Φ (t, w, a)) K Df hDf hDfc
      (fun t a => (A t a).lipschitzWith.weaken (hAK' t a))
      (fun a t => F t a e) e (fun a => by simp [hF0]) hy a (Z a) (hZ0 a) (hZode a) t
  have hrc : ∀ j, Continuous fun q : ℝ × R3 => r q.2 j q.1 := fun j =>
    param_continuous (fun t x a => Df t (F t a e, a) (x, (Pi.single j 1 : R3))) K
      ((hDfc.comp (continuous_fst.prodMk ((hFe.comp (continuous_fst.prodMk
        continuous_snd.snd)).prodMk continuous_snd.snd))).clm_apply
        (continuous_snd.fst.prodMk continuous_const))
      (fun t a => hLipDf t _ a _) (fun a t => r a j t) 0 (fun a => hr0 a j)
      (fun a t => hr a j t)
  have hZc : Continuous fun q : ℝ × R3 => Z q.2 q.1 :=
    continuous_clm_apply.2 fun k =>
      (continuous_finsetSum _ fun j _ =>
        (continuous_const : Continuous fun _ : ℝ × R3 => k j).smul (hrc j)).congr
        fun q => (hZapp _ _ _).symm
  have hΦFc : Continuous fun v : ℝ × R3 => Φ (v.1, F v.1 v.2 e, v.2) :=
    hΦ.continuous.comp (continuous_fst.prodMk (hFe.prodMk continuous_snd))
  have hD : ∀ q : ℝ × R3, HasFDerivAt (fun q : ℝ × R3 => F q.1 q.2 e)
      ((ContinuousLinearMap.toSpanSingleton ℝ (Φ (q.1, F q.1 q.2 e, q.2))).coprod
        (Z q.2 q.1)) q := fun q =>
    (hasStrictFDerivAt_uncurry_coprod (u := q) (f := fun t a => F t a e)
      (f₁ := fun t a => ContinuousLinearMap.toSpanSingleton ℝ (Φ (t, F t a e, a)))
      (f₂ := fun t a => Z a t)
      (Filter.Eventually.of_forall fun v => (hy v.2 v.1).hasFDerivAt)
      (Filter.Eventually.of_forall fun v => hderivF v.1 v.2)
      (continuous_toSpanSingleton_comp hΦFc).continuousAt hZc.continuousAt).hasFDerivAt
  refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, hD⟩
  refine continuous_clm_apply.2 fun y => ?_
  have h := ((continuous_const : Continuous fun _ : ℝ × R3 => y.1).smul hΦFc).add
    (hZc.clm_apply (continuous_const : Continuous fun _ : ℝ × R3 => y.2))
  refine h.congr fun q => ?_
  simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- **The Lagrangian flow of a C² velocity with bounded gradient is jointly C².** The derived
flow map is C² in `(t, a)`, with `∂ₜX = u(t, X)` and `∂ₐX = F`, and `F` is jointly C¹. -/
theorem lagrangian_flow_contDiff_two (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      ContDiff ℝ 2 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      ContDiff ℝ 1 (fun q : ℝ × R3 => F q.1 q.2) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  obtain ⟨X, F, hzero, hX1, hflow, hpath, hFX, hFc, hF0, hFode⟩ :=
    lagrangian_flow_contDiff_one U hU1 K hK
  have hF1 : ContDiff ℝ 1 (fun q : ℝ × R3 => F q.1 q.2) :=
    contDiff_clm_apply_iff.2 fun e =>
      flow_deriv_apply_contDiff U hU K hK X hX1 F hFc hF0 hFode e
  have hD := flow_hasFDerivAt U hU.continuous X hX1.continuous F hFc hpath hFX
  have hL : ContDiff ℝ 1 fun q : ℝ × R3 =>
      (ContinuousLinearMap.toSpanSingleton ℝ (U (q.1, X q))).coprod (F q.1 q.2) := by
    refine contDiff_clm_apply_iff.2 fun y => ?_
    have h := ((contDiff_const : ContDiff ℝ 1 fun _ : ℝ × R3 => y.1).smul
      (hU1.comp (contDiff_fst.prodMk hX1))).add (contDiff_clm_apply_iff.1 hF1 y.2)
    have hfun : (fun q : ℝ × R3 =>
        (ContinuousLinearMap.toSpanSingleton ℝ (U (q.1, X q))).coprod (F q.1 q.2) y) =
        fun q => y.1 • U (q.1, X q) + F q.1 q.2 y.2 := by
      funext q
      simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [hfun]
    exact h
  have hX2 : ContDiff ℝ 2 X := contDiff_succ_iff_hasFDerivAt (n := 1).2 ⟨_, hL, hD⟩
  exact ⟨X, F, hzero, hX2, hflow, hpath, hFX, hF1, hF0, hFode⟩

/-- **Smooth Lagrangian flow of a C² velocity with bounded gradient.** The derived flow map is
jointly C², solves `∂ₜX = u(t, X)` with `X(0, a) = a`, each `X(t, ·)` is injective, and its
spatial derivative has positive determinant. These are the flow-map hypotheses of the flux and
Reynolds transport theorems. -/
theorem lagrangian_flow_smooth (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3,
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ContDiff ℝ 2 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t, Function.Injective fun a => X (t, a)) ∧
      (∀ t a, 0 < (materialDeformation X t a).det) := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  obtain ⟨X, F, hzero, hX2, hflow, hpath, hFX, -, hF0, hFode⟩ :=
    lagrangian_flow_contDiff_two U hU K hK
  have hLip := lipschitz_of_grad_bound U (hU1.differentiable (by norm_num)) K hK
  refine ⟨X, hzero, hpath, hX2, hflow, fun t a b hab => ?_, fun t a => ?_⟩
  · have h := ODE_solution_unique_univ (v := fun s x => U (s, x)) (s := fun _ => univ) (K := K)
      (t₀ := t) (fun s => (hLip s).lipschitzOnWith) (fun s => ⟨hpath s a, trivial⟩)
      (fun s => ⟨hpath s b, trivial⟩) hab
    have h0 := congrFun h 0
    simp only [hzero] at h0
    exact h0
  · have h1 : HasFDerivAt (fun b => X (t, b))
        ((fderiv ℝ X (t, a)).comp (ContinuousLinearMap.inr ℝ ℝ R3)) a :=
      ((hX2.differentiable (by norm_num)) (t, a)).hasFDerivAt.comp a
        (hasFDerivAt_prodMk_right t a)
    have hmd : materialDeformation X t a = F t a := h1.unique (hFX t a)
    rw [hmd]
    exact flow_jacobian_pos U hU1 X F hpath hF0 hFode t a

end Coelestis.ContinuumMechanics
