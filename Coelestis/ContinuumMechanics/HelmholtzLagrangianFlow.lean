import Coelestis.ContinuumMechanics.HelmholtzEulerVorticity

/-!
# FL-07 · Lagrangian flow map of a C¹ velocity field and Helmholtz's first theorem

**Theory.** The material statements of Helmholtz's vortex theorems need a Lagrangian flow map
`X(t, a)` with `X(0, a) = a` and `∂ₜX = u(t, X)`, its spatial derivative `F = ∂ₐX` and the
Jacobian (variational) equation `∂ₜF = (∇u)(t, X) F`. This module derives these flow-map facts
from the velocity field instead of assuming them, and feeds them into Cauchy's vorticity
formula and the transport of vortex lines (Helmholtz's first theorem).

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C¹ on all of space-time, with
spatial gradient bounded by a constant `K` (`hK`), so that each `U(t, ·)` is globally
`K`-Lipschitz and particle paths exist for all times. For the vorticity statements `U` is C²
and satisfies the Euler equations with a gradient acceleration `uₜ + (u·∇)u = −∇Q`, `Q` of class
C² (`hEuler`, as in `HelmholtzEulerVorticity`). Existence or regularity of Euler solutions is not
derived: the Euler solution `U` is the given input.

**Derived here.**
* `exists_global_integral_curve`: global Picard–Lindelöf for a jointly continuous field that is
  globally `K`-Lipschitz in space (Mathlib's local theorem applied to a clipped field, with a
  Grönwall a-priori bound in both time directions, and gluing by uniqueness).
* `lagrangian_flow_of_lipschitz_velocity`: existence and uniqueness of the flow map; for every
  `t`, differentiability of `X(t, ·)` with derivative `F t a`; the Jacobian equation with
  `F 0 a = id`. The derivative is the solution of the variational equation and the first-order
  remainder is controlled by Grönwall's inequality for approximate trajectories, using uniform
  continuity of `∇u` on a compact neighbourhood of the trajectory.
* `helmholtz_cauchy_vorticity_of_C1_flow`: for any flow map with these properties (joint C² of
  `X` is not needed), `det F · ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial
  vorticity are carried to curves tangent to the current vorticity.
* `helmholtz_vortex_lines_of_lipschitz_velocity`: the same conclusion with the flow map derived,
  so no flow-map hypothesis remains.

**Proof sketch.** Clip the field to a large cube so that Mathlib's `IsPicardLindelof` applies on
`[-T, T]`; a Grönwall bound shows the solution never reaches the clipping. The variational
solutions for the basis vectors assemble `F`. For `t ≥ 0`, `X(t, a + k)` and `X(t, a) + F t a k`
are an exact and an approximate trajectory with defect `o(‖k‖)`; negative times follow by time
reflection. Cauchy's formula then follows as in `HelmholtzEulerVorticity`, from Jacobi's formula,
the derived stretching law along particle paths and linear-ODE uniqueness.

**Not covered.** Existence or regularity of Euler solutions; velocity fields without a global
gradient bound (finite-time escape of particle paths); joint C² regularity of the derived flow
map, which the flux and Reynolds theorems in `HelmholtzEulerVorticity` and FL-25 still take as a
hypothesis; viscous or baroclinic flow.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Metric Filter Asymptotics Coelestis.Plasma
open scoped NNReal Topology Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- Coordinatewise clipping to the cube `[-R, R]³`. -/
private noncomputable def clipCube (R : ℝ) (x : R3) : R3 := fun i => max (-R) (min R (x i))

private lemma clipCube_lipschitz (R : ℝ) : LipschitzWith 1 (clipCube R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  have h1 : |max (min R (x i)) (-R) - max (min R (y i)) (-R)| ≤ |min R (x i) - min R (y i)| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |min R (x i) - min R (y i)| ≤ max |R - R| |x i - y i| :=
    abs_min_sub_min_le_max _ _ _ _
  simp only [sub_self, abs_zero] at h2
  have h3 : max 0 |x i - y i| = |x i - y i| := max_eq_right (abs_nonneg _)
  rw [h3] at h2
  simp only [clipCube, Real.dist_eq, max_comm (-R)]
  exact h1.trans (h2.trans ((Real.dist_eq _ _).symm ▸ dist_le_pi_dist x y i))

private lemma clipCube_zero {R : ℝ} (hR : 0 ≤ R) : clipCube R 0 = 0 := by
  funext i
  simp [clipCube, hR]

private lemma norm_clipCube_le {R : ℝ} (hR : 0 ≤ R) (x : R3) : ‖clipCube R x‖ ≤ ‖x‖ := by
  have h := (clipCube_lipschitz R).dist_le_mul x 0
  rw [clipCube_zero hR, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at h
  exact h

private lemma clipCube_le {R : ℝ} (hR : 0 ≤ R) (x : R3) : ‖clipCube R x‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clipCube_eq {R : ℝ} (x : R3) (hx : ‖x‖ ≤ R) : clipCube R x = x := by
  funext i
  have hi : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
  rw [abs_le] at hi
  simp only [clipCube, min_eq_right hi.2, max_eq_right hi.1]

/-- Local-in-time solution on `(-T, T)` of a globally Lipschitz continuous field, obtained by
Picard–Lindelöf for the clipped field and a Grönwall a-priori bound in both time directions. -/
private lemma exists_solution_Ioo (v : ℝ → R3 → R3) (K : ℝ≥0)
    (hvc : Continuous (Function.uncurry v)) (hLip : ∀ t, LipschitzWith K (v t))
    (x₀ : R3) (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → R3, y 0 = x₀ ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt y (v t (y t)) t := by
  have hv0 : Continuous fun t => v t 0 := hvc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hv0.continuousOn
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hvM : ∀ t ∈ Icc (-T) T, ‖v t 0‖ ≤ M' := fun t ht => (hM t ht).trans (le_max_left _ _)
  have hgrowth : ∀ t x, ‖v t x‖ ≤ ‖v t 0‖ + K * ‖x‖ := by
    intro t x
    have h := (hLip t).dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at h
    calc ‖v t x‖ = ‖v t 0 + (v t x - v t 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v t 0‖ + ‖v t x - v t 0‖ := norm_add_le _ _
      _ ≤ ‖v t 0‖ + K * ‖x‖ := by linarith
  set B := gronwallBound ‖x₀‖ K M' T with hB
  set R := max B 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  let w : ℝ → R3 → R3 := fun t x => v t (clipCube R x)
  set Lr : ℝ := M' + K * R with hLr
  have hLr0 : 0 ≤ Lr := by positivity
  let L : ℝ≥0 := ⟨Lr, hLr0⟩
  let a : ℝ≥0 := ⟨Lr * T, by positivity⟩
  have hwL : ∀ t ∈ Icc (-T) T, ∀ x, ‖w t x‖ ≤ Lr := by
    intro t ht x
    calc ‖w t x‖ ≤ ‖v t 0‖ + K * ‖clipCube R x‖ := hgrowth t _
      _ ≤ M' + K * R := by
        gcongr
        · exact hvM t ht
        · exact clipCube_le hR0 x
  have hwLip : ∀ t, LipschitzWith K (w t) := by
    intro t
    have h := (hLip t).comp (clipCube_lipschitz R)
    rw [mul_one] at h
    exact h
  have hwc : ∀ x, Continuous fun t => w t x := fun x =>
    hvc.comp (continuous_id.prodMk continuous_const)
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have hPL : IsPicardLindelof w t₀ x₀ a 0 L K :=
    { lipschitzOnWith := fun t _ => (hwLip t).lipschitzOnWith
      continuousOn := fun x _ => (hwc x).continuousOn
      norm_le := fun t ht x _ => hwL t ht x
      mul_max_le := by
        show Lr * max (T - 0) (0 - -T) ≤ Lr * T - 0
        rw [sub_zero, zero_sub, neg_neg, max_self, sub_zero] }
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy0' : y 0 = x₀ := hy0
  have hwbound : ∀ t ∈ Icc (-T) T, ‖w t (y t)‖ ≤ K * ‖y t‖ + M' := by
    intro t ht
    calc ‖w t (y t)‖ ≤ ‖v t 0‖ + K * ‖clipCube R (y t)‖ := hgrowth t _
      _ ≤ M' + K * ‖y t‖ := by
        gcongr
        · exact hvM t ht
        · exact norm_clipCube_le hR0 _
      _ = K * ‖y t‖ + M' := by ring
  have hmono := gronwallBound_mono (δ := ‖x₀‖) (K := K) (ε := M') (norm_nonneg _) hM'0 K.2
  -- forward bound
  have hfwd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ B := by
    have hsub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) le_rfl
    have hcont : ContinuousOn y (Icc 0 T) := fun t ht =>
      ((hy t (hsub ht)).continuousWithinAt).mono hsub
    have hder : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (w t (y t)) (Ici t) t := by
      intro t ht
      exact (hy t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder
      (by rw [hy0']) (fun t ht => hwbound t (hsub (Ico_subset_Icc_self ht)))
    intro t ht
    calc ‖y t‖ ≤ gronwallBound ‖x₀‖ K M' (t - 0) := hG t ht
      _ ≤ B := hmono (by linarith [ht.2])
  -- backward bound, through the reflected curve `s ↦ y (-s)`
  have hbwd : ∀ t ∈ Icc (-T) 0, ‖y t‖ ≤ B := by
    have hsub : MapsTo (fun s : ℝ => -s) (Icc 0 T) (Icc (-T) T) := by
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hz : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => y (-s))
        ((-1 : ℝ) • w (-s) (y (-s))) (Icc 0 T) s := by
      intro s hs
      have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Icc 0 T) s :=
        (hasDerivAt_neg s).hasDerivWithinAt
      exact (hy (-s) (hsub hs)).scomp s hneg hsub
    have hcont : ContinuousOn (fun s => y (-s)) (Icc 0 T) := fun s hs =>
      (hz s hs).continuousWithinAt
    have hder : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => y (-s))
        ((-1 : ℝ) • w (-s) (y (-s))) (Ici s) s := by
      intro s hs
      exact (hz s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder
      (show ‖y (-0)‖ ≤ ‖x₀‖ by rw [neg_zero, hy0'])
      (fun s hs => by
        rw [norm_smul, norm_neg, norm_one, one_mul]
        exact hwbound (-s) (hsub (Ico_subset_Icc_self hs)))
    intro t ht
    have h := hG (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [neg_neg] at h
    exact h.trans (hmono (by linarith [ht.1]))
  have hall : ∀ t ∈ Icc (-T) T, clipCube R (y t) = y t := by
    intro t ht
    apply clipCube_eq
    have hB' : ‖y t‖ ≤ B := by
      rcases le_total t 0 with h | h
      · exact hbwd t ⟨ht.1, h⟩
      · exact hfwd t ⟨h, ht.2⟩
    exact hB'.trans (le_max_left _ _)
  refine ⟨y, hy0', fun t ht => ?_⟩
  have h := (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hw : w t (y t) = v t (y t) := by
    show v t (clipCube R (y t)) = v t (y t)
    rw [hall t (Ioo_subset_Icc_self ht)]
  rwa [hw] at h

/-- **Global Picard–Lindelöf** for a time-dependent field on ℝ³ that is jointly continuous and
globally `K`-Lipschitz in space: there is an integral curve through `x₀` at time `0`, defined
for all times. -/
theorem exists_global_integral_curve (v : ℝ → R3 → R3) (K : ℝ≥0)
    (hvc : Continuous (Function.uncurry v)) (hLip : ∀ t, LipschitzWith K (v t)) (x₀ : R3) :
    ∃ α : ℝ → R3, α 0 = x₀ ∧ ∀ t, HasDerivAt α (v t (α t)) t := by
  choose y hy0 hy using fun T : {T : ℝ // 0 < T} => exists_solution_Ioo v K hvc hLip x₀ T T.2
  have hagree : ∀ (S T : {T : ℝ // 0 < T}) t, t ∈ Ioo (-(min S.1 T.1)) (min S.1 T.1) →
      y S t = y T t := by
    intro S T t ht
    have hm : 0 < min S.1 T.1 := lt_min S.2 T.2
    have hS : Ioo (-(min S.1 T.1)) (min S.1 T.1) ⊆ Ioo (-S.1) S.1 :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hT : Ioo (-(min S.1 T.1)) (min S.1 T.1) ⊆ Ioo (-T.1) T.1 :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => univ) (K := K)
      (fun t _ => (hLip t).lipschitzOnWith) (t₀ := 0) ⟨by linarith, hm⟩
      (fun t ht' => ⟨hy S t (hS ht'), trivial⟩) (fun t ht' => ⟨hy T t (hT ht'), trivial⟩)
      ((hy0 S).trans (hy0 T).symm) ht
  let T' : ℝ → {T : ℝ // 0 < T} := fun t => ⟨|t| + 1, by positivity⟩
  refine ⟨fun t => y (T' t) t, hy0 _, fun t => ?_⟩
  have hloc : (fun s => y (T' s) s) =ᶠ[𝓝 t] y (T' t) := by
    filter_upwards [Ioo_mem_nhds (show t - 1 / 2 < t by linarith)
      (show t < t + 1 / 2 by linarith)] with s hs
    apply hagree
    have h1 : |s| - |t| ≤ |s - t| := abs_sub_abs_le_abs_sub s t
    have h2 : |s - t| < 1 / 2 := by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have h3 : |s| < min (|s| + 1) (|t| + 1) := lt_min (by linarith) (by linarith)
    rw [abs_lt] at h3
    exact h3
  have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := by
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact (hy (T' t) t ht).congr_of_eventuallyEq hloc

private lemma gronwallBound_zero_left (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- Uniform first-order Taylor estimate of the field along a compact piece of trajectory. -/
private lemma uniform_taylor (v : ℝ → R3 → R3) (D : ℝ → R3 → R3 →L[ℝ] R3)
    (hD : ∀ t x, HasFDerivAt (v t) (D t x) x) (hDc : Continuous fun q : ℝ × R3 => D q.1 q.2)
    (α : ℝ → R3) (hα : Continuous α) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 t, ∀ w : R3, ‖w‖ ≤ δ →
      ‖v s (α s + w) - v s (α s) - D s (α s) w‖ ≤ ε * ‖w‖ := by
  set P := (fun s => (s, α s)) '' Icc 0 t with hP
  have hPc : IsCompact P := isCompact_Icc.image (continuous_id.prodMk hα)
  have hKc : IsCompact (cthickening 1 P) := hPc.cthickening
  have huc := hKc.uniformContinuousOn_of_continuous hDc.continuousOn
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hδpos : 0 < min (η / 2) 1 := lt_min (half_pos hη) one_pos
  refine ⟨min (η / 2) 1, hδpos, fun s hs w hw => ?_⟩
  set δ₀ := min (η / 2) 1 with hδ₀
  have hmemP : (s, α s) ∈ P := ⟨s, hs, rfl⟩
  have hbound : ∀ z ∈ closedBall (α s) δ₀, ‖D s z - D s (α s)‖ ≤ ε := by
    intro z hz
    have hdist : dist (s, z) (s, α s) = dist z (α s) := by
      simp [Prod.dist_eq]
    have hz' : dist z (α s) ≤ δ₀ := hz
    have h1 : (s, z) ∈ cthickening 1 P :=
      mem_cthickening_of_dist_le _ _ _ _ hmemP
        (by rw [hdist]; exact hz'.trans (min_le_right _ _))
    have h2 : (s, α s) ∈ cthickening 1 P :=
      mem_cthickening_of_dist_le _ _ _ _ hmemP (by rw [dist_self]; norm_num)
    have h3 : dist (s, z) (s, α s) < η := by
      rw [hdist]; linarith [min_le_left (η / 2) 1]
    have h4 := hη' _ h1 _ h2 h3
    rw [dist_eq_norm] at h4
    exact h4.le
  have hf : ∀ z ∈ closedBall (α s) δ₀,
      HasFDerivWithinAt (v s) (D s z) (closedBall (α s) δ₀) z :=
    fun z _ => (hD s z).hasFDerivWithinAt
  have hy : α s + w ∈ closedBall (α s) δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbound
    (convex_closedBall _ _) (mem_closedBall_self hδpos.le) hy
  rwa [add_sub_cancel_left] at hmv

/-- Forward-in-time first-order estimate: the flow of `v` started at `α 0 + k` stays within
`o(‖k‖)` of `α + y k`, where `y k` solves the variational equation with `y k 0 = k`. -/
private lemma flow_remainder_fwd (v : ℝ → R3 → R3) (D : ℝ → R3 → R3 →L[ℝ] R3) (K : ℝ≥0)
    (hD : ∀ t x, HasFDerivAt (v t) (D t x) x) (hDc : Continuous fun q : ℝ × R3 => D q.1 q.2)
    (hLip : ∀ t, LipschitzWith K (v t)) (hDK : ∀ t x, ‖D t x‖ ≤ K)
    (α : ℝ → R3) (hα : ∀ t, HasDerivAt α (v t (α t)) t)
    (β : R3 → ℝ → R3) (hβ0 : ∀ k, β k 0 = α 0 + k)
    (hβ : ∀ k t, HasDerivAt (β k) (v t (β k t)) t)
    (y : R3 → ℝ → R3) (hy0 : ∀ k, y k 0 = k)
    (hy : ∀ k t, HasDerivAt (y k) (D t (α t) (y k t)) t)
    (t : ℝ) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, ‖k‖ ≤ δ → ‖β k t - α t - y k t‖ ≤ ε * ‖k‖ := by
  set C := Real.exp (K * t) with hC
  have hC0 : 0 < C := Real.exp_pos _
  have hyb : ∀ k, ∀ s ∈ Icc 0 t, ‖y k s‖ ≤ ‖k‖ * C := by
    intro k
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := y k)
      (f' := fun s => D s (α s) (y k s)) (δ := ‖k‖) (K := K) (ε := 0) (a := 0) (b := t)
      (fun s _ => (hy k s).continuousAt.continuousWithinAt)
      (fun s _ => (hy k s).hasDerivWithinAt) (by rw [hy0])
      (fun s _ => by
        rw [add_zero]
        exact ((D s (α s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hDK s (α s)) (norm_nonneg _)))
    intro s hs
    have h := hG s hs
    rw [gronwallBound_ε0, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 K.2)
  set G1 := gronwallBound 0 K 1 t with hG1
  have hG10 : 0 ≤ G1 := by
    have h := gronwallBound_mono (δ := 0) (K := K) (ε := 1) le_rfl zero_le_one K.2 ht
    rwa [gronwallBound_x0] at h
  have hden : 0 < C * G1 + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hC0.le hG10) one_pos
  set ε' := ε / (C * G1 + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε hden
  obtain ⟨δ₀, hδ₀, hT⟩ := uniform_taylor v D hD hDc α
    (continuous_iff_continuousAt.2 fun s => (hα s).continuousAt) t ε' hε'0
  refine ⟨δ₀ / C, div_pos hδ₀ hC0, fun k hk => ?_⟩
  have hyk : ∀ s ∈ Icc 0 t, ‖y k s‖ ≤ δ₀ := by
    intro s hs
    calc ‖y k s‖ ≤ ‖k‖ * C := hyb k s hs
      _ ≤ δ₀ / C * C := mul_le_mul_of_nonneg_right hk hC0.le
      _ = δ₀ := div_mul_cancel₀ _ hC0.ne'
  have hdist := dist_le_of_approx_trajectories_ODE (v := v) (K := K) hLip
    (f := β k) (f' := fun s => v s (β k s)) (εf := 0)
    (g := fun s => α s + y k s) (g' := fun s => v s (α s) + D s (α s) (y k s))
    (εg := ε' * (‖k‖ * C)) (δ := 0) (a := 0) (b := t)
    (fun s _ => (hβ k s).continuousAt.continuousWithinAt)
    (fun s _ => (hβ k s).hasDerivWithinAt)
    (fun s _ => by rw [dist_self])
    (fun s _ => ((hα s).add (hy k s)).continuousAt.continuousWithinAt)
    (fun s _ => ((hα s).add (hy k s)).hasDerivWithinAt)
    (fun s hs => by
      rw [dist_eq_norm]
      have h := hT s (Ico_subset_Icc_self hs) (y k s) (hyk s (Ico_subset_Icc_self hs))
      calc ‖v s (α s) + D s (α s) (y k s) - v s (α s + y k s)‖
          = ‖v s (α s + y k s) - v s (α s) - D s (α s) (y k s)‖ := by
            rw [← norm_neg]; congr 1; abel
        _ ≤ ε' * ‖y k s‖ := h
        _ ≤ ε' * (‖k‖ * C) :=
            mul_le_mul_of_nonneg_left (hyb k s (Ico_subset_Icc_self hs)) hε'0.le)
    (show dist (β k 0) (α 0 + y k 0) ≤ 0 by rw [hβ0, hy0, dist_self])
    t ⟨ht, le_rfl⟩
  beta_reduce at hdist
  rw [zero_add, sub_zero, gronwallBound_zero_left, dist_eq_norm, ← sub_sub] at hdist
  refine hdist.trans ?_
  have hfrac : ε' * (C * G1) ≤ ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [mul_nonneg hC0.le hG10]
  calc ε' * (‖k‖ * C) * G1 = (ε' * (C * G1)) * ‖k‖ := by ring
    _ ≤ ε * ‖k‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)

private lemma hasDerivAt_reflect {f : ℝ → R3} {f' : R3} {s : ℝ} (hf : HasDerivAt f f' (-s)) :
    HasDerivAt (fun r => f (-r)) (-f') s :=
  (hf.scomp s (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ f')

/-- The first-order estimate at every time, the backward case by time reflection. -/
private lemma flow_remainder (v : ℝ → R3 → R3) (D : ℝ → R3 → R3 →L[ℝ] R3) (K : ℝ≥0)
    (hD : ∀ t x, HasFDerivAt (v t) (D t x) x) (hDc : Continuous fun q : ℝ × R3 => D q.1 q.2)
    (hLip : ∀ t, LipschitzWith K (v t)) (hDK : ∀ t x, ‖D t x‖ ≤ K)
    (α : ℝ → R3) (hα : ∀ t, HasDerivAt α (v t (α t)) t)
    (β : R3 → ℝ → R3) (hβ0 : ∀ k, β k 0 = α 0 + k)
    (hβ : ∀ k t, HasDerivAt (β k) (v t (β k t)) t)
    (y : R3 → ℝ → R3) (hy0 : ∀ k, y k 0 = k)
    (hy : ∀ k t, HasDerivAt (y k) (D t (α t) (y k t)) t)
    (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, ‖k‖ ≤ δ → ‖β k t - α t - y k t‖ ≤ ε * ‖k‖ := by
  rcases le_total 0 t with ht | ht
  · exact flow_remainder_fwd v D K hD hDc hLip hDK α hα β hβ0 hβ y hy0 hy t ht ε hε
  · have h := flow_remainder_fwd (fun s x => -v (-s) x) (fun s x => -D (-s) x) K
      (fun s x => (hD (-s) x).neg)
      ((hDc.comp (continuous_fst.neg.prodMk continuous_snd)).neg)
      (fun s => LipschitzWith.of_dist_le_mul fun x z => by
        rw [dist_neg_neg]; exact (hLip (-s)).dist_le_mul x z)
      (fun s x => by rw [norm_neg]; exact hDK _ _)
      (fun s => α (-s)) (fun s => hasDerivAt_reflect (hα (-s)))
      (fun k s => β k (-s)) (fun k => by simp only [neg_zero]; exact hβ0 k)
      (fun k s => hasDerivAt_reflect (hβ k (-s)))
      (fun k s => y k (-s)) (fun k => by simp only [neg_zero]; exact hy0 k)
      (fun k s => (hasDerivAt_reflect (hy k (-s))).congr_deriv
        (neg_apply _ _).symm)
      (-t) (by linarith) ε hε
    simpa only [neg_neg] using h

/-- **Lagrangian flow map of a C¹ velocity field with bounded spatial gradient** (derived from
Picard–Lindelöf and Grönwall). There is a flow map `X` with `X(0, a) = a` and `∂ₜX = u(t, X)`
for all times; it is unique; each `X(t, ·)` is differentiable with derivative `F t a`; and `F`
solves the Jacobian (variational) equation `∂ₜF = (∇u)(t, X) F` with `F 0 a = id`. -/
theorem lagrangian_flow_of_lipschitz_velocity (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) ∧
      (∀ Y : ℝ × R3 → R3, (∀ a, Y (0, a) = a) →
        (∀ t a, HasDerivAt (fun s => Y (s, a)) (U (t, Y (t, a))) t) → Y = X) := by
  let v : ℝ → R3 → R3 := fun t x => U (t, x)
  let D : ℝ → R3 → R3 →L[ℝ] R3 := fun t x =>
    (fderiv ℝ U (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R3)
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hD : ∀ t x, HasFDerivAt (v t) (D t x) x := fun t x =>
    (hUd (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hDeq : ∀ t x, fderiv ℝ (fun y => U (t, y)) x = D t x := fun t x => (hD t x).fderiv
  have hDc : Continuous fun q : ℝ × R3 => D q.1 q.2 :=
    (hU.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hDK : ∀ t x, ‖D t x‖ ≤ K := fun t x => hDeq t x ▸ hK t x
  have hDK' : ∀ t x, ‖D t x‖₊ ≤ K := fun t x => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hDK t x
  have hLip : ∀ t, LipschitzWith K (v t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le (fun x => (hD t x).differentiableAt)
      (fun x => by rw [(hD t x).fderiv]; exact hDK' t x)
  have hvc : Continuous (Function.uncurry v) := hU.continuous
  choose α hα0 hα using fun a : R3 => exists_global_integral_curve v K hvc hLip a
  have hαc : ∀ a, Continuous (α a) := fun a =>
    continuous_iff_continuousAt.2 fun s => (hα a s).continuousAt
  have hlin : ∀ a, Continuous (Function.uncurry fun t (w : R3) => D t (α a t) w) := by
    intro a
    exact ((hDc.comp (continuous_id.prodMk (hαc a))).comp continuous_fst).clm_apply
      continuous_snd
  have hlinLip : ∀ a t, LipschitzWith K (fun w : R3 => D t (α a t) w) := fun a t =>
    (D t (α a t)).lipschitzWith.weaken (hDK' t (α a t))
  choose β hβ0 hβ using fun (a : R3) (j : Fin 3) =>
    exists_global_integral_curve _ K (hlin a) (hlinLip a) (Pi.single j 1)
  let F : ℝ → R3 → (R3 →L[ℝ] R3) := fun t a =>
    ∑ j, (ContinuousLinearMap.proj j : R3 →L[ℝ] ℝ).smulRight (β a j t)
  have hFapp : ∀ t a e, F t a e = ∑ j, e j • β a j t := by
    intro t a e
    simp [F]
  have hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3 := by
    intro a
    ext e i
    rw [hFapp]
    simp [hβ0, Finset.sum_apply, Pi.single_apply]
  have hFode : ∀ a e t, HasDerivAt (fun s => F s a e) (D t (α a t) (F t a e)) t := by
    intro a e t
    have h := HasDerivAt.sum (u := Finset.univ) (fun j _ => (hβ a j t).const_smul (e j))
    have hfun : (fun s => F s a e) = fun s => ∑ j ∈ Finset.univ, e j • β a j s :=
      funext fun s => hFapp s a e
    rw [hfun]
    refine h.congr_deriv ?_
    rw [hFapp, map_sum]
    simp only [map_smul]
  let X : ℝ × R3 → R3 := fun q => α q.2 q.1
  refine ⟨X, F, fun a => hα0 a, fun t a => hα a t, hF0, fun t a => ?_,
    fun t a e => ?_, fun Y hY0 hY => ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hδ'⟩ := flow_remainder v D K hD hDc hLip hDK (α a) (hα a)
      (fun k => α (a + k)) (fun k => by rw [hα0, hα0]) (fun k => hα (a + k))
      (fun k s => F s a k) (fun k => by rw [hF0]; rfl) (fun k s => hFode a k s) t c hc
    filter_upwards [closedBall_mem_nhds (0 : R3) hδ] with k hk
    rw [mem_closedBall, dist_zero_right] at hk
    exact hδ' k hk
  · rw [hDeq]
    exact hFode a e t
  · funext q
    have h := ODE_solution_unique_univ (v := v) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun t => (hLip t).lipschitzOnWith) (fun t => ⟨hY t q.2, trivial⟩)
      (fun t => ⟨hα q.2 t, trivial⟩) (by rw [hY0, hα0])
    exact congrFun h q.1

private noncomputable def flowEntryCLM (i j : Fin 3) : ((ℝ × R3) →L[ℝ] R3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ R3 ((0 : ℝ), (Pi.single j (1 : ℝ) : R3)))

private noncomputable def flowCurlCLM : ((ℝ × R3) →L[ℝ] R3) →L[ℝ] R3 :=
  ContinuousLinearMap.pi fun m =>
    (![flowEntryCLM 2 1 - flowEntryCLM 1 2, flowEntryCLM 0 2 - flowEntryCLM 2 0,
      flowEntryCLM 1 0 - flowEntryCLM 0 1] : Fin 3 → (((ℝ × R3) →L[ℝ] R3) →L[ℝ] ℝ)) m

private lemma flow_vorticity_eq (U : ℝ × R3 → R3) (hU : Differentiable ℝ U) :
    eulerVorticity U = fun q => flowCurlCLM (fderiv ℝ U q) := by
  funext q
  have h := ((hU (q.1, q.2)).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  rw [eulerVorticity]
  change cartesianCurl (patchDeformationMatrix (fderiv ℝ (U ∘ fun y => (q.1, y)) q.2)) = _
  rw [h]
  funext m
  fin_cases m <;> simp [flowCurlCLM, flowEntryCLM, cartesianCurl, patchDeformationMatrix]

private lemma flow_vorticity_contDiff (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (eulerVorticity U) := by
  rw [flow_vorticity_eq U (hU.differentiable (by norm_num))]
  exact flowCurlCLM.contDiff.comp (hU.fderiv_right (m := 1) (by norm_num))

/-- Vortex-stretching law along any C¹ particle path `p` with `p' = u(t, p)`. -/
private lemma stretching_along_path (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (p : ℝ → R3) (τ : ℝ) (hp : HasDerivAt p (U (τ, p τ)) τ) :
    HasDerivAt (fun σ => eulerVorticity U (σ, p σ))
      (fderiv ℝ (fun y => U (τ, y)) (p τ) (eulerVorticity U (τ, p τ)) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (τ, y)) (p τ))).trace •
          eulerVorticity U (τ, p τ)) τ := by
  set x := p τ with hx
  set G := fderiv ℝ (eulerVorticity U) (τ, x) with hG
  have hωG : HasFDerivAt (eulerVorticity U) G (τ, x) :=
    ((flow_vorticity_contDiff U hU).differentiable (by norm_num) (τ, x)).hasFDerivAt
  have hmat : HasDerivAt (fun σ => eulerVorticity U (σ, p σ)) (G (1, U (τ, x))) τ := by
    have hcurve : HasDerivAt (fun σ => (σ, p σ)) ((1 : ℝ), U (τ, x)) τ :=
      (hasDerivAt_id' τ).prodMk hp
    exact hωG.comp_hasDerivAt τ hcurve
  have hωy : HasFDerivAt (fun y => eulerVorticity U (τ, y))
      (G.comp (ContinuousLinearMap.inr ℝ ℝ R3)) x :=
    hωG.comp x (hasFDerivAt_prodMk_right τ x)
  have hspace : patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (τ, y)) x) *ᵥ
      U (τ, x) = G (0, U (τ, x)) := by
    rw [patch_deformation_mulVec, hωy.fderiv]
    rfl
  have hsplit : G (1, U (τ, x)) = G (1, 0) + G (0, U (τ, x)) := by
    rw [← map_add]
    simp
  have hstretch := euler_vorticity_stretching U Q hU hQ hEuler τ x
  rw [hspace, patch_deformation_mulVec] at hstretch
  exact hmat.congr_deriv (hsplit.trans hstretch)

private lemma det_eq_patch (L : R3 →L[ℝ] R3) : L.det = (patchDeformationMatrix L).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
  congr 1

/-- **Cauchy's vorticity formula and Helmholtz's first theorem for a C¹ flow map.** For Euler flow
with a gradient acceleration and any flow map `X` whose spatial derivative `F` solves the
Jacobian equation, `det F · ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial
vorticity are carried to curves tangent to the current vorticity. Joint C² regularity of `X` is
not required. -/
theorem helmholtz_cauchy_vorticity_of_C1_flow (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hzero : ∀ a, X (0, a) = a)
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFX : ∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    (F t a).det • eulerVorticity U (t, X (t, a)) = F t a (eulerVorticity U (0, a)) ∧
      HasDerivAt (fun y => X (t, γ y))
        ((σ s * (F t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hcauchy : ∀ b, (F t b).det • eulerVorticity U (t, X (t, b)) =
      F t b (eulerVorticity U (0, b)) := by
    intro b
    let A := fun r => (fderiv ℝ U (r, X (r, b))).comp (ContinuousLinearMap.inr ℝ ℝ R3)
    have hAeq : ∀ r, fderiv ℝ (fun y => U (r, y)) (X (r, b)) = A r := fun r =>
      ((hUd _).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right r (X (r, b)))).fderiv
    let g := fun r => (F r b).det • eulerVorticity U (r, X (r, b))
    let f := fun r => F r b (eulerVorticity U (0, b))
    have hJ : ∀ r, HasDerivAt (fun r => (F r b).det)
        ((patchDeformationMatrix (fderiv ℝ (fun y => U (r, y)) (X (r, b)))).trace *
          (F r b).det) r := by
      intro r
      set A' := fderiv ℝ (fun y => U (r, y)) (X (r, b))
      have hent : ∀ i j, HasDerivAt (fun s => patchDeformationMatrix (F s b) i j)
          ((patchDeformationMatrix A' * patchDeformationMatrix (F r b)) i j) r := by
        intro i j
        have h := hasDerivAt_pi.1 (hFode r b (Pi.single j 1)) i
        have hval : (patchDeformationMatrix A' * patchDeformationMatrix (F r b)) i j =
            A' (F r b (Pi.single j 1)) i := by
          rw [← patch_deformation_mulVec A']
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, patchDeformationMatrix]
        rw [hval]
        simpa [patchDeformationMatrix] using h
      have h := material_jacobian_hasDerivAt (fun s => patchDeformationMatrix (F s b))
        (patchDeformationMatrix A') r hent
      simpa only [← det_eq_patch] using h
    have hag : ∀ r, HasDerivAt g (A r (g r)) r := by
      intro r
      have hω := stretching_along_path U Q hU hQ hEuler (fun s => X (s, b)) r (hpath r b)
      have hprod := (hJ r).smul hω
      rw [hAeq] at hprod
      refine hprod.congr_deriv ?_
      simp only [g, map_smul, smul_sub, smul_smul]
      rw [mul_comm]
      abel
    have haf : ∀ r, HasDerivAt f (A r (f r)) r := by
      intro r
      have h := hFode r b (eulerVorticity U (0, b))
      rw [hAeq] at h
      exact h
    have hXc : Continuous fun r => X (r, b) :=
      continuous_iff_continuousAt.2 fun r => (hpath r b).continuousAt
    have hA : Continuous A :=
      ((hU.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk hXc)).clm_comp
        continuous_const
    let l := min 0 t - 1
    let r := max 0 t + 1
    have hl0 : l < 0 := by dsimp [l]; linarith [min_le_left (0 : ℝ) t]
    have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) t]
    have hlt : l < t := by dsimp [l]; linarith [min_le_right (0 : ℝ) t]
    have hrt : t < r := by dsimp [r]; linarith [le_max_right (0 : ℝ) t]
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image
      (f := fun τ => ‖A τ‖₊) hA.nnNorm.continuousOn
    have hLip (τ : ℝ) (hτ : τ ∈ Ioo l r) : LipschitzOnWith K (A τ) univ := by
      apply ((A τ).lipschitzWith.lipschitzOnWith).weaken
      exact hK (mem_image_of_mem _ ⟨hτ.1.le, hτ.2.le⟩)
    have hz : g 0 = f 0 := by
      simp only [g, f, hzero, hF0]
      simp [ContinuousLinearMap.det]
    exact ODE_solution_unique_of_mem_Ioo hLip ⟨hl0, hr0⟩
      (fun τ _ => ⟨hag τ, trivial⟩) (fun τ _ => ⟨haf τ, trivial⟩) hz ⟨hlt, hrt⟩
  refine ⟨hcauchy a, ?_⟩
  have hline := (hFX t (γ s)).comp_hasDerivAt s (hγ s)
  refine hline.congr_deriv ?_
  rw [map_smul, ← hcauchy (γ s), smul_smul]

/-- **Helmholtz's first theorem with the Lagrangian flow derived.** For a C² Euler flow with a
gradient acceleration whose spatial velocity gradient is bounded, the (unique) flow map and its
spatial derivative exist, and they satisfy Cauchy's formula `det F · ω(t, X) = F ω(0, a)` and the
transport of vortex lines. No flow-map hypothesis is assumed. -/
theorem helmholtz_vortex_lines_of_lipschitz_velocity (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a, (F t a).det • eulerVorticity U (t, X (t, a)) = F t a (eulerVorticity U (0, a))) ∧
      ∀ (t : ℝ) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) →
        ∀ s, HasDerivAt (fun y => X (t, γ y))
          ((σ s * (F t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := by
  obtain ⟨X, F, hzero, hpath, hF0, hFX, hFode, -⟩ :=
    lagrangian_flow_of_lipschitz_velocity U (hU.of_le (by norm_num)) K hK
  have hconst : ∀ a : R3, ∀ s : ℝ, HasDerivAt (fun _ : ℝ => a)
      ((fun _ : ℝ => (0 : ℝ)) s • eulerVorticity U (0, (fun _ : ℝ => a) s)) s := by
    intro a s
    exact (hasDerivAt_const s a).congr_deriv (by simp)
  refine ⟨X, F, hzero, hpath, hFX, fun t a => ?_, fun t γ σ hγ s => ?_⟩
  · exact (helmholtz_cauchy_vorticity_of_C1_flow U Q hU hQ hEuler X F hzero hpath hF0 hFX hFode
      t a (fun _ => a) (fun _ => 0) (hconst a) 0).1
  · exact (helmholtz_cauchy_vorticity_of_C1_flow U Q hU hQ hEuler X F hzero hpath hF0 hFX hFode
      t 0 γ σ hγ s).2


end Coelestis.ContinuumMechanics
