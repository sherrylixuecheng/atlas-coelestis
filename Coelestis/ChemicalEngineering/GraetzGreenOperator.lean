import Coelestis.ChemicalEngineering.GraetzHilbertSchmidt
import ForMathlib.Analysis.SturmLiouville.Operator

/-!
# CE-10 · The Graetz Green operator on `L²(0,1)`: compact, symmetric, with the modes as eigenvectors

Theory. The radial Graetz problem `(r R')' = −q r (1 − r²) R`, regular at the axis, `R(1) = 0`,
is inverted by the logarithmic kernel `k(r,s) = −log max(r,s)` against the weight
`w(s) = s (1 − s²)` (`graetz_mode_kernel_identity`). Conjugating by `√w` gives the symmetric kernel
`K(r,s) = √w(r) · k(r,s) · √w(s)` acting on the plain space `L²(0,1)`; the map `R ↦ √w · R` is an
isometry from the weighted space onto `L²(0,1)`, so this is the weighted problem in other clothes.

Setting. `HL = L²(0,1)` (Lebesgue measure on `(0,1)`) and its embedding of continuous functions,
both taken from the vendored lean_dft Sturm–Liouville library (`ForMathlib`, Apache-2.0).

Results.
* `graetzSymKernel_continuousOn`: `K` is continuous on the closed square, including the corner
  `(0,0)`, where `|K(r,s)| ≤ |m log m|` with `m = max(r,s)`.
* `graetzOp : HL →L[ℝ] HL`, `f ↦ (r ↦ ∫ K(r,s) f(s) ds)`; `graetzOp_ae` identifies it pointwise.
* `graetzOp_isCompactOperator` (Arzelà–Ascoli: the operator factors through `C([0,1])` and maps
  the unit ball to a bounded equicontinuous family) and `graetzOp_isSymmetric` (Fubini).
* `graetzOp_eigenspaces_dense`: the spectral theorem for compact self-adjoint operators (Mathlib),
  so the eigenvectors of `graetzOp` span a dense subspace of `L²(0,1)`.
* `graetzOp_mode_eigen`, `graetzOp_hasEigenvalue`: for every regular eigenvalue `q`
  (`graetzSeries q 1 = 0`) the function `√w · R_q` is a nonzero eigenvector of `graetzOp`
  with eigenvalue `1/q`.

Not covered here. That every eigenvector of `graetzOp` with nonzero eigenvalue is some `√w · R_q`
(axis uniqueness for the regular singular point) and that `graetzOp` is injective. Together with
`graetzOp_eigenspaces_dense` these give completeness of the Graetz modes.

Proof sketch. Continuity at the corner by squeezing with `x log x → 0`; elsewhere `log max` is
continuous. Operator construction, compactness and symmetry follow the lean_dft `Operator.lean`
pattern with this kernel. The eigen identity is `graetz_mode_kernel_identity` multiplied by `√w(r)`,
using `√w · √w = w` on `[0,1]`.

Catalogue: CE-10 (propositions CE-10.19 – CE-10.23).
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology Metric BoundedContinuousFunction SturmLiouville

/-- The symmetrized Graetz kernel `√w(r) · (−log max(r,s)) · √w(s)`. -/
noncomputable def graetzSymKernel (r s : ℝ) : ℝ :=
  Real.sqrt (graetzRadialWeight r) * graetzLogKernel r s * Real.sqrt (graetzRadialWeight s)

theorem graetzSymKernel_symm (r s : ℝ) : graetzSymKernel r s = graetzSymKernel s r := by
  unfold graetzSymKernel graetzLogKernel
  rw [max_comm]; ring

private theorem weight_nonneg' {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ graetzRadialWeight r := by
  unfold graetzRadialWeight
  exact mul_nonneg hr.1 (by nlinarith [hr.1, hr.2])

private theorem weight_le_self {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : graetzRadialWeight r ≤ r := by
  unfold graetzRadialWeight
  nlinarith [hr.1, hr.2, sq_nonneg r, mul_nonneg hr.1 (sq_nonneg r)]

private theorem symKernel_abs_le {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    |graetzSymKernel r s| ≤ |max r s * Real.log (max r s)| := by
  set m := max r s
  have hm : 0 ≤ m := le_trans hr.1 (le_max_left _ _)
  have h1 : Real.sqrt (graetzRadialWeight r) ≤ Real.sqrt m :=
    Real.sqrt_le_sqrt ((weight_le_self hr).trans (le_max_left _ _))
  have h2 : Real.sqrt (graetzRadialWeight s) ≤ Real.sqrt m :=
    Real.sqrt_le_sqrt ((weight_le_self hs).trans (le_max_right _ _))
  unfold graetzSymKernel graetzLogKernel
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg hm]
  calc Real.sqrt (graetzRadialWeight r) * |Real.log m| * Real.sqrt (graetzRadialWeight s)
      ≤ Real.sqrt m * |Real.log m| * Real.sqrt m := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
          (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    _ = m * |Real.log m| := by
        rw [mul_comm (Real.sqrt m * _), ← mul_assoc, Real.mul_self_sqrt hm]

/-- **The symmetrized kernel is continuous on the closed unit square.** -/
theorem graetzSymKernel_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => graetzSymKernel p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  intro p hp
  have hsw : Continuous fun r => Real.sqrt (graetzRadialWeight r) :=
    graetzRadialWeight_continuous.sqrt
  by_cases hm : max p.1 p.2 = 0
  · -- the corner `(0,0)`
    have hp1 : p.1 = 0 := le_antisymm (hm ▸ le_max_left _ _) hp.1.1
    have hp2 : p.2 = 0 := le_antisymm (hm ▸ le_max_right _ _) hp.2.1
    have hval : graetzSymKernel p.1 p.2 = 0 := by
      simp [graetzSymKernel, hp1, graetzRadialWeight]
    show Tendsto _ _ (𝓝 (graetzSymKernel p.1 p.2))
    rw [hval]
    have hg : Tendsto (fun q : ℝ × ℝ => |max q.1 q.2 * Real.log (max q.1 q.2)|)
        (𝓝[Icc 0 1 ×ˢ Icc 0 1] p) (𝓝 0) := by
      have hc : Continuous fun q : ℝ × ℝ => |max q.1 q.2 * Real.log (max q.1 q.2)| :=
        (Real.continuous_mul_log.comp (continuous_fst.max continuous_snd)).abs
      have := (hc.tendsto p).mono_left (nhdsWithin_le_nhds (s := Icc 0 1 ×ˢ Icc 0 1))
      simpa [hm] using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.norm_eq_abs]
    exact symKernel_abs_le hq.1 hq.2
  · have hlog : ContinuousAt (fun q : ℝ × ℝ => Real.log (max q.1 q.2)) p :=
      ((continuous_fst.max continuous_snd).continuousAt (x := p)).log hm
    have : ContinuousAt (fun q : ℝ × ℝ => graetzSymKernel q.1 q.2) p := by
      unfold graetzSymKernel graetzLogKernel
      exact ((hsw.comp continuous_fst).continuousAt.mul hlog.neg).mul
        (hsw.comp continuous_snd).continuousAt
    exact this.continuousWithinAt

theorem graetzSymKernel_exists_bound :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |graetzSymKernel x y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    graetzSymKernel_continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy =>
    ((hC (x, y) ⟨hx, hy⟩).trans (le_max_left _ _))⟩

private theorem symKernel_unif (ε : ℝ) (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ x ∈ Icc (0 : ℝ) 1,
    ∀ x' ∈ Icc (0 : ℝ) 1, |x - x'| < δ → ∀ y ∈ Icc (0 : ℝ) 1,
      |graetzSymKernel x y - graetzSymKernel x' y| < ε := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    graetzSymKernel_continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun x hx x' hx' hxx y hy => ?_⟩
  have := h (x, y) ⟨hx, hy⟩ (x', y) ⟨hx', hy⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt hxx hδ)
  rwa [Real.dist_eq] at this

theorem graetzSymKernel_aestronglyMeasurable {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y => graetzSymKernel x y) vol01 := by
  have hc : ContinuousOn (fun y => graetzSymKernel x y) (Icc 0 1) := by
    refine graetzSymKernel_continuousOn.comp (f := fun y : ℝ => (x, y)) ?_ ?_
    · exact (continuousOn_const (c := x)).prodMk continuousOn_id
    · exact fun y hy => Set.mk_mem_prod hx hy
  exact (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo

/-- The kernel slice `K(x, ·)` in `L²(0,1)`. -/
noncomputable def graetzKsl (x : Icc (0 : ℝ) 1) : HL :=
  MemLp.toLp (fun y => graetzSymKernel x y)
    (MemLp.of_bound (graetzSymKernel_aestronglyMeasurable x.2)
      (Classical.choose graetzSymKernel_exists_bound)
      ((ae_mem_Icc).mono fun y hy => by
        rw [Real.norm_eq_abs]
        exact (Classical.choose_spec graetzSymKernel_exists_bound).2 x x.2 y hy))

private theorem graetzKsl_ae (x : Icc (0 : ℝ) 1) :
    (graetzKsl x : ℝ → ℝ) =ᵐ[vol01] fun y => graetzSymKernel x y :=
  MemLp.coeFn_toLp _

theorem graetzKsl_continuous : Continuous graetzKsl := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := symKernel_unif (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  rw [dist_eq_norm]
  have hxx : |(x' : ℝ) - x| < δ := by
    rw [Subtype.dist_eq, Real.dist_eq] at hx'; exact hx'
  have hb := Lp.norm_le_of_ae_bound (f := graetzKsl x' - graetzKsl x) (p := 2)
    (by positivity : (0 : ℝ) ≤ ε / 2) (by
      filter_upwards [Lp.coeFn_sub (graetzKsl x') (graetzKsl x), graetzKsl_ae x',
        graetzKsl_ae x, ae_mem_Icc] with y h1 h2 h3 hy
      rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs]
      exact (h x' x'.2 x x.2 hxx y hy).le)
  have : ‖graetzKsl x' - graetzKsl x‖ ≤ ε / 2 := by
    simpa [measureUnivNNReal_vol01] using hb
  linarith

theorem graetzKsl_norm_le : ∃ C, 0 ≤ C ∧ ∀ x : Icc (0 : ℝ) 1, ‖graetzKsl x‖ ≤ C := by
  obtain ⟨C, hC0, hCb⟩ := graetzSymKernel_exists_bound
  refine ⟨C, hC0, fun x => ?_⟩
  have hb := Lp.norm_le_of_ae_bound (f := graetzKsl x) (p := 2) hC0 (by
    filter_upwards [graetzKsl_ae x, ae_mem_Icc] with y h1 hy
    rw [h1, Real.norm_eq_abs]; exact hCb x x.2 y hy)
  simpa [measureUnivNNReal_vol01] using hb

/-- `f ↦ (x ↦ ⟪K(x,·), f⟫)` into bounded continuous functions on `[0,1]`. -/
noncomputable def graetzBop : HL →L[ℝ] (Icc (0 : ℝ) 1 →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => inner ℝ (graetzKsl x) f, graetzKsl_continuous.inner continuous_const⟩
      map_add' := fun f g => by ext x; simp [inner_add_right]
      map_smul' := fun r f => by ext x; simp [inner_smul_right] }
    (Classical.choose graetzKsl_norm_le) fun f => by
      have hC := Classical.choose_spec graetzKsl_norm_le
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hC.1 (norm_nonneg f))).2 fun x => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC.2 x) (norm_nonneg _))

private theorem graetzBop_apply (f : HL) (x : Icc (0 : ℝ) 1) :
    graetzBop f x = inner ℝ (graetzKsl x) f := rfl

/-- **The Graetz Green operator on `L²(0,1)`** (symmetrized kernel). -/
noncomputable def graetzOp : HL →L[ℝ] HL := Jop.comp graetzBop

/-- The operator acts by integration against the symmetrized kernel. -/
theorem graetzOp_ae (f : HL) :
    (graetzOp f : ℝ → ℝ) =ᵐ[vol01] fun x => ∫ y, graetzSymKernel x y * f y ∂vol01 := by
  filter_upwards [MemLp.coeFn_toLp (memLp_comp_projIcc (graetzBop f)),
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  change (Jop (graetzBop f) : ℝ → ℝ) x = _
  simp only [Jop, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
  rw [hx, graetzBop_apply, L2.inner_def]
  have hpx : ((projIcc 0 1 zero_le_one x : Icc (0 : ℝ) 1) : ℝ) = x := by
    simp [projIcc_of_mem _ (Ioo_subset_Icc_self hxI)]
  refine integral_congr_ae ?_
  filter_upwards [graetzKsl_ae (projIcc 0 1 zero_le_one x)] with y hy
  rw [hy, hpx]
  simp [mul_comm]

private theorem isCompactOperator_graetzBop : IsCompactOperator graetzBop := by
  obtain ⟨C, hC0, hC⟩ := graetzKsl_norm_le
  set A := graetzBop '' closedBall 0 1
  have hcpt : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc A
      (fun g x hg => ?_) ?_
    · obtain ⟨f, hf, rfl⟩ := hg
      rw [mem_closedBall, dist_zero_right] at hf
      rw [graetzBop_apply, mem_Icc, ← abs_le]
      have h1 := abs_real_inner_le_norm (graetzKsl x) f
      have h2 : ‖graetzKsl x‖ * ‖f‖ ≤ C := by
        nlinarith [hC x, norm_nonneg f, norm_nonneg (graetzKsl x)]
      linarith
    · intro x0
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      have hcx := graetzKsl_continuous.continuousAt (x := x0)
      rw [Metric.continuousAt_iff] at hcx
      obtain ⟨δ, hδ, hδc⟩ := hcx (ε / 2) (by positivity)
      refine ⟨δ, hδ, fun x hx g => ?_⟩
      obtain ⟨_, ⟨f, hf, rfl⟩⟩ := g
      rw [mem_closedBall, dist_zero_right] at hf
      simp only [Real.dist_eq, graetzBop_apply]
      rw [← inner_sub_left]
      have h1 := hδc hx
      rw [dist_eq_norm] at h1
      rw [← norm_neg, neg_sub] at h1
      calc |inner ℝ (graetzKsl x0 - graetzKsl x) f| ≤ ‖graetzKsl x0 - graetzKsl x‖ * ‖f‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ε / 2 * 1 := mul_le_mul h1.le hf (norm_nonneg _) (by positivity)
        _ < ε := by linarith
  refine ⟨closure A, hcpt, ?_⟩
  refine Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) fun f hf => ?_
  exact subset_closure ⟨f, hf, rfl⟩

/-- **The Graetz Green operator is compact** (Arzelà–Ascoli). -/
theorem graetzOp_isCompactOperator : IsCompactOperator graetzOp :=
  isCompactOperator_graetzBop.clm_comp Jop

private theorem integrable_symKernel_prod {f g : ℝ → ℝ} (hf : Integrable f vol01)
    (hg : Integrable g vol01) :
    Integrable (fun z : ℝ × ℝ => graetzSymKernel z.1 z.2 * (g z.1 * f z.2))
      (vol01.prod vol01) := by
  obtain ⟨C, -, hC⟩ := graetzSymKernel_exists_bound
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => graetzSymKernel z.1 z.2) (vol01.prod vol01) := by
    rw [prod_vol01]
    exact (graetzSymKernel_continuousOn.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      |>.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hb : ∀ᵐ z ∂(vol01.prod vol01), ‖graetzSymKernel z.1 z.2‖ ≤ C := by
    rw [prod_vol01]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    rw [Real.norm_eq_abs]
    exact hC _ (Ioo_subset_Icc_self hz.1) _ (Ioo_subset_Icc_self hz.2)
  exact (hg.mul_prod hf).bdd_mul hm hb

private theorem inner_graetzOp (f g : HL) :
    inner ℝ (graetzOp f) g = ∫ x, (∫ y, graetzSymKernel x y * f y ∂vol01) * g x ∂vol01 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [graetzOp_ae f] with x hx
  rw [hx]
  simp [mul_comm]

/-- **The Graetz Green operator is symmetric** (Fubini and `K(r,s) = K(s,r)`). -/
theorem graetzOp_symm (f g : HL) : inner ℝ (graetzOp f) g = inner ℝ f (graetzOp g) := by
  rw [real_inner_comm (graetzOp g) f, inner_graetzOp, inner_graetzOp]
  have hF := integrable_symKernel_prod (integrable_HL f) (integrable_HL g)
  have hG := integrable_symKernel_prod (integrable_HL g) (integrable_HL f)
  have e1 : ∫ x, (∫ y, graetzSymKernel x y * f y ∂vol01) * g x ∂vol01 =
      ∫ z, graetzSymKernel z.1 z.2 * (g z.1 * f z.2) ∂(vol01.prod vol01) := by
    rw [integral_prod _ hF]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← integral_mul_const]
    congr 1; funext y; ring
  have e2 : ∫ x, (∫ y, graetzSymKernel x y * g y ∂vol01) * f x ∂vol01 =
      ∫ z, graetzSymKernel z.1 z.2 * (f z.1 * g z.2) ∂(vol01.prod vol01) := by
    rw [integral_prod _ hG]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← integral_mul_const]
    congr 1; funext y; ring
  rw [e1, e2, ← integral_prod_swap]
  congr 1; funext z
  simp only [Prod.fst_swap, Prod.snd_swap, graetzSymKernel_symm z.2 z.1]
  ring

theorem graetzOp_isSymmetric : (graetzOp : HL →ₗ[ℝ] HL).IsSymmetric :=
  fun f g => graetzOp_symm f g

/-- **Spectral theorem for the Graetz operator**: its eigenspaces span a dense subspace
of `L²(0,1)` (trivial orthogonal complement). -/
theorem graetzOp_eigenspaces_dense :
    (⨆ μ, Module.End.eigenspace (graetzOp : Module.End ℝ HL) μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot graetzOp_isCompactOperator
    graetzOp_isSymmetric

/-! ### The regular modes are eigenvectors -/

theorem graetzSymMode_memLp (q : ℝ) :
    MemLp (fun r => Real.sqrt (graetzRadialWeight r) * graetzMode q r) 2 vol01 := by
  have hc : Continuous fun r => Real.sqrt (graetzRadialWeight r) * graetzMode q r :=
    graetzRadialWeight_continuous.sqrt.mul (graetzMode_continuous q)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C ((ae_mem_Icc).mono fun y hy => hC y hy)

/-- The symmetrized mode `√w · R_q` in `L²(0,1)`. -/
noncomputable def graetzSymMode (q : ℝ) : HL := (graetzSymMode_memLp q).toLp

/-- **Each regular mode is an eigenvector**: `graetzOp (√w R_q) = (1/q) • √w R_q`. -/
theorem graetzOp_mode_eigen (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    graetzOp (graetzSymMode q) = (1 / q) • graetzSymMode q := by
  have hcoe : (graetzSymMode q : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) * graetzMode q r := MemLp.coeFn_toLp _
  refine Lp.ext ?_
  filter_upwards [graetzOp_ae (graetzSymMode q), Lp.coeFn_smul (1 / q) (graetzSymMode q), hcoe,
    ae_restrict_mem measurableSet_Ioo] with x hx hs hc hxI
  rw [hx, hs, Pi.smul_apply, hc, smul_eq_mul]
  have hxI' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxI
  have hint : ∫ y, graetzSymKernel x y * (graetzSymMode q : ℝ → ℝ) y ∂vol01 =
      ∫ y, Real.sqrt (graetzRadialWeight x) *
        (graetzRadialWeight y * graetzLogKernel x y * graetzMode q y) ∂vol01 := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe, ae_mem_Icc] with y hy hyI
    rw [hy]
    unfold graetzSymKernel
    have hw := Real.mul_self_sqrt (weight_nonneg' hyI)
    calc Real.sqrt (graetzRadialWeight x) * graetzLogKernel x y *
          Real.sqrt (graetzRadialWeight y) *
          (Real.sqrt (graetzRadialWeight y) * graetzMode q y)
        = Real.sqrt (graetzRadialWeight x) *
          ((Real.sqrt (graetzRadialWeight y) * Real.sqrt (graetzRadialWeight y)) *
            graetzLogKernel x y * graetzMode q y) := by ring
      _ = _ := by rw [hw]
  rw [hint, integral_const_mul, integral_vol01,
    graetz_mode_kernel_identity q hWall ⟨hxI.1, hxI.2.le⟩]
  ring

/-- The symmetrized mode is nonzero: `⟪√w R_q, √w R_q⟫ = ∫₀¹ w R_q² > 0`. -/
theorem graetzSymMode_ne_zero (q : ℝ) : graetzSymMode q ≠ 0 := by
  intro h0
  have hcoe : (graetzSymMode q : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) * graetzMode q r := MemLp.coeFn_toLp _
  have hinner : inner ℝ (graetzSymMode q) (graetzSymMode q) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r ^ 2 := by
    rw [L2.inner_def, ← integral_vol01]
    refine integral_congr_ae ?_
    filter_upwards [hcoe, ae_mem_Icc] with y hy hyI
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial]
    have hw := Real.mul_self_sqrt (weight_nonneg' hyI)
    calc Real.sqrt (graetzRadialWeight y) * graetzMode q y *
          (Real.sqrt (graetzRadialWeight y) * graetzMode q y)
        = (Real.sqrt (graetzRadialWeight y) * Real.sqrt (graetzRadialWeight y)) *
            graetzMode q y ^ 2 := by ring
      _ = _ := by rw [hw]
  have hpos := graetz_mode_norm_pos q
  rw [← hinner, h0, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

/-- **Every regular Graetz eigenvalue `q` gives the eigenvalue `1/q` of `graetzOp`.** -/
theorem graetzOp_hasEigenvalue (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    Module.End.HasEigenvalue (graetzOp : Module.End ℝ HL) (1 / q) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (graetzOp_mode_eigen q hWall), graetzSymMode_ne_zero q⟩

end Coelestis.ChemicalEngineering
