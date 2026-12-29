import Coelestis.GeneralRelativity.HawkingPenroseSecondVariation
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# GR-45 · Hawking–Penrose compact level with `m = n - 1` transverse directions

Setting. A timelike geodesic of an `n`-dimensional spacetime, parametrized by proper time `t`, in
Fermi coordinates `(t, x)`, `x ∈ ℝ^m`, `m = n - 1` (signature `(-, +, …, +)`). Model assumption, as
in the scalar case (`HawkingPenroseSecondVariation`): the metric is taken to second order in `x`,

`ds² = -(1 + ⟨K(t) x, x⟩) dt² + |dx|²`,

where `K(t)` is the tidal tensor `K_ab = R_{a c b d} T^c T^d` on the orthogonal complement of the
tangent `T`, a symmetric `m × m` matrix (`Matrix (Fin m) (Fin m) ℝ`). Its Jacobi equation along
`x = 0` is the matrix equation `Y'' + K Y = 0`. Then:

* `tr K = R_ab T^a T^b`, so the timelike convergence condition reads `tr K ≥ 0`;
* the generic condition `T_[a R_b]cd[e T_f] T^c T^d ≠ 0` at a point reads `K(t₀) ≠ 0`.

Variations: `t ↦ (t, ε η(t))` with `η : ℝ → ℝ^m` whose components are piecewise `C¹` fixed-endpoint
fields (`VecAdmissibleVariation`, componentwise the scalar class `JacobiAdmissibleVariation`).
Proper time `τ(ε) = ∫ √(1 + ⟨K εη, εη⟩ - |εη'|²)` (`vecProperTime`), index form
`I(η) = ∫ (|η'|² - ⟨K η, η⟩)` (`vecIndexForm`).

What changes against the scalar chain.
* Second variation: the integrand is again `√(1 - ε² f)` with `f = |η'|² - ⟨Kη, η⟩`, so the scalar
  expansion and differentiation lemmas (`jacobi_sqrt_integral_expansion`,
  `jacobi_sqrt_integral_hasDerivAt`) apply unchanged; only boundedness and measurability of `f` are
  new (`vecAdmissible_integrand_bounded`, reusing the scalar lemma componentwise).
  `vecProperTime_deriv_deriv`: `τ'(0) = 0`, `τ''(0) = -I(η)`;
  `vecIndexFormNonneg_of_properTimeLocalMax`: local maximality gives `I ≥ 0`.
* Focusing: with several directions `⟨K e, e⟩` may change sign, so the scalar focusing argument
  (which needs `k ≥ 0`) does not restrict to a single direction. Summing the index form over an
  orthonormal frame, `Σ_i I(f e_i) = m ∫ f'² - ∫ f² tr K`, uses only `tr K ≥ 0`; this sum is made
  `O(1/L)` by a trapezoid `f` of ramp length `L`. The generic condition enters at second order:
  the trial fields `η_i = f e_i + s χ S e_i` (`S = K(t₀)`, `χ` a `C¹` bump near `t₀` where `f = 1`)
  add `-s ∫ χ (tr(K S) + tr(Sᵀ K)) + O(s²)`, a fixed negative amount for small `s > 0`, since
  `tr(K(t₀) S) = tr(Sᵀ S) > 0`. This is the variational counterpart of shear generation in the
  Raychaudhuri equation; the matrix Riccati / Raychaudhuri equation for `θ = tr(Y'Y⁻¹)` and the
  existence of conjugate points of `Y'' + K Y = 0` are not needed and not formalized here.
  `vec_indexForm_neg_of_generic`: `K` continuous symmetric, `tr K ≥ 0`, `K(t₀) ≠ 0` ⇒ some segment
  carries an admissible `η` with `I(η) < 0`.
* `hawking_penrose_incomplete_of_compact_time_level_transverse`: the dimension-`n` form of GR-45.9;
  incompleteness from causal-line extraction `hLine`, continuity and symmetry of the tidal tensor,
  `tr K ≥ 0`, `K ≠ 0` somewhere, and local maximality of proper time on segments of complete
  maximizing geodesics in this model. It calls the host GR-45.2 directly.

Not covered: derivation of the quadratic Fermi form from a general Lorentzian metric (higher Fermi
terms enter at order `ε³`, not formalized); non-graph variations; null geodesics; causal-line
extraction `hLine`.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory Matrix
open scoped Interval Manifold ContDiff

variable {m : ℕ}

/-- The index form `∫_a^c (|η'|² - ⟨K η, η⟩)` of a vector transverse variation `η` with
derivative `η'`, for a tidal tensor `K(t)`. -/
noncomputable def vecIndexForm (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ)
    (η η' : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in a..c, (η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)

/-- Vector variations whose components are piecewise `C¹` fixed-endpoint fields on `[a, c]`. -/
def VecAdmissibleVariation (a c : ℝ) (η η' : ℝ → Fin m → ℝ) : Prop :=
  ∀ i, JacobiAdmissibleVariation a c (fun t => η t i) (fun t => η' t i)

/-- The vector index form is nonnegative on every admissible variation of `[a, c]`. -/
def VecIndexFormNonneg (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' → 0 ≤ vecIndexForm K a c η η'

/-- Proper time on `[a, c]` of the curve `t ↦ (t, ε η(t))` in the quadratic Fermi model
`ds² = -(1 + ⟨K(t) x, x⟩) dt² + |dx|²`. -/
noncomputable def vecProperTime (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ)
    (η η' : ℝ → Fin m → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in a..c, Real.sqrt (1 + (K t *ᵥ (ε • η t)) ⬝ᵥ (ε • η t) - (ε • η' t) ⬝ᵥ (ε • η' t))

/-- The geodesic `x = 0` locally maximizes proper time on `[a, c]` among the admissible vector
variations: for each admissible `η`, `τ(ε) ≤ τ(0)` for all small `ε`. -/
def VecProperTimeLocalMax (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' →
    ∀ᶠ ε in 𝓝 (0 : ℝ), vecProperTime K a c η η' ε ≤ vecProperTime K a c η η' 0

/-- The vector index-form integrand of an admissible variation is a.e. strongly measurable and
bounded on `(a, c]`. -/
theorem vecAdmissible_integrand_bounded {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    {a c : ℝ} (hac : a < c) {η η' : ℝ → Fin m → ℝ} (hAdm : VecAdmissibleVariation a c η η') :
    AEStronglyMeasurable (fun t => η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)
        (volume.restrict (Ι a c)) ∧
      ∃ F, 0 ≤ F ∧ ∀ t ∈ Ι a c, |η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t| ≤ F := by
  have hi := fun i => jacobiAdmissible_integrand_bounded (k := fun _ => 0) continuous_const hac
    (hAdm i)
  choose hmeas F hF0 hF using hi
  have hηc : ∀ i, ContinuousOn (fun t => η t i) (Icc a c) := fun i => (hAdm i).1
  have hqe : (fun t => (K t *ᵥ η t) ⬝ᵥ η t) =
      fun t => ∑ i, (∑ j, K t i j * η t j) * η t i := by
    funext t; simp [dotProduct, mulVec]
  have hq : ContinuousOn (fun t => (K t *ᵥ η t) ⬝ᵥ η t) (Icc a c) := by
    rw [hqe]
    exact continuousOn_finsetSum _ fun i _ => (continuousOn_finsetSum _ fun j _ =>
      (hK.matrix_elem i j).continuousOn.mul (hηc j)).mul (hηc i)
  have hsub : Ι a c ⊆ Icc a c := by rw [uIoc_of_le hac.le]; exact Ioc_subset_Icc_self
  have hqm := (hq.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_set hsub
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hsplit : ∀ t, η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t =
      (∑ i, (η' t i ^ 2 - (fun _ => (0 : ℝ)) t * η t i ^ 2)) - (K t *ᵥ η t) ⬝ᵥ η t := by
    intro t; simp [dotProduct, sq]
  refine ⟨?_, ∑ i, F i + |Mq|, add_nonneg (Finset.sum_nonneg fun i _ => hF0 i) (abs_nonneg _),
    fun t ht => ?_⟩
  · simp_rw [hsplit]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hmeas i).sub hqm
  · rw [hsplit]
    have h1 : |∑ i, (η' t i ^ 2 - (fun _ => (0 : ℝ)) t * η t i ^ 2)| ≤ ∑ i, F i :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hF i t ht)
    have h2' : |(K t *ᵥ η t) ⬝ᵥ η t| ≤ Mq := by
      simpa [Real.norm_eq_abs] using hMq t (hsub ht)
    have h2 : |(K t *ᵥ η t) ⬝ᵥ η t| ≤ |Mq| := h2'.trans (le_abs_self _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Admissible vector variations have an interval-integrable index-form integrand. -/
theorem vecAdmissible_integrand_intervalIntegrable {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) {a c : ℝ} (hac : a < c) {η η' : ℝ → Fin m → ℝ}
    (hAdm : VecAdmissibleVariation a c η η') :
    IntervalIntegrable (fun t => η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t) volume a c := by
  obtain ⟨hfm, F, -, hfF⟩ := vecAdmissible_integrand_bounded hK hac hAdm
  exact IntervalIntegrable.mono_fun' (g := fun _ => F) intervalIntegrable_const hfm
    ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => by
      simp only [Real.norm_eq_abs]; exact hfF t ht))

/-- In the quadratic Fermi model the proper time is `∫ √(1 - ε² (|η'|² - ⟨K η, η⟩))`. -/
theorem vecProperTime_eq (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) (η η' : ℝ → Fin m → ℝ) :
    vecProperTime K a c η η' = fun ε => ∫ t in a..c,
      Real.sqrt (1 - ε ^ 2 * (η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)) := by
  funext ε
  unfold vecProperTime
  congr 1
  funext t
  congr 1
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The unvaried geodesic has proper time `c - a`. -/
theorem vecProperTime_zero (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (a c : ℝ)
    (η η' : ℝ → Fin m → ℝ) : vecProperTime K a c η η' 0 = c - a := by
  simp [vecProperTime]

/-- Second variation formula with `m` transverse directions: `τ'(0) = 0` and `τ''(0) = -I(η)`. -/
theorem vecProperTime_deriv_deriv {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    {a c : ℝ} (hac : a < c) {η η' : ℝ → Fin m → ℝ} (hAdm : VecAdmissibleVariation a c η η') :
    deriv (vecProperTime K a c η η') 0 = 0 ∧
      deriv (deriv (vecProperTime K a c η η')) 0 = -vecIndexForm K a c η η' := by
  obtain ⟨hfm, F, hF, hfF⟩ := vecAdmissible_integrand_bounded hK hac hAdm
  obtain ⟨h1, h2⟩ := jacobi_sqrt_integral_hasDerivAt hfm hF hfF
  set τ' : ℝ → ℝ := fun x => ∫ t in a..c, -(x * (η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)) /
      Real.sqrt (1 - x ^ 2 * (η' t ⬝ᵥ η' t - (K t *ᵥ η t) ⬝ᵥ η t)) with hτ'
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt (vecProperTime K a c η η') (τ' ε) ε := by
    rw [vecProperTime_eq]
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity)) h1
  have heq : deriv (vecProperTime K a c η η') =ᶠ[𝓝 0] τ' := hev.mono fun _ h => h.deriv
  exact ⟨hev.self_of_nhds.deriv.trans (by simp [hτ']), heq.deriv_eq.trans h2.deriv⟩

/-- If `∫ √(1 - ε² f) ≤ c - a` for all small `ε`, with `f` bounded and measurable, then
`∫ f ≥ 0` (second-order necessary condition, abstract form). -/
theorem jacobi_integral_nonneg_of_sqrt_localMax {f : ℝ → ℝ} {a c F : ℝ} (hac : a ≤ c)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ι a c))) (hF : 0 ≤ F)
    (hfF : ∀ t ∈ Ι a c, |f t| ≤ F)
    (hMax : ∀ᶠ ε in 𝓝 (0 : ℝ), (∫ t in a..c, Real.sqrt (1 - ε ^ 2 * f t)) ≤ c - a) :
    0 ≤ ∫ t in a..c, f t := by
  by_contra hneg
  rw [not_le] at hneg
  set I := ∫ t in a..c, f t with hI
  set C := F ^ 2 / 2 * (c - a) with hCdef
  set r := 1 / (2 * F + 2)
  have hr : 0 < r := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hMax
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hγ : 0 < -I / (2 * (|C| + 1)) := div_pos (by linarith) (by positivity)
  set ε := min (δ / 2) (min r (min 1 (-I / (2 * (|C| + 1))))) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (lt_min hr (lt_min one_pos hγ))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : ε ≤ -I / (2 * (|C| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle := hball (show dist ε 0 < δ by rwa [dist_zero_right, Real.norm_eq_abs,
    abs_of_pos hεpos])
  have hT := jacobi_sqrt_integral_expansion hac hfm hF hfF
    (show |ε| ≤ 1 / (2 * F + 2) by rw [abs_of_pos hεpos]; exact hεr)
  rw [← hI, ← hCdef] at hT
  have h1 : -I / 2 * ε ^ 2 ≤ |C| * ε ^ 4 := by
    have := (abs_le.1 hT).1
    nlinarith [le_abs_self C, pow_nonneg (sq_nonneg ε) 2]
  have h2 : -I / 2 ≤ |C| * ε ^ 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have : -I / 2 * ε ^ 2 ≤ (|C| * ε ^ 2) * ε ^ 2 := by
      linarith [show |C| * ε ^ 4 = (|C| * ε ^ 2) * ε ^ 2 by ring]
    exact le_of_mul_le_mul_right this hε2
  have h3 : ε ^ 2 ≤ ε := by nlinarith
  have h4 : |C| * ε ≤ |C| * (-I / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_left hεγ hC0
  have h5 : |C| * (-I / (2 * (|C| + 1))) < -I / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hC0]

/-- Local maximality of proper time among admissible vector variations forces the vector index
form to be nonnegative (second-order necessary condition, `m` transverse directions). -/
theorem vecIndexFormNonneg_of_properTimeLocalMax {K : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) {a c : ℝ} (hac : a < c) (hMax : VecProperTimeLocalMax K a c) :
    VecIndexFormNonneg K a c := by
  intro η η' hAdm
  obtain ⟨hfm, F, hF, hfF⟩ := vecAdmissible_integrand_bounded hK hac hAdm
  refine jacobi_integral_nonneg_of_sqrt_localMax hac.le hfm hF hfF ?_
  exact (hMax η η' hAdm).mono fun ε hε => by
    rw [vecProperTime_zero, vecProperTime_eq] at hε; exact hε

/-- `tr((x I + y S)ᵀ K (x I + y S))` expanded. -/
theorem vec_trace_quadratic (K S : Matrix (Fin m) (Fin m) ℝ) (x y : ℝ) :
    trace ((x • (1 : Matrix (Fin m) (Fin m) ℝ) + y • S)ᵀ * K * (x • 1 + y • S)) =
      x ^ 2 * trace K + x * y * (trace (K * S) + trace (Sᵀ * K)) +
        y ^ 2 * trace (Sᵀ * K * S) := by
  simp only [transpose_add, transpose_smul, transpose_one, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, trace_add, trace_smul, smul_eq_mul]
  ring

/-- `tr((x I + y S)ᵀ (x I + y S))` expanded. -/
theorem vec_trace_sq (S : Matrix (Fin m) (Fin m) ℝ) (x y : ℝ) :
    trace ((x • (1 : Matrix (Fin m) (Fin m) ℝ) + y • S)ᵀ * (x • 1 + y • S)) =
      x ^ 2 * m + 2 * x * y * trace S + y ^ 2 * trace (Sᵀ * S) := by
  simp only [transpose_add, transpose_smul, transpose_one, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, trace_add, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin, trace_transpose]
  ring

/-- Summing the index-form integrand over the columns of `Y` gives a trace. -/
theorem vec_sum_columns (K Y Y' : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i, ((fun j => Y' j i) ⬝ᵥ (fun j => Y' j i) - (K *ᵥ fun j => Y j i) ⬝ᵥ fun j => Y j i) =
      trace (Y'ᵀ * Y') - trace (Yᵀ * K * Y) := by
  have h1 : ∑ i, (fun j => Y' j i) ⬝ᵥ (fun j => Y' j i) = trace (Y'ᵀ * Y') := by
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, dotProduct]
  have h2 : ∑ i, (K *ᵥ fun j => Y j i) ⬝ᵥ (fun j => Y j i) = trace (Yᵀ * K * Y) := by
    rw [Matrix.mul_assoc]
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_sub_distrib, h1, h2]

/-- A nonzero real matrix has `tr(Sᵀ S) > 0`. -/
theorem vec_trace_transpose_mul_self_pos {S : Matrix (Fin m) (Fin m) ℝ} (hS : S ≠ 0) :
    0 < trace (Sᵀ * S) := by
  have h : trace (Sᵀ * S) = ∑ a, ∑ b, S b a ^ 2 := by simp [trace, Matrix.mul_apply, sq]
  obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hS (Matrix.ext fun i j => by simpa using hne i j)
  rw [h]
  have hpos : 0 < S i j ^ 2 := by positivity
  exact hpos.trans_le ((Finset.single_le_sum (f := fun b => S b j ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ i)).trans (Finset.single_le_sum
      (f := fun a => ∑ b, S b a ^ 2) (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
      (Finset.mem_univ j)))

/-- Linear combinations of admissible scalar variations are admissible. -/
theorem jacobiAdmissible_linear {a c α β : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : JacobiAdmissibleVariation a c u u') (hv : JacobiAdmissibleVariation a c v v') :
    JacobiAdmissibleVariation a c (fun t => α * u t + β * v t)
      (fun t => α * u' t + β * v' t) := by
  obtain ⟨huc, hua, huc', ⟨Bu, hBu⟩, Mu, hMu⟩ := hu
  obtain ⟨hvc, hva, hvc', ⟨Bv, hBv⟩, Mv, hMv⟩ := hv
  refine ⟨(continuousOn_const.mul huc).add (continuousOn_const.mul hvc), by simp [hua, hva],
    by simp [huc', hvc'], ⟨Bu ∪ Bv, fun t ht htB => ?_⟩, |α| * Mu + |β| * Mv, fun t ht => ?_⟩
  · simp only [Finset.mem_union, not_or] at htB
    obtain ⟨hdu, hcu⟩ := hBu t ht htB.1
    obtain ⟨hdv, hcv⟩ := hBv t ht htB.2
    exact ⟨(hdu.const_mul α).add (hdv.const_mul β),
      (continuousAt_const.mul hcu).add (continuousAt_const.mul hcv)⟩
  · calc |α * u' t + β * v' t| ≤ |α * u' t| + |β * v' t| := abs_add_le _ _
      _ = |α| * |u' t| + |β| * |v' t| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * Mu + |β| * Mv := add_le_add (mul_le_mul_of_nonneg_left (hMu t ht)
          (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hMv t ht) (abs_nonneg _))

private theorem jacobi_bump_exists_closed_pieces {p q : ℝ} (hpq : p < q) :
    ∃ χ χ' : ℝ → ℝ, Continuous χ ∧ Continuous χ' ∧ (∀ t, t ≤ p ∨ q ≤ t → χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ∈ Ioo p q, 0 < χ t) ∧
      (∀ a c, a < p → q < c → JacobiAdmissibleVariation a c χ χ') ∧
      ∀ a c, a < p → q < c → IsPiecewiseContMDiffOn 𝓘(ℝ) 1 χ a c := by
  have hg : ∀ t, HasDerivAt (fun t => (t - p) * (q - t)) (p + q - 2 * t) t := fun t => by
    have := ((hasDerivAt_id' t).sub_const p).mul ((hasDerivAt_id' t).const_sub q)
    convert this using 1; ring
  have hout : ∀ t, t ≤ p ∨ q ≤ t → (t - p) * (q - t) ≤ 0 := fun t ht => by
    rcases ht with ht | ht <;> nlinarith
  have hχc : Continuous fun t : ℝ => max 0 ((t - p) * (q - t)) ^ 2 := by fun_prop
  have hχ'c : Continuous fun t : ℝ => 2 * max 0 ((t - p) * (q - t)) * (p + q - 2 * t) := by
    fun_prop
  have hRegular (a c : ℝ) (_ : a < p) (_ : q < c) :
      IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => max 0 ((t - p) * (q - t)) ^ 2) a c := by
    have hLeft : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => max 0 ((t - p) * (q - t)) ^ 2) a p :=
      (isPiecewiseContMDiffOn_const (0 : ℝ)).congr fun t ht => by
        simp [max_eq_left (hout t (Or.inl ht.2))]
    have hCore : ContDiff ℝ 1 (fun t => ((t - p) * (q - t)) ^ 2) := by fun_prop
    have hMiddle : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => max 0 ((t - p) * (q - t)) ^ 2) p q :=
      hCore.contMDiff.contMDiffOn.isPiecewiseContMDiffOn.congr fun t ht => by
        rw [max_eq_right (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]
    have hRight : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => max 0 ((t - p) * (q - t)) ^ 2) q c :=
      (isPiecewiseContMDiffOn_const (0 : ℝ)).congr fun t ht => by
        simp [max_eq_left (hout t (Or.inr ht.1))]
    exact (hLeft.union hMiddle).union hRight
  refine ⟨fun t => max 0 ((t - p) * (q - t)) ^ 2,
    fun t => 2 * max 0 ((t - p) * (q - t)) * (p + q - 2 * t), hχc, hχ'c,
    fun t ht => by simp [max_eq_left (hout t ht)], fun t ht => ?_, fun a c hap hqc => ?_, hRegular⟩
  · have : 0 < (t - p) * (q - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
    simp only [max_eq_right this.le]; positivity
  refine ⟨hχc.continuousOn, by simp [max_eq_left (hout a (Or.inl hap.le))],
    by simp [max_eq_left (hout c (Or.inr hqc.le))], ⟨{p, q}, fun t _ htB => ⟨?_, hχ'c.continuousAt⟩⟩,
    ?_⟩
  · have hne : (t - p) * (q - t) ≠ 0 := by
      intro h
      rcases mul_eq_zero.1 h with h | h
      · exact htB (by simp [show t = p by linarith])
      · exact htB (by simp [show t = q by linarith])
    beta_reduce
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun s => max 0 ((s - p) * (q - s)) ^ 2) =ᶠ[𝓝 t] fun _ => 0 :=
        ((hg t).continuousAt.eventually (gt_mem_nhds hneg)).mono fun s hs => by
          simp [max_eq_left hs.le]
      rw [show 2 * max 0 ((t - p) * (q - t)) * (p + q - 2 * t) = 0 by
        simp [max_eq_left hneg.le] ]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun s => max 0 ((s - p) * (q - s)) ^ 2) =ᶠ[𝓝 t]
          fun s => ((s - p) * (q - s)) ^ 2 :=
        ((hg t).continuousAt.eventually (lt_mem_nhds hpos)).mono fun s hs => by
          simp [max_eq_right hs.le]
      rw [max_eq_right hpos.le]
      exact (((hg t).pow 2).congr_of_eventuallyEq hev).congr_deriv (by norm_num)
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a c) hχ'c.continuousOn
    exact ⟨M, fun t ht => by simpa [Real.norm_eq_abs] using hM t ht⟩

/-- A `C¹` bump `χ = (max 0 ((t - p)(q - t)))²`, positive exactly on `(p, q)`. -/
theorem jacobi_bump_exists {p q : ℝ} (hpq : p < q) :
    ∃ χ χ' : ℝ → ℝ, Continuous χ ∧ Continuous χ' ∧ (∀ t, t ≤ p ∨ q ≤ t → χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ∈ Ioo p q, 0 < χ t) ∧
      ∀ a c, a < p → q < c → JacobiAdmissibleVariation a c χ χ' := by
  obtain ⟨χ, χ', hχc, hχ'c, hZero, hPos, hAdmissible, -⟩ := jacobi_bump_exists_closed_pieces hpq
  exact ⟨χ, χ', hχc, hχ'c, hZero, hPos, hAdmissible⟩

private theorem jacobi_trapezoid_exists_closed_pieces {p q L : ℝ} (hpq : p < q) (hL : 0 < L) :
    ∃ f f' : ℝ → ℝ, JacobiAdmissibleVariation (p - L) (q + L) f f' ∧
      (∀ t ∈ Icc p q, f t = 1 ∧ f' t = 0) ∧ (∀ t, |f' t| ≤ 1 / L) ∧
      IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f (p - L) (q + L) := by
  set f : ℝ → ℝ := fun t => min (min 1 ((t - (p - L)) / L)) ((q + L - t) / L) with hf
  set f' : ℝ → ℝ := fun t => if t < p then 1 / L else if t ≤ q then 0 else -(1 / L) with hf'
  have hup : ∀ s, s < p → f s = (s - (p - L)) / L := fun s hs => by
    simp only [hf]
    rw [min_eq_right ((div_le_one hL).2 (by linarith)),
      min_eq_left ((div_le_div_iff_of_pos_right hL).2 (by linarith))]
  have hmid : ∀ s, p ≤ s → s ≤ q → f s = 1 := fun s h1 h2 => by
    simp only [hf]
    rw [min_eq_left ((one_le_div hL).2 (by linarith)), min_eq_left ((one_le_div hL).2 (by linarith))]
  have hdown : ∀ s, q < s → f s = (q + L - s) / L := fun s hs => by
    simp only [hf]
    exact min_eq_right (le_min ((div_le_one hL).2 (by linarith))
      ((div_le_div_iff_of_pos_right hL).2 (by linarith)))
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hRegular : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f (p - L) (q + L) := by
    have hUp : ContDiff ℝ 1 (fun t => (t - (p - L)) / L) := by fun_prop
    have hDown : ContDiff ℝ 1 (fun t => (q + L - t) / L) := by fun_prop
    have hLeft : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f (p - L) p :=
      hUp.contMDiff.contMDiffOn.isPiecewiseContMDiffOn.congr fun t ht => by
        rcases ht.2.eq_or_lt with he | he
        · subst t
          rw [hmid p le_rfl hpq.le]
          change (p - (p - L)) / L = 1
          rw [show p - (p - L) = L by ring, div_self hL.ne']
        · exact (hup t he).symm
    have hMiddle : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f p q :=
      (isPiecewiseContMDiffOn_const (1 : ℝ)).congr fun t ht => (hmid t ht.1 ht.2).symm
    have hRight : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f q (q + L) :=
      hDown.contMDiff.contMDiffOn.isPiecewiseContMDiffOn.congr fun t ht => by
        rcases ht.1.eq_or_lt with he | he
        · subst t
          rw [hmid q hpq.le le_rfl]
          change (q + L - q) / L = 1
          rw [show q + L - q = L by ring, div_self hL.ne']
        · exact (hdown t he).symm
    exact (hLeft.union hMiddle).union hRight
  refine ⟨f, f', ⟨hfc.continuousOn, ?_, ?_, ⟨{p, q}, fun t _ htB => ?_⟩, 1 / L, fun t _ => ?_⟩,
    fun t ht => ⟨hmid t ht.1 ht.2, by simp [hf', not_lt.2 ht.1, ht.2]⟩, fun t => ?_, hRegular⟩
  · rw [hup _ (by linarith)]; simp
  · rw [hdown _ (by linarith)]; simp
  · have htp : t ≠ p := fun h => htB (by simp [h])
    have htq : t ≠ q := fun h => htB (by simp [h])
    rcases lt_or_gt_of_ne htp with h1 | h1
    · have hev : f =ᶠ[𝓝 t] fun s => (s - (p - L)) / L :=
        eventually_of_mem (isOpen_Iio.mem_nhds h1) fun s hs => hup s hs
      have hev' : f' =ᶠ[𝓝 t] fun _ => 1 / L :=
        eventually_of_mem (isOpen_Iio.mem_nhds h1) fun s (hs : s < p) => by simp [hf', hs]
      refine ⟨?_, continuousAt_const.congr hev'.symm⟩
      rw [show f' t = 1 / L by simp [hf', h1] ]
      exact (((hasDerivAt_id' t).sub_const (p - L)).div_const L).congr_of_eventuallyEq hev
    rcases lt_or_gt_of_ne htq with h2 | h2
    · have hev : f =ᶠ[𝓝 t] fun _ => 1 :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s hs => hmid s hs.1.le hs.2.le
      have hev' : f' =ᶠ[𝓝 t] fun _ => 0 :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s (hs : s ∈ Ioo p q) => by
          simp [hf', not_lt.2 hs.1.le, hs.2.le]
      refine ⟨?_, continuousAt_const.congr hev'.symm⟩
      rw [show f' t = 0 by simp [hf', not_lt.2 h1.le, h2.le] ]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 t] fun s => (q + L - s) / L :=
        eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun s hs => hdown s hs
      have hev' : f' =ᶠ[𝓝 t] fun _ => -(1 / L) :=
        eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun s (hs : q < s) => by
          simp [hf', not_lt.2 (hpq.trans hs).le, not_le.2 hs]
      refine ⟨?_, continuousAt_const.congr hev'.symm⟩
      rw [show f' t = -(1 / L) by simp [hf', not_lt.2 (hpq.trans h2).le, not_le.2 h2] ]
      exact (((hasDerivAt_const t (q + L)).sub (hasDerivAt_id' t)).div_const L
        |>.congr_deriv (by ring)).congr_of_eventuallyEq hev
  all_goals
    simp only [hf']
    split_ifs <;> simp [abs_of_pos hL, hL.le]

/-- A trapezoid on `[p - L, q + L]`: ramps of slope `±1/L`, equal to `1` on `[p, q]`. -/
theorem jacobi_trapezoid_exists {p q L : ℝ} (hpq : p < q) (hL : 0 < L) :
    ∃ f f' : ℝ → ℝ, JacobiAdmissibleVariation (p - L) (q + L) f f' ∧
      (∀ t ∈ Icc p q, f t = 1 ∧ f' t = 0) ∧ ∀ t, |f' t| ≤ 1 / L := by
  obtain ⟨f, f', hAdmissible, hCore, hSlope, -⟩ := jacobi_trapezoid_exists_closed_pieces hpq hL
  exact ⟨f, f', hAdmissible, hCore, hSlope⟩

private theorem jacobi_closed_pieces_linear {a c α β : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 f a c)
    (hg : IsPiecewiseContMDiffOn 𝓘(ℝ) 1 g a c) :
    IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => α * f t + β * g t) a c := by
  obtain ⟨hfc, F, hF⟩ := hf
  obtain ⟨hgc, G, hG⟩ := hg
  refine ⟨(continuousOn_const.mul hfc).add (continuousOn_const.mul hgc),
    F ∪ G, fun u v hu hv hBreak => ?_⟩
  have hf := hF u v hu hv fun t ht => hBreak t (Finset.mem_union_left G ht)
  have hg := hG u v hu hv fun t ht => hBreak t (Finset.mem_union_right F ht)
  exact ((contDiffOn_const.mul hf.contDiffOn).add (contDiffOn_const.mul hg.contDiffOn)).contMDiffOn

/-- The explicit trapezoid-plus-bump trial fields have closed-piece `C¹` coordinates.
The focusing estimate is the original GR-45 argument by Claude Opus 5.5 medium.
The closed-piece regularity is supplied by GPT-6.2 Sol medium for use in GR-14. -/
theorem vec_indexForm_neg_of_generic_closed_pieces {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    (hSymm : ∀ t, (K t)ᵀ = K t) (hConvergence : ∀ t, 0 ≤ trace (K t))
    (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => η t i) a c) ∧
      vecIndexForm K a c η η' < 0 := by
  obtain ⟨t₀, hK₀⟩ := hGeneric
  set S := K t₀ with hSdef
  set g : ℝ → ℝ := fun t => trace (K t * S) + trace (Sᵀ * K t) with hg
  have hgc : Continuous g :=
    ((hK.matrix_mul continuous_const).matrix_trace).add
      ((continuous_const.matrix_mul hK).matrix_trace)
  have hg₀ : 0 < g t₀ := by
    have h := vec_trace_transpose_mul_self_pos hK₀
    have hS : Sᵀ = S := hSymm t₀
    simp only [hg, ← hSdef]
    rw [hS] at h ⊢
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hgc.continuousAt.eventually (lt_mem_nhds hg₀))
  obtain ⟨p, q, hpq, hgpos⟩ : ∃ p q, p < q ∧ ∀ t ∈ Ioo p q, 0 < g t :=
    ⟨t₀ - δ / 2, t₀ + δ / 2, by linarith, fun t ht => hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])⟩
  obtain ⟨χ, χ', hχc, hχ'c, hχ0, hχpos, hχadm, hχregular⟩ := jacobi_bump_exists_closed_pieces hpq
  -- the second-order data `A`, `C` depend only on the bump and the tidal tensor
  set A := ∫ t in p..q, χ t * g t with hA
  set C := ∫ t in p..q, (χ' t ^ 2 * trace (Sᵀ * S) - χ t ^ 2 * trace (Sᵀ * K t * S)) with hC
  have hAc : Continuous fun t => χ t * g t := hχc.mul hgc
  have hCc : Continuous fun t => χ' t ^ 2 * trace (Sᵀ * S) - χ t ^ 2 * trace (Sᵀ * K t * S) :=
    (hχ'c.pow 2).mul continuous_const |>.sub ((hχc.pow 2).mul
      ((continuous_const.matrix_mul hK).matrix_mul continuous_const).matrix_trace)
  have hApos : 0 < A := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hAc.intervalIntegrable _ _) (fun t ht => mul_pos (hχpos t ht) (hgpos t ht)) hpq
  set s := A / (2 * (|C| + 1)) with hs
  have hspos : 0 < s := by positivity
  have hsC : s * |C| ≤ A / 2 := by
    rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg C]
  have hmid : s ^ 2 * C - s * A ≤ -(s * A / 2) := by
    nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left hsC hspos.le]
  set β := s * A / 2 with hβ
  have hβpos : 0 < β := by positivity
  set L := (2 * m + 1) / β with hLdef
  have hL : 0 < L := by positivity
  obtain ⟨f, f', hfAdm, hf1, hf', hfregular⟩ := jacobi_trapezoid_exists_closed_pieces hpq hL
  -- trial fields: the columns of `Y = f I + s χ S`
  set η : Fin m → ℝ → Fin m → ℝ := fun i t j => (f t • (1 : Matrix (Fin m) (Fin m) ℝ) +
    (s * χ t) • S) j i with hη
  set η' : Fin m → ℝ → Fin m → ℝ := fun i t j => (f' t • (1 : Matrix (Fin m) (Fin m) ℝ) +
    (s * χ' t) • S) j i with hη'
  have hadm : ∀ i, VecAdmissibleVariation (p - L) (q + L) (η i) (η' i) := fun i j => by
    have h := jacobiAdmissible_linear (α := (1 : Matrix (Fin m) (Fin m) ℝ) j i)
      (β := s * S j i) hfAdm (hχadm _ _ (by linarith) (by linarith))
    have e1 : (fun t => η i t j) = fun t => (1 : Matrix (Fin m) (Fin m) ℝ) j i * f t +
        s * S j i * χ t := by
      funext t; simp only [hη, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have e2 : (fun t => η' i t j) = fun t => (1 : Matrix (Fin m) (Fin m) ℝ) j i * f' t +
        s * S j i * χ' t := by
      funext t; simp only [hη', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e1, e2]; exact h
  have hηregular (i j : Fin m) :
      IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t => η i t j) (p - L) (q + L) := by
    have h := jacobi_closed_pieces_linear
      (α := (1 : Matrix (Fin m) (Fin m) ℝ) j i) (β := s * S j i) hfregular
      (hχregular _ _ (by linarith) (by linarith))
    refine h.congr fun t _ => ?_
    simp only [hη, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hac : p - L < q + L := by linarith
  have hint := fun i => vecAdmissible_integrand_intervalIntegrable hK hac (hadm i)
  -- the frame sum of the index-form integrands, in closed form
  set Ψ : ℝ → ℝ := fun t =>
    (f' t ^ 2 * m + 2 * f' t * (s * χ' t) * trace S + (s * χ' t) ^ 2 * trace (Sᵀ * S)) -
      (f t ^ 2 * trace (K t) + f t * (s * χ t) * g t + (s * χ t) ^ 2 * trace (Sᵀ * K t * S))
    with hΨ
  have hΨeq : ∀ t, ∑ i, (η' i t ⬝ᵥ η' i t - (K t *ᵥ η i t) ⬝ᵥ η i t) = Ψ t := fun t => by
    have := vec_sum_columns (K t) (f t • (1 : Matrix (Fin m) (Fin m) ℝ) + (s * χ t) • S)
      (f' t • 1 + (s * χ' t) • S)
    rw [vec_trace_sq, vec_trace_quadratic] at this
    exact this
  have hsum : ∑ i, vecIndexForm K (p - L) (q + L) (η i) (η' i) =
      ∫ t in (p - L)..(q + L), Ψ t := by
    unfold vecIndexForm
    rw [← intervalIntegral.integral_finsetSum fun i _ => hint i]
    congr 1; funext t; exact hΨeq t
  have hΨint : IntervalIntegrable Ψ volume (p - L) (q + L) := by
    have := IntervalIntegrable.sum Finset.univ fun i _ => hint i
    convert this using 1
    funext t
    rw [Finset.sum_apply, hΨeq t]
  have hsub : ∀ x y, p - L ≤ x → x ≤ y → y ≤ q + L → [[x, y]] ⊆ [[p - L, q + L]] :=
    fun x y h1 h2 h3 => by
      rw [uIcc_of_le h2, uIcc_of_le hac.le]; exact Icc_subset_Icc h1 h3
  -- outer pieces: `Ψ ≤ m / L²`
  have hout : ∀ t, t ≤ p ∨ q ≤ t → Ψ t ≤ (1 / L) ^ 2 * m := fun t ht => by
    have h2 : f' t ^ 2 ≤ (1 / L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf' t) 2
    simp only [hΨ, (hχ0 t ht).1, (hχ0 t ht).2, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
      mul_nonneg (sq_nonneg (f t)) (hConvergence t)]
  have hI1 : ∫ t in (p - L)..p, Ψ t ≤ L * ((1 / L) ^ 2 * m) := by
    have := intervalIntegral.integral_mono_on (by linarith : p - L ≤ p)
      (hΨint.mono_set (hsub _ _ le_rfl (by linarith) (by linarith))) intervalIntegrable_const
      fun t ht => hout t (Or.inl ht.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at this
  have hI3 : ∫ t in q..(q + L), Ψ t ≤ L * ((1 / L) ^ 2 * m) := by
    have := intervalIntegral.integral_mono_on (by linarith : q ≤ q + L)
      (hΨint.mono_set (hsub _ _ (by linarith) (by linarith) le_rfl)) intervalIntegrable_const
      fun t ht => hout t (Or.inr ht.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
  -- middle piece: `Ψ ≤ s² R - s χ g` with `∫ R = C`, `∫ χ g = A`
  have hI2 : ∫ t in p..q, Ψ t ≤ s ^ 2 * C - s * A := by
    have hle := intervalIntegral.integral_mono_on hpq.le
      (hΨint.mono_set (hsub _ _ (by linarith) hpq.le (by linarith)))
      (((hCc.intervalIntegrable p q).const_mul (s ^ 2)).sub
        ((hAc.intervalIntegrable p q).const_mul s))
      (fun t ht => show Ψ t ≤ s ^ 2 * (χ' t ^ 2 * trace (Sᵀ * S) -
          χ t ^ 2 * trace (Sᵀ * K t * S)) - s * (χ t * g t) by
        simp only [hΨ, (hf1 t ht).1, (hf1 t ht).2]
        nlinarith [hConvergence t])
    rw [intervalIntegral.integral_sub ((hCc.intervalIntegrable p q).const_mul (s ^ 2))
      ((hAc.intervalIntegrable p q).const_mul s), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hle
    exact hle
  have hsplit : ∫ t in (p - L)..(q + L), Ψ t =
      (∫ t in (p - L)..p, Ψ t) + (∫ t in p..q, Ψ t) + ∫ t in q..(q + L), Ψ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hΨint.mono_set (hsub _ _ le_rfl (by linarith) (by linarith)))
        (hΨint.mono_set (hsub _ _ (by linarith) hpq.le (by linarith))),
      intervalIntegral.integral_add_adjacent_intervals
        (hΨint.mono_set (hsub _ _ le_rfl (by linarith) (by linarith)))
        (hΨint.mono_set (hsub _ _ (by linarith) (by linarith) le_rfl))]
  have hLm : L * ((1 / L) ^ 2 * m) = m / L := by field_simp
  have hmL : 2 * (m / L) < β := by
    rw [← mul_div_assoc, div_lt_iff₀ hL, hLdef, mul_div_assoc', mul_div_cancel_left₀ _ hβpos.ne']
    linarith
  have htotal : ∑ i, vecIndexForm K (p - L) (q + L) (η i) (η' i) < ∑ _i : Fin m, (0 : ℝ) := by
    rw [hsum, hsplit, Finset.sum_const_zero]
    linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt htotal
  exact ⟨p - L, q + L, hac, η i, η' i, hadm i, hηregular i, hi⟩

/-- Focusing with `m` transverse directions (convergence `tr K ≥ 0` and the generic condition
`K(t₀) ≠ 0`): some segment carries an admissible vector variation with negative index form. -/
theorem vec_indexForm_neg_of_generic {K : ℝ → Matrix (Fin m) (Fin m) ℝ} (hK : Continuous K)
    (hSymm : ∀ t, (K t)ᵀ = K t) (hConvergence : ∀ t, 0 ≤ trace (K t))
    (hGeneric : ∃ t₀, K t₀ ≠ 0) :
    ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin m → ℝ, VecAdmissibleVariation a c η η' ∧
      vecIndexForm K a c η η' < 0 := by
  obtain ⟨a, c, hac, η, η', hAdmissible, -, hNegative⟩ :=
    vec_indexForm_neg_of_generic_closed_pieces hK hSymm hConvergence hGeneric
  exact ⟨a, c, hac, η, η', hAdmissible, hNegative⟩

/-- Hawking–Penrose incompleteness from a compact time level with `m = n - 1` transverse
directions (dimension-`n` form of GR-45.9): continuity and symmetry of the tidal tensor,
the convergence condition `tr K ≥ 0` and the generic condition `K ≠ 0` somewhere along complete
geodesics, and local maximality of proper time of every segment of a complete maximizing geodesic
in the quadratic Fermi model, with the causal-line extraction `hLine` as the remaining input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_transverse {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (tidal : G → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (tidal g))
    (hSymmetric : ∀ g, complete g → ∀ t, (tidal g t)ᵀ = tidal g t)
    (hConvergence : ∀ g, complete g → ∀ t, 0 ≤ trace (tidal g t))
    (hGeneric : ∀ g, complete g → ∃ t, tidal g t ≠ 0)
    (hMaximal : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → VecProperTimeLocalMax (tidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g :=
  hawking_penrose_incomplete_of_compact_time_level hTime axis hAxis hCoordinate hOrdered hCompact
    complete (fun g => complete g ∧ ∃ a c, a < c ∧ ∃ η η' : ℝ → Fin m → ℝ,
      VecAdmissibleVariation a c η η' ∧ vecIndexForm (tidal g) a c η η' < 0) maximizing hLine
    (fun g hComplete => ⟨hComplete, vec_indexForm_neg_of_generic (hContinuous g hComplete)
      (hSymmetric g hComplete) (hConvergence g hComplete) (hGeneric g hComplete)⟩)
    (fun g ⟨hComplete, a, c, hac, η, η', hAdm, hNeg⟩ hMax =>
      absurd (vecIndexFormNonneg_of_properTimeLocalMax (hContinuous g hComplete) hac
        (hMaximal g hComplete hMax a c hac) η η' hAdm) (not_le.2 hNeg))

end Coelestis.GeneralRelativity
