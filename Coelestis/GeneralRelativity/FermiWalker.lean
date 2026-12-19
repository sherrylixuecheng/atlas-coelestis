import Lightlike.Spacetime.RiemannSymmetry

/-!
# GR-24 · Fermi–Walker transport and Fermi normal coordinates along a timelike curve

An observer moving on a timelike worldline `γ` with velocity `u` (`g(u, u) = -1`, signature
`(-,+,…,+)`) and acceleration `a = D_τ u` carries a non-rotating frame by **Fermi–Walker transport**
`D_τ V = g(a, V) u − g(u, V) a`. The transport preserves inner products and carries `u` into
itself. **Fermi normal coordinates** `(τ, x^i)` are built from such a tetrad: the worldline is the
time axis, the tetrad is the coordinate basis on it and the straight spatial lines `s ↦ (τ, s ξ)`
are geodesics. On the worldline the metric is Minkowski, its first derivatives are fixed by the
acceleration and the rotation of the triad, and its spatial second derivatives by the Riemann
tensor (Manasse–Misner):
`g_{00} = -(1 + a·x)² − R_{0k0l} x^k x^l`, `g_{0i} = -(2/3) R_{0kil} x^k x^l`,
`g_{ij} = δ_{ij} − (1/3) R_{ikjl} x^k x^l`, up to cubic order.

**Setting (one coordinate chart).** An open set `U ⊆ ℝⁿ` with a coordinate metric `g`
(`Lightlike.IsCoordMetric g U`: smooth, symmetric and invertible on `U`), Lightlike's
`christoffel`, `riemann` and `riemannLower` (Carroll's conventions, `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`)
and `eta n = diag(-1, 1, …, 1)`. A curve is a map `γ : ℝ → ℝⁿ` on an open connected parameter set
`I` with values in `U`; `(D_τ V)^k = dV^k/dτ + Γ^k_{ij}(γ) u^i V^j` (`worldlineCovD`).
`fermiWalkerOp` is the operator above; it presupposes the normalisation `g(u, u) = -1`, which is
a hypothesis wherever it is used.

The Fermi chart (`IsFermiChart g U I Ω τ₀`) is characterised by: the worldline is
`τ ↦ (τ, 0, …, 0)`, `τ ∈ I`; the coordinate vectors along it satisfy `D_τ ∂_j = F(∂_j) + Ω ∂_j`
with a rotation `Ω(τ)` that is antisymmetric for `g` and kills `u = ∂_0` (`Ω = 0`: Fermi–Walker
tetrad); they are orthonormal at one instant `τ₀`; and for every spatial `ξ` (`ξ⁰ = 0`) the line
`s ↦ (τ, s ξ)` satisfies the geodesic equation `Γ^μ_{ij} ξ^i ξ^j = 0` for `s` near `0`.

**Results.**
* `fermiWalker_preserves_metricInner` (GR-24.1): Fermi–Walker transported `V`, `W` have constant
  `g(V, W)` (no normalisation needed: `F` is `g`-antisymmetric, `fermiWalkerOp_antisymm`; metric
  compatibility along the curve is `hasDerivAt_metricInner`; the version with a rotation is
  `metricInner_const_of_rotatingTransport`).
* `metricInner_accel_velocity` (GR-24.2): `g(a, u) = 0` when `g(u, u) = -1`.
* `velocity_isFermiWalkerTransported` (GR-24.3): `u` itself is Fermi–Walker transported.
* `fermiWalker_unique` (GR-24.4): along a `C²` curve, Fermi–Walker transport is a linear ODE
  with locally Lipschitz coefficients, so two transported fields that agree once agree on `I`.
* `fermiWalker_eq_velocity` (GR-24.5): the transport of `u(τ₀)` is `u(τ)`: the tangent stays
  tangent.
* `IsFermiChart.metric_eq_eta` (GR-24.6): `g = η` on the whole worldline.
* `IsFermiChart.metric_firstDeriv` (GR-24.7): on the worldline `∂_0 g_{μν} = 0`,
  `∂_k g_{00} = -2 a_k`, `∂_k g_{0j} = Ω_{jk}`, `∂_k g_{ij} = 0` (spatial `i, j, k`).
* `IsFermiChart.metric_secondDeriv` (GR-24.8): for a Fermi–Walker tetrad (`Ω = 0`) and spatial
  `i, j, k, l`, `∂_k∂_l g_{00} = -2 a_k a_l − 2 R_{0k0l}`,
  `∂_k∂_l g_{0i} = -(2/3)(R_{0kil} + R_{0lik})`, `∂_k∂_l g_{ij} = -(1/3)(R_{ikjl} + R_{iljk})`.

**Proof sketch.** Metric compatibility `∂_m g_{ij} = Γ_{imj} + Γ_{jmi}` gives
`d/dτ g(V, W) = g(DV, W) + g(V, DW)`, which vanishes for `g`-antisymmetric transport. The
tangent satisfies `F(u) = g(a, u) u − g(u, u) a = a = D_τ u`. Uniqueness: the transport is
`dV/dτ = M(τ) V` with continuous `M` (`C²` curve), so Mathlib's ODE uniqueness gives local
agreement and connectedness of `I` spreads it. In the Fermi chart, `g = η` on the axis follows
from the orthonormality at `τ₀` and preservation; the geodesic lines give `Γ^μ_{ij} = 0` and,
differentiating in `s` and polarising the cubic form, `∂_{(k}Γ^μ_{ij)} = 0`, hence
`∂_k Γ^μ_{ij} = -(R^μ_{ijk} + R^μ_{jik})/3`; the tetrad law fixes `Γ^μ_{0j}`, and
`R^μ_{lk0}` gives `∂_k Γ^μ_{0l}`. Second derivatives of `g` follow by differentiating metric
compatibility once more and using the symmetries of `R_{ρσμν}` (Lightlike).

**Not covered.** Everything is in one chart: no manifold-level transport or chart independence.
Existence of Fermi–Walker transport (a linear ODE) and of Fermi normal coordinates (via the
exponential map along the worldline) is not proved: the chart is characterised by hypotheses.
Mixed time–space second derivatives `∂_0∂_k g`, second derivatives with a rotating triad, and
terms of cubic and higher order are not treated. Signature enters only through `g(u, u) = -1`
and `g = η` on the worldline.
-/

/-!
# Fermi–Walker transport in a coordinate chart (GR-24)

For a smooth symmetric invertible coordinate metric, the Levi-Civita formula gives a
metric-compatible derivative along a curve. With `g(u,u) = -1`, the operator
`F(v) = g(a,v)u - g(u,v)a` is metric-antisymmetric. Thus two differentiable fields
obeying `Dₜ V = F(V)` have constant inner product on an open connected parameter interval.
For a twice differentiable unit curve, metric compatibility also gives `g(a,u) = 0`,
so its velocity obeys the transport equation. The proofs use coordinate derivatives and
the Christoffel formula. The Lorentzian interpretation takes signature `(-,+,…)`.
For a supplied Fermi chart, the metric on the axis and its first derivatives are also
determined from tetrad transport and spatial coordinate geodesics. The chart construction
and the second-order metric expansion are outside this file.
-/

open Lightlike Filter Topology Set
open scoped ContDiff Matrix

noncomputable section

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

/-- Metric inner product `g_x(v, w) = g_{ij}(x) v^i w^j` at a chart point `x`. -/
def metricInner (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, g x i j * v i * w j

/-- Coordinate velocity `u^k(t) = dγ^k/dt` of a curve in the chart. -/
def worldlineVelocity (γ : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun k => deriv (fun τ => γ τ k) t

/-- Covariant derivative along a curve: `(D_t V)^k = dV^k/dt + Γ^k_{ij}(γ) u^i V^j`. -/
def worldlineCovD (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ V : ℝ → Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun k => deriv (fun τ => V τ k) t +
    ∑ i, ∑ j, christoffel g k i j (γ t) * worldlineVelocity γ t i * V t j

/-- Covariant acceleration `a = D_t u` of a curve. -/
def worldlineAccel (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  worldlineCovD g γ (worldlineVelocity γ) t

/-- Fermi–Walker operator for a curve with `g(u, u) = -1` (signature `(-,+,…,+)`):
`F(v) = g(a, v) u − g(u, v) a`. -/
def fermiWalkerOp (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Fin n → ℝ) (t : ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  metricInner g (γ t) (worldlineAccel g γ t) v • worldlineVelocity γ t -
    metricInner g (γ t) (worldlineVelocity γ t) v • worldlineAccel g γ t

/-- `V` is Fermi–Walker transported along `γ` on `I`: `D_t V = g(a, V) u − g(u, V) a`. -/
def IsFermiWalkerTransported (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ V : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, worldlineCovD g γ V t = fermiWalkerOp g γ t (V t)

/-! ## Algebra of the metric inner product -/

section Algebra

variable {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

private lemma metricInner_sub_smul_left (c d : ℝ) (v w z : Fin n → ℝ) :
    metricInner g x (c • v - d • w) z = c * metricInner g x v z - d * metricInner g x w z := by
  simp only [metricInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma metricInner_sub_smul_right (c d : ℝ) (v w z : Fin n → ℝ) :
    metricInner g x z (c • v - d • w) = c * metricInner g x z v - d * metricInner g x z w := by
  simp only [metricInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma metricInner_add_left (v w z : Fin n → ℝ) :
    metricInner g x (v + w) z = metricInner g x v z + metricInner g x w z := by
  simp only [metricInner, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma metricInner_add_right (v w z : Fin n → ℝ) :
    metricInner g x z (v + w) = metricInner g x z v + metricInner g x z w := by
  simp only [metricInner, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma metricInner_comm (hsymm : (g x)ᵀ = g x) (v w : Fin n → ℝ) :
    metricInner g x v w = metricInner g x w v := by
  simp only [metricInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.transpose_apply (g x) i j, hsymm]
  ring

end Algebra

/-- The Fermi–Walker operator is antisymmetric for the metric:
`g(F v, w) + g(v, F w) = 0`. -/
theorem fermiWalkerOp_antisymm {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ → Fin n → ℝ} {t : ℝ} (hsymm : (g (γ t))ᵀ = g (γ t)) (v w : Fin n → ℝ) :
    metricInner g (γ t) (fermiWalkerOp g γ t v) w +
      metricInner g (γ t) v (fermiWalkerOp g γ t w) = 0 := by
  simp only [fermiWalkerOp, metricInner_sub_smul_left, metricInner_sub_smul_right]
  rw [metricInner_comm hsymm v (worldlineVelocity γ t),
    metricInner_comm hsymm v (worldlineAccel g γ t),
    metricInner_comm hsymm (worldlineVelocity γ t) w,
    metricInner_comm hsymm (worldlineAccel g γ t) w]
  ring

/-! ## Metric compatibility along a curve -/

private lemma fderiv_apply_eq_sum_pd' (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ m, v m * pd m f x := by
  conv_lhs => rw [show v = ∑ m, v m • (Pi.single m (1 : ℝ) : Fin n → ℝ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul, pd]

/-- Chain rule along a curve: `d/dt f(γ t) = u^m ∂_m f`. -/
lemma hasDerivAt_comp_worldline {f : (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hCurve : ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t) :
    HasDerivAt (fun τ => f (γ τ)) (∑ m, worldlineVelocity γ t m * pd m f (γ t)) t := by
  have hc : HasDerivAt γ (worldlineVelocity γ t) t :=
    hasDerivAt_pi.2 fun m => (hCurve m).hasDerivAt
  have := hf.hasFDerivAt.comp_hasDerivAt t hc
  rw [fderiv_apply_eq_sum_pd'] at this
  exact this

private lemma sum3_rot' (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum3_rev (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [sum3_rot', sum3_rot']
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum4_swap14 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => by rw [sum3_rot', sum3_rot']
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun d _ => sum3_rot' (fun a b c => f a b c d)

/-- **Metric compatibility along a curve**: `d/dt g(V, W) = g(D_t V, W) + g(V, D_t W)`. -/
theorem hasDerivAt_metricInner {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {t : ℝ} (hInChart : γ t ∈ U)
    (hCurve : ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hV : ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hW : ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t) :
    HasDerivAt (fun τ => metricInner g (γ τ) (V τ) (W τ))
      (metricInner g (γ t) (worldlineCovD g γ V t) (W t) +
        metricInner g (γ t) (V t) (worldlineCovD g γ W t)) t := by
  have hgd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (γ t) := fun i j =>
    differentiableAt_of_contDiffOn (hg.smooth i j) hg.isOpen hInChart
  have hD : HasDerivAt (fun τ => metricInner g (γ τ) (V τ) (W τ))
      (∑ i, ∑ j, (((∑ m, worldlineVelocity γ t m * pd m (fun y => g y i j) (γ t)) * V t i +
          g (γ t) i j * deriv (fun τ => V τ i) t) * W t j +
        g (γ t) i j * V t i * deriv (fun τ => W τ j) t)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hasDerivAt_comp_worldline (hgd i j) hCurve).fun_mul (hV i).hasDerivAt).fun_mul
        (hW j).hasDerivAt
  convert hD using 1
  set x := γ t with hx
  set u := worldlineVelocity γ t with hu
  have hsym : ∀ i j, g x i j = g x j i := fun i j => by
    rw [← Matrix.transpose_apply (g x) j i, hg.symm x hInChart]
  have hcompat : ∀ m i j, pd m (fun y => g y i j) x =
      ∑ l, g x i l * christoffel g l m j x + ∑ l, g x j l * christoffel g l m i x := by
    intro m i j
    rw [hg.pd_eq_christoffelFirst hInChart, hg.lower_christoffel hInChart,
      hg.lower_christoffel hInChart]
  simp only [hcompat]
  -- split both sides into four sums
  have eR : (∑ i, ∑ j, (((∑ m, u m * (∑ l, g x i l * christoffel g l m j x +
          ∑ l, g x j l * christoffel g l m i x)) * V t i +
          g x i j * deriv (fun τ => V τ i) t) * W t j +
        g x i j * V t i * deriv (fun τ => W τ j) t)) =
      ∑ i, ∑ j, g x i j * deriv (fun τ => V τ i) t * W t j +
      ∑ i, ∑ j, g x i j * V t i * deriv (fun τ => W τ j) t +
      ∑ i, ∑ j, ∑ m, ∑ l, g x i l * christoffel g l m j x * u m * V t i * W t j +
      ∑ i, ∑ j, ∑ m, ∑ l, g x j l * christoffel g l m i x * u m * V t i * W t j := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    have e1 : ∑ m, ∑ l, u m * (g x i l * christoffel g l m j x) * V t i * W t j =
        ∑ m, ∑ l, g x i l * christoffel g l m j x * u m * V t i * W t j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ m, ∑ l, u m * (g x j l * christoffel g l m i x) * V t i * W t j =
        ∑ m, ∑ l, g x j l * christoffel g l m i x * u m * V t i * W t j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    ring
  have eL : metricInner g x (worldlineCovD g γ V t) (W t) +
      metricInner g x (V t) (worldlineCovD g γ W t) =
      ∑ i, ∑ j, g x i j * deriv (fun τ => V τ i) t * W t j +
      ∑ i, ∑ j, g x i j * V t i * deriv (fun τ => W τ j) t +
      ∑ i, ∑ j, ∑ m, ∑ l, g x i l * christoffel g l m j x * u m * V t i * W t j +
      ∑ i, ∑ j, ∑ m, ∑ l, g x j l * christoffel g l m i x * u m * V t i * W t j := by
    have hA : metricInner g x (worldlineCovD g γ V t) (W t) =
        ∑ i, ∑ j, g x i j * deriv (fun τ => V τ i) t * W t j +
        ∑ l, ∑ j, ∑ m, ∑ i, g x l j * christoffel g l m i x * u m * V t i * W t j := by
      simp only [metricInner, worldlineCovD, mul_add, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum,
        Finset.sum_mul, ← hx, ← hu]
      refine congrArg (_ + ·) ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hB : metricInner g x (V t) (worldlineCovD g γ W t) =
        ∑ i, ∑ j, g x i j * V t i * deriv (fun τ => W τ j) t +
        ∑ i, ∑ l, ∑ m, ∑ j, g x i l * christoffel g l m j x * u m * V t i * W t j := by
      simp only [metricInner, worldlineCovD, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        ← hx, ← hu]
      refine congrArg (_ + ·) ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hA, hB]
    have hB' : ∑ i, ∑ l, ∑ m, ∑ j, g x i l * christoffel g l m j x * u m * V t i * W t j =
        ∑ i, ∑ j, ∑ m, ∑ l, g x i l * christoffel g l m j x * u m * V t i * W t j :=
      Finset.sum_congr rfl fun i _ => sum3_rev (fun l m j => _)
    have hA' : ∑ l, ∑ j, ∑ m, ∑ i, g x l j * christoffel g l m i x * u m * V t i * W t j =
        ∑ i, ∑ j, ∑ m, ∑ l, g x j l * christoffel g l m i x * u m * V t i * W t j := by
      rw [sum4_swap14]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hsym]
    rw [hA', hB']
    ring
  rw [eL, eR]

/-! ## Fermi–Walker transport preserves inner products -/

/-- Fermi–Walker transport with an extra linear term `Ω(t)`: `D_t V = F(V) + Ω V`.
`Ω = 0` is Fermi–Walker transport. Metric antisymmetry is imposed separately in the
preservation theorem. A spatial rotation also requires `Ω u = 0`. -/
def IsRotatingFermiTransported (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → Fin n → ℝ) (Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (V : ℝ → Fin n → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, worldlineCovD g γ V t = fermiWalkerOp g γ t (V t) + Ω t *ᵥ V t

lemma IsFermiWalkerTransported.rotating_zero {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {γ V : ℝ → Fin n → ℝ} {I : Set ℝ} (hV : IsFermiWalkerTransported g γ V I) :
    IsRotatingFermiTransported g γ 0 V I := fun t ht => by
  rw [hV t ht]; simp

/-- Transport by `F + Ω` with `Ω` antisymmetric for the metric preserves `g(V, W)` along a curve
on an open connected parameter set. -/
theorem metricInner_const_of_rotatingTransport {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hWDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t)
    {Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hRotAntisymm : ∀ t ∈ I, ∀ v w : Fin n → ℝ,
      metricInner g (γ t) (Ω t *ᵥ v) w + metricInner g (γ t) v (Ω t *ᵥ w) = 0)
    (hV : IsRotatingFermiTransported g γ Ω V I) (hW : IsRotatingFermiTransported g γ Ω W I)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    metricInner g (γ t₀) (V t₀) (W t₀) = metricInner g (γ t₁) (V t₁) (W t₁) := by
  have hD : ∀ t ∈ I, HasDerivAt (fun τ => metricInner g (γ τ) (V τ) (W τ)) 0 t := by
    intro t ht
    have h := hasDerivAt_metricInner hg (hMaps t ht) (hCurve t ht) (hVDiff t ht) (hWDiff t ht)
    rw [hV t ht, hW t ht, metricInner_add_left, metricInner_add_right] at h
    have hF := fermiWalkerOp_antisymm (γ := γ) (t := t) (hg.symm _ (hMaps t ht)) (V t) (W t)
    have hR := hRotAntisymm t ht (V t) (W t)
    convert h using 1
    linarith
  exact hIOpen.is_const_of_deriv_eq_zero hIConn
    (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hD t ht).deriv) ht₀ ht₁

/-- **Fermi–Walker transport preserves inner products**: if `V` and `W` are Fermi–Walker
transported along `γ` on an open connected `I`, then `g(V, W)` is constant on `I`. -/
theorem fermiWalker_preserves_metricInner {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hWDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t)
    (hV : IsFermiWalkerTransported g γ V I) (hW : IsFermiWalkerTransported g γ W I)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    metricInner g (γ t₀) (V t₀) (W t₀) = metricInner g (γ t₁) (V t₁) (W t₁) :=
  metricInner_const_of_rotatingTransport hg hIOpen hIConn hMaps hCurve hVDiff hWDiff
    (fun t _ v w => by simp [metricInner]) hV.rotating_zero hW.rotating_zero ht₀ ht₁

/-! ## The tangent is Fermi–Walker transported -/

/-- For a curve with `g(u, u) = -1`, the acceleration is orthogonal to the velocity. -/
theorem metricInner_accel_velocity {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVelocity : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => worldlineVelocity γ τ k) t)
    (hUnit : ∀ t ∈ I, metricInner g (γ t) (worldlineVelocity γ t) (worldlineVelocity γ t) = -1)
    {t : ℝ} (ht : t ∈ I) :
    metricInner g (γ t) (worldlineAccel g γ t) (worldlineVelocity γ t) = 0 := by
  have h := hasDerivAt_metricInner hg (hMaps t ht) (hCurve t ht) (hVelocity t ht) (hVelocity t ht)
  have h0 : HasDerivAt
      (fun τ => metricInner g (γ τ) (worldlineVelocity γ τ) (worldlineVelocity γ τ)) 0 t :=
    (hasDerivAt_const t (-1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (hIOpen.mem_nhds ht) fun τ hτ => hUnit τ hτ)
  have e := h.unique h0
  rw [metricInner_comm (hg.symm _ (hMaps t ht)) (worldlineVelocity γ t)] at e
  unfold worldlineAccel at *
  linarith

/-- **The tangent is Fermi–Walker transported**: for a curve parametrised by proper time
(`g(u, u) = -1`), `D_t u = g(a, u) u − g(u, u) a`. -/
theorem velocity_isFermiWalkerTransported {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t)
    (hVelocity : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => worldlineVelocity γ τ k) t)
    (hUnit : ∀ t ∈ I, metricInner g (γ t) (worldlineVelocity γ t) (worldlineVelocity γ t) = -1) :
    IsFermiWalkerTransported g γ (worldlineVelocity γ) I := by
  intro t ht
  have hOrth := metricInner_accel_velocity hg hIOpen hMaps hCurve hVelocity hUnit ht
  show worldlineAccel g γ t = _
  simp only [fermiWalkerOp, hOrth, hUnit t ht, zero_smul, zero_sub, neg_smul, one_smul, neg_neg]

/-! ## Fermi normal coordinates -/

/-- Coordinate basis vector `∂_j`. -/
def coordBasisVec (j : Fin n) : Fin n → ℝ := Pi.single j 1

lemma metricInner_coordBasisVec (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    metricInner g x (coordBasisVec i) (coordBasisVec j) = g x i j := by
  simp [metricInner, coordBasisVec, Pi.single_apply]

section Fermi

variable [NeZero n]

/-- The worldline as the time axis of the chart: `τ ↦ (τ, 0, …, 0)`. -/
def fermiAxis (τ : ℝ) : Fin n → ℝ := Pi.single 0 τ

/-- **Fermi normal coordinates** along the worldline `τ ↦ (τ, 0, …, 0)`, `τ ∈ I`: the coordinate
basis on the axis is a tetrad transported by Fermi–Walker transport plus a rotation `Ω`
(`Ω = 0`: Fermi–Walker tetrad), orthonormal at one instant `τ₀`, and the spatial coordinate lines
`s ↦ (τ, s ξ)` (`ξ⁰ = 0`) are geodesics near the axis. -/
structure IsFermiChart (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ))
    (I : Set ℝ) (Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) : Prop where
  coordMetric : IsCoordMetric g U
  isOpen_param : IsOpen I
  isPreconnected_param : IsPreconnected I
  base_mem : τ₀ ∈ I
  axis_mem : ∀ τ ∈ I, fermiAxis τ ∈ U
  orthonormal_base : g (fermiAxis τ₀) = eta n
  tetrad_transport : ∀ j, IsRotatingFermiTransported g fermiAxis Ω (fun _ => coordBasisVec j) I
  rotation_antisymm : ∀ τ ∈ I, ∀ v w : Fin n → ℝ,
    metricInner g (fermiAxis τ) (Ω τ *ᵥ v) w + metricInner g (fermiAxis τ) v (Ω τ *ᵥ w) = 0
  rotation_velocity : ∀ τ ∈ I, Ω τ *ᵥ coordBasisVec 0 = 0
  spatial_geodesic : ∀ τ ∈ I, ∀ ξ : Fin n → ℝ, ξ 0 = 0 → ∀ᶠ s in 𝓝 (0 : ℝ), ∀ μ,
    ∑ i, ∑ j, christoffel g μ i j (fermiAxis τ + s • ξ) * ξ i * ξ j = 0

lemma hasDerivAt_fermiAxis (τ : ℝ) (k : Fin n) :
    HasDerivAt (fun t => fermiAxis (n := n) t k) (coordBasisVec 0 k) τ := by
  by_cases hk : k = 0
  · subst hk; simpa [fermiAxis, coordBasisVec] using hasDerivAt_id' τ
  · simpa [fermiAxis, coordBasisVec, Pi.single_apply, hk] using hasDerivAt_const τ (0 : ℝ)

lemma worldlineVelocity_fermiAxis (τ : ℝ) :
    worldlineVelocity (fermiAxis (n := n)) τ = coordBasisVec 0 := by
  funext k; exact (hasDerivAt_fermiAxis τ k).deriv

private lemma differentiableAt_fermiAxis (τ : ℝ) (k : Fin n) :
    DifferentiableAt ℝ (fun t => fermiAxis (n := n) t k) τ :=
  (hasDerivAt_fermiAxis τ k).differentiableAt

lemma worldlineCovD_const_coordBasisVec (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (j : Fin n) :
    worldlineCovD g fermiAxis (fun _ => coordBasisVec j) τ =
      fun k => christoffel g k 0 j (fermiAxis τ) := by
  funext k
  simp [worldlineCovD, worldlineVelocity_fermiAxis, coordBasisVec, Pi.single_apply]

lemma worldlineAccel_fermiAxis (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    worldlineAccel g fermiAxis τ = fun k => christoffel g k 0 0 (fermiAxis τ) := by
  have : (worldlineVelocity (fermiAxis (n := n))) = fun _ => coordBasisVec 0 :=
    funext worldlineVelocity_fermiAxis
  rw [worldlineAccel, this, worldlineCovD_const_coordBasisVec]

variable {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)} {I : Set ℝ}
  {Ω : ℝ → Matrix (Fin n) (Fin n) ℝ} {τ₀ : ℝ}

/-- **The metric is Minkowski on the worldline**: `g_{μν}(τ, 0) = η_{μν}` for all `τ ∈ I`. -/
theorem IsFermiChart.metric_eq_eta (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I) :
    g (fermiAxis τ) = eta n := by
  ext i j
  have h := metricInner_const_of_rotatingTransport (V := fun _ => coordBasisVec i)
    (W := fun _ => coordBasisVec j) hF.coordMetric hF.isOpen_param
    hF.isPreconnected_param hF.axis_mem (fun t _ => differentiableAt_fermiAxis t)
    (fun _ _ _ => differentiableAt_const _) (fun _ _ _ => differentiableAt_const _)
    hF.rotation_antisymm (hF.tetrad_transport i) (hF.tetrad_transport j) hτ hF.base_mem
  simp only [metricInner_coordBasisVec] at h
  rw [h, hF.orthonormal_base]

omit [NeZero n] in
private lemma quad_coordBasisVec_add (M : Fin n → Fin n → ℝ) (i j : Fin n) :
    ∑ a, ∑ b, M a b * (coordBasisVec i + coordBasisVec j) a *
        (coordBasisVec i + coordBasisVec j) b =
      M i i + M i j + M j i + M j j := by
  simp [coordBasisVec, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  ring

omit [NeZero n] in
private lemma quad_coordBasisVec (M : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ a, ∑ b, M a b * coordBasisVec i a * coordBasisVec i b = M i i := by
  simp [coordBasisVec, Pi.single_apply]

private lemma fermi_etaDiag_zero : etaDiag (0 : Fin n) = -1 := by simp [etaDiag]

private lemma fermi_etaDiag_of_ne {k : Fin n} (hk : k ≠ 0) : etaDiag k = 1 := by
  have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
  simp [etaDiag, this]

omit [NeZero n] in
lemma metricInner_coordBasisVec_right_of_eta {x : Fin n → ℝ} (hEta : g x = eta n) (v : Fin n → ℝ)
    (j : Fin n) : metricInner g x v (coordBasisVec j) = etaDiag j * v j := by
  simp [metricInner, hEta, eta, Matrix.diagonal_apply, coordBasisVec, Pi.single_apply]

omit [NeZero n] in
private lemma mulVec_coordBasisVec (M : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    (M *ᵥ coordBasisVec j) k = M k j := by
  simp [Matrix.mulVec, dotProduct, coordBasisVec, Pi.single_apply]

/-- In Fermi coordinates the Christoffel symbols with two spatial lower indices vanish on the
axis (the spatial coordinate lines are geodesics). -/
theorem IsFermiChart.christoffel_spatial (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (μ : Fin n) {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) :
    christoffel g μ i j (fermiAxis τ) = 0 := by
  have hQ : ∀ ξ : Fin n → ℝ, ξ 0 = 0 →
      ∑ a, ∑ b, christoffel g μ a b (fermiAxis τ) * ξ a * ξ b = 0 := by
    intro ξ hξ
    have := (hF.spatial_geodesic τ hτ ξ hξ).self_of_nhds μ
    simpa using this
  have hci : coordBasisVec i 0 = 0 := by simp [coordBasisVec, Pi.single_eq_of_ne (Ne.symm hi)]
  have hcj : coordBasisVec j 0 = 0 := by simp [coordBasisVec, Pi.single_eq_of_ne (Ne.symm hj)]
  have h1 := hQ (coordBasisVec i) hci
  have h2 := hQ (coordBasisVec j) hcj
  have h3 := hQ (coordBasisVec i + coordBasisVec j) (by simp [hci, hcj])
  rw [quad_coordBasisVec] at h1 h2
  rw [quad_coordBasisVec_add] at h3
  have hsym : christoffel g μ j i (fermiAxis τ) = christoffel g μ i j (fermiAxis τ) :=
    (hF.coordMetric.eventuallyEq_christoffel_symm (hF.axis_mem τ hτ) μ j i).eq_of_nhds
  linarith

/-- On the axis, `Ω_{0k} = 0`: the rotation preserves the time direction. -/
theorem IsFermiChart.rotation_time_row (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (k : Fin n) : Ω τ 0 k = 0 := by
  have h := hF.rotation_antisymm τ hτ (coordBasisVec k) (coordBasisVec 0)
  rw [hF.rotation_velocity τ hτ, metricInner_coordBasisVec_right_of_eta (hF.metric_eq_eta hτ)] at h
  simp [metricInner, mulVec_coordBasisVec, fermi_etaDiag_zero] at h
  exact h

/-- The tetrad transport law on the axis: `Γ^k_{0j} = η_{jj} a^j δ^k_0 − η_{0j} a^k + Ω^k_j`. -/
theorem IsFermiChart.christoffel_time_eq (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (k j : Fin n) :
    christoffel g k 0 j (fermiAxis τ) =
      etaDiag j * worldlineAccel g fermiAxis τ j * coordBasisVec 0 k -
        eta n 0 j * worldlineAccel g fermiAxis τ k + Ω τ k j := by
  have h := congrFun (hF.tetrad_transport j τ hτ) k
  rw [worldlineCovD_const_coordBasisVec] at h
  have hEta := hF.metric_eq_eta hτ
  simp only [h, fermiWalkerOp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    worldlineVelocity_fermiAxis, metricInner_coordBasisVec_right_of_eta hEta, mulVec_coordBasisVec]
  by_cases hj : j = 0
  · subst hj; simp [coordBasisVec, eta]
  · simp [coordBasisVec, eta, Pi.single_apply, hj, Ne.symm hj]

/-- The acceleration of the worldline is spatial: `a⁰ = 0`. -/
theorem IsFermiChart.accel_time (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I) :
    worldlineAccel g fermiAxis τ 0 = 0 := by
  have h := hF.christoffel_time_eq hτ 0 0
  have ha : worldlineAccel g fermiAxis τ 0 = christoffel g 0 0 0 (fermiAxis τ) := by
    rw [worldlineAccel_fermiAxis]
  rw [hF.rotation_time_row hτ] at h
  simp [fermi_etaDiag_zero, coordBasisVec, eta] at h
  linarith

theorem IsFermiChart.christoffel_time_time_space (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ}
    (hτ : τ ∈ I) {k : Fin n} (hk : k ≠ 0) :
    christoffel g 0 0 k (fermiAxis τ) = worldlineAccel g fermiAxis τ k := by
  rw [hF.christoffel_time_eq hτ, hF.rotation_time_row hτ]
  simp [fermi_etaDiag_of_ne hk, coordBasisVec, eta, Ne.symm hk]

theorem IsFermiChart.christoffel_space_time_space (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ}
    (hτ : τ ∈ I) {m k : Fin n} (hm : m ≠ 0) (hk : k ≠ 0) :
    christoffel g m 0 k (fermiAxis τ) = Ω τ m k := by
  rw [hF.christoffel_time_eq hτ]
  simp [coordBasisVec, eta, Ne.symm hk, Pi.single_eq_of_ne hm]

/-- A function constant along the axis near `τ` has vanishing time derivative there. -/
lemma pd_zero_of_axis_const {f : (Fin n → ℝ) → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ f (fermiAxis τ)) (c : ℝ)
    (hConst : ∀ᶠ t in 𝓝 τ, f (fermiAxis t) = c) : pd 0 f (fermiAxis τ) = 0 := by
  have h1 := hasDerivAt_comp_worldline hf (differentiableAt_fermiAxis τ)
  rw [worldlineVelocity_fermiAxis] at h1
  have h2 : HasDerivAt (fun t => f (fermiAxis t)) 0 τ :=
    (hasDerivAt_const τ c).congr_of_eventuallyEq hConst
  have := h1.unique h2
  simpa [coordBasisVec, Pi.single_apply] using this

/-- Metric compatibility on the axis, where `g = η`:
`∂_k g_{μν} = η_{μμ} Γ^μ_{kν} + η_{νν} Γ^ν_{kμ}`. -/
lemma IsFermiChart.pd_metric (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (k μ ν : Fin n) :
    pd k (fun y => g y μ ν) (fermiAxis τ) =
      etaDiag μ * christoffel g μ k ν (fermiAxis τ) +
        etaDiag ν * christoffel g ν k μ (fermiAxis τ) := by
  have hx := hF.axis_mem τ hτ
  rw [hF.coordMetric.pd_eq_christoffelFirst hx, ← hF.coordMetric.lower_christoffel hx,
    ← hF.coordMetric.lower_christoffel hx, hF.metric_eq_eta hτ]
  simp [eta, Matrix.diagonal_apply]

/-- **First derivatives of the metric on the worldline** in Fermi coordinates: the time
derivatives vanish; `∂_k g_{00} = -2 a_k`, `∂_k g_{0j} = Ω_{jk}` (rotation of the spatial triad)
and `∂_k g_{ij} = 0` for spatial `i, j, k`. -/
theorem IsFermiChart.metric_firstDeriv (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I) :
    (∀ μ ν, pd 0 (fun y => g y μ ν) (fermiAxis τ) = 0) ∧
    (∀ k, k ≠ 0 → pd k (fun y => g y 0 0) (fermiAxis τ) = -2 * worldlineAccel g fermiAxis τ k) ∧
    (∀ j k, j ≠ 0 → k ≠ 0 → pd k (fun y => g y 0 j) (fermiAxis τ) = Ω τ j k) ∧
    (∀ i j k, i ≠ 0 → j ≠ 0 → k ≠ 0 → pd k (fun y => g y i j) (fermiAxis τ) = 0) := by
  have hx := hF.axis_mem τ hτ
  have hsym : ∀ μ a b, christoffel g μ a b (fermiAxis τ) = christoffel g μ b a (fermiAxis τ) :=
    fun μ a b => (hF.coordMetric.eventuallyEq_christoffel_symm hx μ a b).eq_of_nhds
  refine ⟨fun μ ν => ?_, fun k hk => ?_, fun j k hj hk => ?_, fun i j k hi hj hk => ?_⟩
  · exact pd_zero_of_axis_const
      (differentiableAt_of_contDiffOn (hF.coordMetric.smooth μ ν) hF.coordMetric.isOpen hx)
      (eta n μ ν) (eventually_of_mem (hF.isOpen_param.mem_nhds hτ) fun t ht => by
        rw [hF.metric_eq_eta ht])
  · rw [hF.pd_metric hτ, hsym 0 k 0, hF.christoffel_time_time_space hτ hk, fermi_etaDiag_zero]
    ring
  · rw [hF.pd_metric hτ, hF.christoffel_spatial hτ 0 hk hj, hsym j k 0,
      hF.christoffel_space_time_space hτ hj hk, fermi_etaDiag_of_ne hj]
    ring
  · rw [hF.pd_metric hτ, hF.christoffel_spatial hτ i hk hj, hF.christoffel_spatial hτ j hk hi]
    ring

/-! ### Second order: the Riemann tensor -/

omit [NeZero n] in
/-- Polarisation of a cubic form. -/
lemma fermi_cubic_polarization (X : Fin n → Fin n → Fin n → ℝ) (x y z : Fin n → ℝ) :
    let C : (Fin n → ℝ) → ℝ := fun ξ => ∑ k, ξ k * ∑ i, ∑ j, X k i j * ξ i * ξ j
    C (x + y + z) - C (x + y) - C (x + z) - C (y + z) + C x + C y + C z =
      ∑ k, ∑ i, ∑ j, X k i j * (x k * y i * z j + x k * z i * y j + y k * x i * z j +
        y k * z i * x j + z k * x i * y j + z k * y i * x j) := by
  intro C
  simp only [C, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

omit [NeZero n] in
private lemma fermi_trilinear_coordBasisVec (X : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    ∑ k, ∑ i, ∑ j, X k i j * (coordBasisVec a k * coordBasisVec b i * coordBasisVec c j +
        coordBasisVec a k * coordBasisVec c i * coordBasisVec b j +
        coordBasisVec b k * coordBasisVec a i * coordBasisVec c j +
        coordBasisVec b k * coordBasisVec c i * coordBasisVec a j +
        coordBasisVec c k * coordBasisVec a i * coordBasisVec b j +
        coordBasisVec c k * coordBasisVec b i * coordBasisVec a j) =
      X a b c + X a c b + X b a c + X b c a + X c a b + X c b a := by
  simp [coordBasisVec, Pi.single_apply, mul_add, Finset.sum_add_distrib]

omit [NeZero n] in
/-- Derivative of a function along the straight line `s ↦ x + s ξ` at `s = 0`. -/
lemma hasDerivAt_comp_line {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (ξ : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • ξ)) (∑ k, ξ k * pd k f x) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
  have := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [fderiv_apply_eq_sum_pd'] at this
  exact this

/-- The spatial derivatives of the purely spatial Christoffel symbols have vanishing totally
symmetric part on the axis: `∂_k Γ^μ_{ij} + ∂_i Γ^μ_{jk} + ∂_j Γ^μ_{ki} = 0`. -/
theorem IsFermiChart.pd_christoffel_cyclic (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (μ : Fin n) {k i j : Fin n} (hk : k ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) :
    pd k (christoffel g μ i j) (fermiAxis τ) + pd i (christoffel g μ j k) (fermiAxis τ) +
      pd j (christoffel g μ k i) (fermiAxis τ) = 0 := by
  have hx := hF.axis_mem τ hτ
  set X : Fin n → Fin n → Fin n → ℝ := fun a b c => pd a (christoffel g μ b c) (fermiAxis τ)
    with hXdef
  have hXsym : ∀ a b c, X a b c = X a c b := fun a b c =>
    pd_congr (hF.coordMetric.eventuallyEq_christoffel_symm hx μ b c) a
  have hdΓ : ∀ a b, DifferentiableAt ℝ (christoffel g μ a b) (fermiAxis τ) := fun a b =>
    differentiableAt_of_contDiffOn (hF.coordMetric.contDiffOn_christoffel μ a b)
      hF.coordMetric.isOpen hx
  have hC : ∀ ξ : Fin n → ℝ, ξ 0 = 0 → ∑ c, ξ c * ∑ a, ∑ b, X c a b * ξ a * ξ b = 0 := by
    intro ξ hξ
    have hD : HasDerivAt (fun s : ℝ => ∑ a, ∑ b, christoffel g μ a b (fermiAxis τ + s • ξ) *
        ξ a * ξ b) (∑ a, ∑ b, (∑ c, ξ c * X c a b) * ξ a * ξ b) 0 :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        ((hasDerivAt_comp_line (hdΓ a b) ξ).mul_const _).mul_const _
    have h0 : HasDerivAt (fun s : ℝ => ∑ a, ∑ b, christoffel g μ a b (fermiAxis τ + s • ξ) *
        ξ a * ξ b) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        ((hF.spatial_geodesic τ hτ ξ hξ).mono fun s hs => hs μ)
    have e := hD.unique h0
    rw [← e]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum3_rot']
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hv : ∀ a : Fin n, a ≠ 0 → coordBasisVec a 0 = 0 := fun a ha => by
    simp [coordBasisVec, Pi.single_eq_of_ne (Ne.symm ha)]
  have hpol := fermi_cubic_polarization X (coordBasisVec k) (coordBasisVec i) (coordBasisVec j)
  simp only at hpol
  rw [hC _ (by simp [hv k hk, hv i hi, hv j hj]), hC _ (by simp [hv k hk, hv i hi]),
    hC _ (by simp [hv k hk, hv j hj]), hC _ (by simp [hv i hi, hv j hj]), hC _ (hv k hk),
    hC _ (hv i hi), hC _ (hv j hj), fermi_trilinear_coordBasisVec] at hpol
  have e1 := hXsym k j i
  have e2 := hXsym i k j
  have e3 := hXsym j i k
  show X k i j + X i j k + X j k i = 0
  linarith

/-- Spatial derivatives of the spatial Christoffel symbols in terms of the Riemann tensor:
`∂_k Γ^μ_{ij} = -(R^μ_{ijk} + R^μ_{jik}) / 3` on the axis. -/
theorem IsFermiChart.pd_christoffel_spatial (hF : IsFermiChart g U I Ω τ₀) {τ : ℝ} (hτ : τ ∈ I)
    (μ : Fin n) {k i j : Fin n} (hk : k ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0) :
    pd k (christoffel g μ i j) (fermiAxis τ) =
      -(riemann g μ i j k (fermiAxis τ) + riemann g μ j i k (fermiAxis τ)) / 3 := by
  have hx := hF.axis_mem τ hτ
  have hsym : ∀ a b c, pd a (christoffel g μ b c) (fermiAxis τ) =
      pd a (christoffel g μ c b) (fermiAxis τ) := fun a b c =>
    pd_congr (hF.coordMetric.eventuallyEq_christoffel_symm hx μ b c) a
  have hR : ∀ {a b c : Fin n}, a ≠ 0 → b ≠ 0 → c ≠ 0 → riemann g μ a b c (fermiAxis τ) =
      pd b (christoffel g μ c a) (fermiAxis τ) - pd c (christoffel g μ b a) (fermiAxis τ) := by
    intro a b c ha hb hc
    simp [riemann, hF.christoffel_spatial hτ _ hc ha, hF.christoffel_spatial hτ _ hb ha]
  rw [hR hi hj hk, hR hj hi hk]
  have hcyc := hF.pd_christoffel_cyclic hτ μ hk hi hj
  have e1 := hsym k j i
  have e2 := hsym i k j
  linarith

omit [NeZero n] in
/-- Second derivatives of a coordinate metric through metric compatibility:
`∂_k ∂_l g_{μν} = ∂_k (g_{μm} Γ^m_{lν} + g_{νm} Γ^m_{lμ})`. -/
lemma pd_pd_metric (hg : IsCoordMetric g U) {x : Fin n → ℝ} (hx : x ∈ U) (k l μ ν : Fin n) :
    pd k (pd l (fun y => g y μ ν)) x =
      ∑ m, (pd k (fun y => g y μ m) x * christoffel g m l ν x +
        g x μ m * pd k (christoffel g m l ν) x) +
      ∑ m, (pd k (fun y => g y ν m) x * christoffel g m l μ x +
        g x ν m * pd k (christoffel g m l μ) x) := by
  have hev : pd l (fun y => g y μ ν) =ᶠ[𝓝 x] fun y =>
      ∑ m, g y μ m * christoffel g m l ν y + ∑ m, g y ν m * christoffel g m l μ y :=
    eventually_of_mem (hg.isOpen.mem_nhds hx) fun y hy => by
      rw [hg.pd_eq_christoffelFirst hy, ← hg.lower_christoffel hy, ← hg.lower_christoffel hy]
  have dg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    differentiableAt_of_contDiffOn (hg.smooth a b) hg.isOpen hx
  have dΓ : ∀ a b c, DifferentiableAt ℝ (christoffel g a b c) x := fun a b c =>
    differentiableAt_of_contDiffOn (hg.contDiffOn_christoffel a b c) hg.isOpen hx
  have dS : ∀ a b, DifferentiableAt ℝ (fun y => ∑ m, g y a m * christoffel g m l b y) x :=
    fun a b => DifferentiableAt.fun_sum fun m _ => (dg a m).fun_mul (dΓ m l b)
  rw [pd_congr hev, pd_add (dS μ ν) (dS ν μ),
    pd_sum Finset.univ (f := fun m y => g y μ m * christoffel g m l ν y)
      (fun m _ => (dg μ m).fun_mul (dΓ m l ν)),
    pd_sum Finset.univ (f := fun m y => g y ν m * christoffel g m l μ y)
      (fun m _ => (dg ν m).fun_mul (dΓ m l μ))]
  simp only [pd_mul (dg _ _) (dΓ _ _ _)]

/-- **Second derivatives of the metric on the worldline** in Fermi normal coordinates built from
a Fermi–Walker (non-rotating) tetrad, for spatial `i, j, k, l`:
`∂_k ∂_l g_{00} = -2 a_k a_l - 2 R_{0k0l}`,
`∂_k ∂_l g_{0i} = -(2/3)(R_{0kil} + R_{0lik})`,
`∂_k ∂_l g_{ij} = -(1/3)(R_{ikjl} + R_{iljk})`,
the Hessians of `g_{00} = -(1 + a·x)² - R_{0k0l} x^k x^l`, `g_{0i} = -(2/3) R_{0kil} x^k x^l` and
`g_{ij} = δ_{ij} - (1/3) R_{ikjl} x^k x^l`. -/
theorem IsFermiChart.metric_secondDeriv (hF : IsFermiChart g U I 0 τ₀) {τ : ℝ} (hτ : τ ∈ I)
    {k l : Fin n} (hk : k ≠ 0) (hl : l ≠ 0) :
    pd k (pd l (fun y => g y 0 0)) (fermiAxis τ) =
        -2 * worldlineAccel g fermiAxis τ k * worldlineAccel g fermiAxis τ l -
          2 * riemannLower g 0 k 0 l (fermiAxis τ) ∧
    (∀ i, i ≠ 0 → pd k (pd l (fun y => g y 0 i)) (fermiAxis τ) =
        -(2 / 3) * (riemannLower g 0 k i l (fermiAxis τ) +
          riemannLower g 0 l i k (fermiAxis τ))) ∧
    (∀ i j, i ≠ 0 → j ≠ 0 → pd k (pd l (fun y => g y i j)) (fermiAxis τ) =
        -(1 / 3) * (riemannLower g i k j l (fermiAxis τ) +
          riemannLower g i l j k (fermiAxis τ))) := by
  have hx := hF.axis_mem τ hτ
  have hg := hF.coordMetric
  have hEta := hF.metric_eq_eta hτ
  set p := fermiAxis (n := n) τ with hp
  set a := worldlineAccel g fermiAxis τ with ha
  have hsumEta : ∀ (μ : Fin n) (Y : Fin n → ℝ), ∑ m, g p μ m * Y m = etaDiag μ * Y μ := by
    intro μ Y; simp [hEta, eta, Matrix.diagonal_apply]
  have hRL : ∀ ρ σ μ ν, riemannLower g ρ σ μ ν p = etaDiag ρ * riemann g ρ σ μ ν p := by
    intro ρ σ μ ν; simp only [riemannLower]; exact hsumEta ρ _
  have hsymΓ : ∀ μ b c, christoffel g μ b c p = christoffel g μ c b p := fun μ b c =>
    (hg.eventuallyEq_christoffel_symm hx μ b c).eq_of_nhds
  have hsymX : ∀ μ d b c, pd d (christoffel g μ b c) p = pd d (christoffel g μ c b) p :=
    fun μ d b c => pd_congr (hg.eventuallyEq_christoffel_symm hx μ b c) d
  -- the tetrad law with `Ω = 0`
  have hΓ0 : ∀ m {c : Fin n}, c ≠ 0 → christoffel g m 0 c p = a c * coordBasisVec 0 m := by
    intro m c hc
    rw [hF.christoffel_time_eq hτ]
    simp [fermi_etaDiag_of_ne hc, eta, Ne.symm hc, ha]
  have hΓs : ∀ m {b c : Fin n}, b ≠ 0 → c ≠ 0 → christoffel g m b c p = 0 :=
    fun m b c hb hc => hF.christoffel_spatial hτ m hb hc
  -- time derivatives of the spatial Christoffel symbols vanish on the axis
  have hpd0 : ∀ μ {b c : Fin n}, b ≠ 0 → c ≠ 0 → pd 0 (christoffel g μ b c) p = 0 := by
    intro μ b c hb hc
    exact pd_zero_of_axis_const
      (differentiableAt_of_contDiffOn (hg.contDiffOn_christoffel μ b c) hg.isOpen hx) 0
      (eventually_of_mem (hF.isOpen_param.mem_nhds hτ) fun t ht =>
        hF.christoffel_spatial ht μ hb hc)
  -- `∂_k Γ^μ_{0l} = R^μ_{lk0} - Γ^μ_{k0} a_l`
  have hdΓ0 : ∀ μ, pd k (christoffel g μ 0 l) p =
      riemann g μ l k 0 p - christoffel g μ k 0 p * a l := by
    intro μ
    have hR : riemann g μ l k 0 p = pd k (christoffel g μ 0 l) p + christoffel g μ k 0 p * a l := by
      simp only [riemann, hpd0 μ hk hl, hΓ0 _ hl, hΓs _ hk hl]
      simp [coordBasisVec, Pi.single_apply]
    linarith
  have fd := hF.metric_firstDeriv hτ
  simp only [← hp] at fd
  have hΓl0 : ∀ m {c : Fin n}, c ≠ 0 → christoffel g m c 0 p = a c * coordBasisVec 0 m :=
    fun m c hc => by rw [hsymΓ, hΓ0 m hc]
  have hR0 : ∀ σ μ ν, riemann g 0 σ μ ν p = -riemannLower g 0 σ μ ν p := fun σ μ ν => by
    rw [hRL, fermi_etaDiag_zero]; ring
  refine ⟨?_, fun i hi => ?_, fun i j hi hj => ?_⟩
  · have hX : pd k (christoffel g 0 l 0) p = riemann g 0 l k 0 p - a k * a l := by
      rw [hsymX, hdΓ0, hΓl0 0 hk]; simp [coordBasisVec]
    rw [pd_pd_metric hg hx]
    simp only [Finset.sum_add_distrib, hsumEta, hΓl0 _ hl, fermi_etaDiag_zero, hX]
    simp only [coordBasisVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, fd.2.1 k hk, hR0]
    have A := riemannLower_antisymm_last g 0 l k 0 p
    have P := hg.riemannLower_pair_symm hx 0 l 0 k
    linarith
  · have hRi : ∀ σ μ ν, riemann g i σ μ ν p = riemannLower g i σ μ ν p := fun σ μ ν => by
      rw [hRL, fermi_etaDiag_of_ne hi, one_mul]
    have hXi : pd k (christoffel g i l 0) p = riemann g i l k 0 p := by
      rw [hsymX, hdΓ0, hΓl0 i hk]; simp [coordBasisVec, Pi.single_eq_of_ne hi]
    have hgi0 : pd k (fun y => g y i 0) p = 0 := by
      rw [hg.pd_symm hx k i 0, fd.2.2.1 i k hi hk]; rfl
    rw [pd_pd_metric hg hx]
    simp only [Finset.sum_add_distrib, hsumEta, hΓl0 _ hl, hΓs _ hl hi, fermi_etaDiag_zero,
      fermi_etaDiag_of_ne hi, mul_zero, zero_add, one_mul, hXi]
    simp only [coordBasisVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hgi0, zero_mul, zero_add]
    rw [hF.pd_christoffel_spatial hτ 0 hk hl hi]
    simp only [← hp]
    rw [hR0, hR0, hRi]
    have P := hg.riemannLower_pair_symm hx i l k 0
    have A1 := hg.riemannLower_antisymm_first hx k 0 i l
    have B := hg.bianchi_first_lower hx 0 i l k
    have A2 := riemannLower_antisymm_last g 0 l k i p
    linarith
  · rw [pd_pd_metric hg hx]
    simp only [hΓs _ hl hj, hΓs _ hl hi, mul_zero, zero_add, hsumEta, fermi_etaDiag_of_ne hi,
      fermi_etaDiag_of_ne hj, one_mul]
    rw [hF.pd_christoffel_spatial hτ i hk hl hj, hF.pd_christoffel_spatial hτ j hk hl hi]
    simp only [← hp]
    have hRi : ∀ σ μ ν, riemann g i σ μ ν p = riemannLower g i σ μ ν p := fun σ μ ν => by
      rw [hRL, fermi_etaDiag_of_ne hi, one_mul]
    have hRj : ∀ σ μ ν, riemann g j σ μ ν p = riemannLower g j σ μ ν p := fun σ μ ν => by
      rw [hRL, fermi_etaDiag_of_ne hj, one_mul]
    rw [hRi, hRi, hRj, hRj]
    have A1 := hg.riemannLower_antisymm_first hx i j l k
    have P := hg.riemannLower_pair_symm hx j l i k
    linarith

end Fermi

/-! ## Uniqueness: Fermi–Walker transport is a linear ODE -/

/-- Matrix of the transport equation `dV/dt = M(t) V` equivalent to Fermi–Walker transport. -/
def fermiWalkerMatrix (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun k j => (∑ i, g (γ t) i j * worldlineAccel g γ t i) * worldlineVelocity γ t k -
    (∑ i, g (γ t) i j * worldlineVelocity γ t i) * worldlineAccel g γ t k -
    ∑ i, christoffel g k i j (γ t) * worldlineVelocity γ t i

lemma fermiWalkerMatrix_mulVec (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ) (k : Fin n) :
    (fermiWalkerMatrix g γ t *ᵥ v) k = fermiWalkerOp g γ t v k -
      ∑ i, ∑ j, christoffel g k i j (γ t) * worldlineVelocity γ t i * v j := by
  simp only [fermiWalkerMatrix, Matrix.mulVec, dotProduct, fermiWalkerOp, metricInner, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => christoffel g k i j (γ t) * worldlineVelocity γ t i * v j)]
  have e1 : ∑ j, ∑ i, g (γ t) i j * worldlineAccel g γ t i * worldlineVelocity γ t k * v j =
      ∑ i, ∑ j, g (γ t) i j * worldlineAccel g γ t i * v j * worldlineVelocity γ t k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ j, ∑ i, g (γ t) i j * worldlineVelocity γ t i * worldlineAccel g γ t k * v j =
      ∑ i, ∑ j, g (γ t) i j * worldlineVelocity γ t i * v j * worldlineAccel g γ t k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]

private lemma fermi_norm_mulVec_le_sum (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ k, ∑ j, |M k j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have h1 : ‖(M *ᵥ v) k‖ ≤ ∑ j, |M k j| * ‖v‖ := by
    simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
  have h2 : ∑ j, |M k j| * ‖v‖ ≤ (∑ k, ∑ j, |M k j|) * ‖v‖ := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => ∑ j, |M k j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      (norm_nonneg _)
  exact h1.trans h2

lemma hasDerivAt_of_fermiWalker {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {γ V : ℝ → Fin n → ℝ} {I : Set ℝ} (hV : IsFermiWalkerTransported g γ V I) {t : ℝ}
    (ht : t ∈ I) (hVDiff : ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t) :
    HasDerivAt V (fermiWalkerMatrix g γ t *ᵥ V t) t := by
  refine hasDerivAt_pi.2 fun k => ?_
  rw [fermiWalkerMatrix_mulVec, ← hV t ht]
  simp only [worldlineCovD, add_sub_cancel_right]
  exact (hVDiff k).hasDerivAt


private lemma continuousAt_finset_sum' {f : Fin n → ℝ → ℝ} {t : ℝ}
    (h : ∀ i, ContinuousAt (f i) t) (s : Finset (Fin n)) :
    ContinuousAt (fun τ => ∑ i ∈ s, f i τ) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private lemma continuousAt_fin_sum {f : Fin n → ℝ → ℝ} {t : ℝ} (h : ∀ i, ContinuousAt (f i) t) :
    ContinuousAt (fun τ => ∑ i, f i τ) t :=
  continuousAt_finset_sum' h _

/-- Regularity of a `C²` curve on an open parameter set. -/
lemma worldline_regularity {γ : ℝ → Fin n → ℝ} {I : Set ℝ} (hIOpen : IsOpen I)
    (hSmooth : ContDiffOn ℝ 2 γ I) (k : Fin n) :
    DifferentiableOn ℝ (fun t => γ t k) I ∧
      DifferentiableOn ℝ (fun t => worldlineVelocity γ t k) I ∧
      ContinuousOn (fun t => deriv (fun τ => worldlineVelocity γ τ k) t) I := by
  have hk : ContDiffOn ℝ (1 + 1) (fun t => γ t k) I := by
    rw [one_add_one_eq_two]; exact contDiffOn_pi.1 hSmooth k
  have h2 := (contDiffOn_succ_iff_deriv_of_isOpen hIOpen).1 hk
  have h1 : ContDiffOn ℝ (0 + 1) (deriv fun t => γ t k) I := by simpa using h2.2.2
  have h3 := (contDiffOn_succ_iff_deriv_of_isOpen hIOpen).1 h1
  exact ⟨h2.1, h3.1, h3.2.2.continuousOn⟩

/-- Entries of the transport matrix depend continuously on `t` along a `C²` curve. -/
lemma continuousAt_fermiWalkerMatrix {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hMaps : ∀ t ∈ I, γ t ∈ U) (hSmooth : ContDiffOn ℝ 2 γ I) {t : ℝ}
    (ht : t ∈ I) (k j : Fin n) :
    ContinuousAt (fun τ => fermiWalkerMatrix g γ τ k j) t := by
  have hI : I ∈ 𝓝 t := hIOpen.mem_nhds ht
  have hreg := worldline_regularity hIOpen hSmooth
  have hγc : ContinuousAt γ t :=
    continuousAt_pi.2 fun m => ((hreg m).1.differentiableAt hI).continuousAt
  have hu : ∀ m, ContinuousAt (fun τ => worldlineVelocity γ τ m) t := fun m =>
    ((hreg m).2.1.differentiableAt hI).continuousAt
  have hdu : ∀ m, ContinuousAt (fun τ => deriv (fun σ => worldlineVelocity γ σ m) τ) t := fun m =>
    (hreg m).2.2.continuousAt hI
  have hΓ : ∀ a b c, ContinuousAt (fun τ => christoffel g a b c (γ τ)) t := fun a b c =>
    ((hg.contDiffOn_christoffel a b c).continuousOn.continuousAt
      (hg.isOpen.mem_nhds (hMaps t ht))).comp hγc
  have hgc : ∀ a b, ContinuousAt (fun τ => g (γ τ) a b) t := fun a b =>
    ((hg.smooth a b).continuousOn.continuousAt (hg.isOpen.mem_nhds (hMaps t ht))).comp
      (f := γ) (g := fun y => g y a b) hγc
  have ha : ∀ m, ContinuousAt (fun τ => worldlineAccel g γ τ m) t := by
    intro m
    exact (hdu m).add (continuousAt_fin_sum fun i => continuousAt_fin_sum fun j =>
      ((hΓ m i j).mul (hu i)).mul (hu j))
  exact (((continuousAt_fin_sum fun i => (hgc i j).mul (ha i)).mul (hu k)).sub
    ((continuousAt_fin_sum fun i => (hgc i j).mul (hu i)).mul (ha k))).sub
    (continuousAt_fin_sum fun i => (hΓ k i j).mul (hu i))

/-- **Uniqueness of Fermi–Walker transport**: two Fermi–Walker transported fields along a `C²`
curve on an open connected `I` that agree at one instant agree on `I`. -/
theorem fermiWalker_unique {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V W : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hSmooth : ContDiffOn ℝ 2 γ I)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hWDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => W τ k) t)
    (hV : IsFermiWalkerTransported g γ V I) (hW : IsFermiWalkerTransported g γ W I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hInit : V t₀ = W t₀) : ∀ t ∈ I, V t = W t := by
  set M := fermiWalkerMatrix g γ
  -- local uniqueness at every point of `I`
  have hloc : ∀ x ∈ I, V x = W x → ∀ᶠ y in 𝓝 x, V y = W y := by
    intro x hx hxeq
    have hI : I ∈ 𝓝 x := hIOpen.mem_nhds hx
    set K : ℝ := ∑ k, ∑ j, (|M x k j| + 1)
    have hbound : ∀ᶠ τ in 𝓝 x, ∀ k j, |M τ k j| < |M x k j| + 1 :=
      Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun j =>
        (continuousAt_fermiWalkerMatrix hg hIOpen hMaps hSmooth hx k j).abs.eventually_lt
          continuousAt_const (lt_add_one _)
    have hLip : ∀ᶠ τ in 𝓝 x, LipschitzOnWith (Real.toNNReal K) (fun v => M τ *ᵥ v) univ := by
      filter_upwards [hbound] with τ hτ
      refine (LipschitzWith.of_dist_le_mul fun v w => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
      refine (fermi_norm_mulVec_le_sum _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity)]
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => (hτ k j).le
    have hsol : ∀ Y : ℝ → Fin n → ℝ, IsFermiWalkerTransported g γ Y I →
        (∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => Y τ k) t) →
        ∀ᶠ τ in 𝓝 x, HasDerivAt Y (M τ *ᵥ Y τ) τ ∧ Y τ ∈ (univ : Set (Fin n → ℝ)) :=
      fun Y hY hYd => eventually_of_mem hI fun τ hτ =>
        ⟨hasDerivAt_of_fermiWalker hY hτ (hYd τ hτ), mem_univ _⟩
    exact ODE_solution_unique_of_eventually (s := fun _ => univ) hLip (hsol V hV hVDiff)
      (hsol W hW hWDiff) hxeq
  have hcont : ∀ x ∈ I, ContinuousAt V x ∧ ContinuousAt W x := fun x hx =>
    ⟨continuousAt_pi.2 fun k => (hVDiff x hx k).continuousAt,
      continuousAt_pi.2 fun k => (hWDiff x hx k).continuousAt⟩
  intro t ht
  have key : V t₀ = W t₀ ↔ V t = W t := by
    refine hIConn.induction₂ (fun x y => (V x = W x ↔ V y = W y)) (fun x hx => ?_)
      (fun x y z _ _ _ hxy hyz => hxy.trans hyz) (fun x y _ _ h => h.symm) ht₀ ht
    refine nhdsWithin_le_nhds ?_
    by_cases hxeq : V x = W x
    · exact (hloc x hx hxeq).mono fun y hy => iff_of_true hxeq hy
    · exact (((hcont x hx).1.sub (hcont x hx).2).eventually_ne (sub_ne_zero.2 hxeq)).mono
        fun y hy => iff_of_false hxeq (sub_ne_zero.1 hy)
  exact key.1 hInit

/-- **Fermi–Walker transport keeps the tangent tangent**: along a `C²` curve with
`g(u, u) = -1`, a Fermi–Walker transported field equal to the velocity at one instant equals the
velocity at every instant of the open connected `I`. -/
theorem fermiWalker_eq_velocity {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hg : IsCoordMetric g U) {γ V : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hIOpen : IsOpen I) (hIConn : IsPreconnected I) (hMaps : ∀ t ∈ I, γ t ∈ U)
    (hSmooth : ContDiffOn ℝ 2 γ I)
    (hUnit : ∀ t ∈ I, metricInner g (γ t) (worldlineVelocity γ t) (worldlineVelocity γ t) = -1)
    (hVDiff : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => V τ k) t)
    (hV : IsFermiWalkerTransported g γ V I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hInit : V t₀ = worldlineVelocity γ t₀) : ∀ t ∈ I, V t = worldlineVelocity γ t := by
  have hreg := worldline_regularity hIOpen hSmooth
  have hCurve : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => γ τ k) t := fun t ht k =>
    (hreg k).1.differentiableAt (hIOpen.mem_nhds ht)
  have hVel : ∀ t ∈ I, ∀ k, DifferentiableAt ℝ (fun τ => worldlineVelocity γ τ k) t :=
    fun t ht k => (hreg k).2.1.differentiableAt (hIOpen.mem_nhds ht)
  exact fermiWalker_unique hg hIOpen hIConn hMaps hSmooth hVDiff hVel hV
    (velocity_isFermiWalkerTransported hg hIOpen hMaps hCurve hVel hUnit) ht₀ hInit

end Coelestis.GeneralRelativity
