import PhyslibAlpha.Relativity.General.Metrics.Linearized.EinsteinCurv
import PhyslibAlpha.Relativity.General.Metrics.Linearized.LorenzGauge
import PhyslibAlpha.Relativity.General.CoordinateMetric.MinkowskiDalembertian
import PhyslibAlpha.Relativity.General.Metrics.Conformal.Ricci
import Mathlib.Tactic

/-!
# GR-09 · The linearized Einstein tensor in Lorenz gauge

In four-dimensional flat Cartesian coordinates, a globally `C²` symmetric
metric perturbation in the vendor Lorenz gauge satisfies
`G⁽¹⁾ᵢⱼ = −½ □ h̄ᵢⱼ`, where `h̄` is the vendor trace reversal. This uses
the d'Alembertian defined by the actual inverse metric of
`CoordinateMetric.minkowski`. Its contraction has a positive time entry
and negative spatial entries, as follows from the metric component lemmas.

The proof expands the first-order Christoffel and Ricci contractions,
commutes second derivatives and applies the gauge equation before taking
the trace. Retarded existence and radiation are separate from this identity.

Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open SpaceTime minkowskiMatrix GeneralRelativity.Metrics.Conformal
open scoped ContDiff

namespace Coelestis.GeneralRelativity

local notation "I" => Fin 1 ⊕ Fin 3
local notation "X" => SpaceTime 3

private lemma minkowski_row_contract (i : I) (f : I → ℝ) :
    ∑ j, η i j * f j = η i i * f i := by
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    simp [minkowskiMatrix.off_diag_zero hji.symm]
  · simp

private lemma flat_box_diagonal (f : X → ℝ) (x : X) :
    minkowskiDalembertian f x = ∑ k : I, η k k * ∂_ k (∂_ k f) x := by
  simp_rw [minkowskiDalembertian_def, ginvComp_minkowski, minkowski_row_contract]

private lemma flat_metric_diagonal_square (i : I) : η i i * η i i = 1 := by
  cases i with
  | inl k =>
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp
  | inr k => simp

private lemma partial_weighted_sum (μ : I) (c : I → ℝ) (f : I → X → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) :
    ∂_ μ (fun x => ∑ i, c i * f i x) = fun x => ∑ i, c i * ∂_ μ (f i) x := by
  funext x
  rw [SpaceTime.deriv_eq, fderiv_fun_sum (fun i _ => (hf i x).const_mul _)]
  simp only [_root_.sum_apply, fderiv_const_mul (hf _ x), smul_apply, smul_eq_mul, SpaceTime.deriv_eq]

private lemma partial_subtract_scaled (μ : I) (f g : X → ℝ) (c : ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∂_ μ (fun x => f x - c * g x) = fun x => ∂_ μ f x - c * ∂_ μ g x := by
  funext x
  rw [SpaceTime.deriv_eq, fderiv_fun_sub (hf x) ((hg x).const_mul c), fderiv_const_mul (hg x)]
  rfl

private noncomputable def raisedMetricDivergence (P : MetricPerturbation 3) (j : I) : X → ℝ :=
  fun x => ∑ k : I, η k k * ∂_ k (fun y => P.hComp y k j) x

private lemma diagonal_metric_trace (P : MetricPerturbation 3) :
    perturbationTrace P = fun x => ∑ k : I, η k k * P.hComp x k k := by
  funext x
  simp_rw [perturbationTrace_def, ginvComp_minkowski, minkowski_row_contract]

private lemma metric_trace_contDiff (P : MetricPerturbation 3)
    (hP : ∀ i j, ContDiff ℝ 2 (fun x => P.hComp x i j)) :
    ContDiff ℝ 2 (perturbationTrace P) := by
  rw [diagonal_metric_trace]
  exact ContDiff.sum (fun k _ => contDiff_const.mul (hP k k))

private lemma metric_trace_second (P : MetricPerturbation 3)
    (hP : ∀ i j, ContDiff ℝ 2 (fun x => P.hComp x i j)) (i j : I) :
    ∂_ i (∂_ j (perturbationTrace P)) =
      fun x => ∑ k : I, η k k * ∂_ i (∂_ j (fun y => P.hComp y k k)) x := by
  rw [diagonal_metric_trace, partial_weighted_sum j _ (fun k x => P.hComp x k k)
    (fun k => (hP k k).differentiable (by simp))]
  exact partial_weighted_sum i _ _ (fun k => SpaceTime.differentiable_deriv j _ (hP k k))

private lemma trace_reverse_components (P : MetricPerturbation 3) (i j : I) :
    (fun x => P.traceReversed.hComp x i j) =
      fun x => P.hComp x i j - ((1 / 2 : ℝ) * η i j) * perturbationTrace P x := by
  funext x
  rw [MetricPerturbation.hComp_traceReversed, gComp_minkowski]
  norm_num

private lemma lorenz_gauge_divergence_trace (P : MetricPerturbation 3)
    (hP : ∀ i j, ContDiff ℝ 2 (fun x => P.hComp x i j))
    (hGauge : ∀ x j, IsLorenzGauge P x j) (j : I) :
    raisedMetricDivergence P j = fun x => (1 / 2 : ℝ) * ∂_ j (perturbationTrace P) x := by
  have hD (k : I) :
      ∂_ k (fun x => P.traceReversed.hComp x k j) = fun x =>
        ∂_ k (fun y => P.hComp y k j) x -
        ((1 / 2 : ℝ) * η k j) * ∂_ k (perturbationTrace P) x := by
    rw [trace_reverse_components]
    exact partial_subtract_scaled k _ _ _ ((hP k j).differentiable (by simp))
      ((metric_trace_contDiff P hP).differentiable (by simp))
  funext x
  have h := hGauge x j
  simp only [IsLorenzGauge] at h
  simp_rw [lorenzDivergence_def, ginvComp_minkowski, minkowski_row_contract, hD, mul_sub,
    Finset.sum_sub_distrib] at h
  have hHalf :
      ∑ k : I, η k k * ((1 / 2 : ℝ) * η k j * ∂_ k (perturbationTrace P) x) =
        (1 / 2 : ℝ) * ∂_ j (perturbationTrace P) x := by
    rw [Finset.sum_eq_single j]
    · linear_combination ((1 / 2 : ℝ) * ∂_ j (perturbationTrace P) x) *
        flat_metric_diagonal_square j
    · intro b _ hb
      simp [minkowskiMatrix.off_diag_zero hb]
    · simp
  rw [hHalf] at h
  exact sub_eq_zero.mp h

private lemma diagonal_christoffel (P : MetricPerturbation 3) (x : X) (k i j : I) :
    linearizedChristoffel P x k i j =
      ((1 / 2 : ℝ) * η k k) * (∂_ i (fun y => P.hComp y j k) x +
        ∂_ j (fun y => P.hComp y i k) x - ∂_ k (fun y => P.hComp y i j) x) := by
  simp only [linearizedChristoffel, ginvComp_minkowski, minkowski_row_contract]
  ring

private lemma christoffel_partial (P : MetricPerturbation 3)
    (hP : ∀ i j, ContDiff ℝ 2 (fun x => P.hComp x i j)) (x : X) (l k i j : I) :
    ∂_ l (fun y => linearizedChristoffel P y k i j) x =
      ((1 / 2 : ℝ) * η k k) * (∂_ l (∂_ i (fun y => P.hComp y j k)) x +
        ∂_ l (∂_ j (fun y => P.hComp y i k)) x - ∂_ l (∂_ k (fun y => P.hComp y i j)) x) := by
  have hDiff (a b c : I) : Differentiable ℝ (∂_ a (fun y => P.hComp y b c)) :=
    SpaceTime.differentiable_deriv a _ (hP b c)
  have hFunction : (fun y => linearizedChristoffel P y k i j) = fun y =>
      ((1 / 2 : ℝ) * η k k) * (∂_ i (fun z => P.hComp z j k) y +
        ∂_ j (fun z => P.hComp z i k) y - ∂_ k (fun z => P.hComp z i j) y) :=
    funext fun y => diagonal_christoffel P y k i j
  have hAdd : DifferentiableAt ℝ (fun y => ∂_ i (fun z => P.hComp z j k) y +
      ∂_ j (fun z => P.hComp z i k) y) x := (hDiff i j k x).add (hDiff j i k x)
  have hCombined : DifferentiableAt ℝ (fun y => ∂_ i (fun z => P.hComp z j k) y +
      ∂_ j (fun z => P.hComp z i k) y - ∂_ k (fun z => P.hComp z i j) y) x :=
    hAdd.sub (hDiff k i j x)
  rw [hFunction, SpaceTime.deriv_eq, fderiv_const_mul hCombined,
    fderiv_fun_sub hAdd (hDiff k i j x), fderiv_fun_add (hDiff i j k x) (hDiff j i k x)]
  rfl

private lemma linearized_ricci_divergence_form (P : MetricPerturbation 3)
    (hP : ∀ i j, ContDiff ℝ 2 (fun x => P.hComp x i j)) (x : X) (i j : I) :
    linearizedRicci P x i j =
      (1 / 2 : ℝ) * (∂_ j (raisedMetricDivergence P i) x +
        ∂_ i (raisedMetricDivergence P j) x - minkowskiDalembertian (fun y => P.hComp y i j) x -
        ∂_ j (∂_ i (perturbationTrace P)) x) := by
  have hSym (a b : I) : (fun y => P.hComp y a b) = fun y => P.hComp y b a :=
    funext fun y => P.hComp_symm y a b
  have hDiv (a b : I) : ∂_ a (raisedMetricDivergence P b) = fun y =>
      ∑ k : I, η k k * ∂_ a (∂_ k (fun z => P.hComp z k b)) y :=
    partial_weighted_sum a _ _ (fun k => SpaceTime.differentiable_deriv k _ (hP k b))
  have hTerm (k : I) : linearizedRiemann P x k i k j = (1 / 2 : ℝ) *
      (η k k * ∂_ j (∂_ k (fun y => P.hComp y k i)) x +
        η k k * ∂_ i (∂_ k (fun y => P.hComp y k j)) x -
        η k k * ∂_ k (∂_ k (fun y => P.hComp y i j)) x -
        η k k * ∂_ j (∂_ i (fun y => P.hComp y k k)) x) := by
    simp only [linearizedRiemann, christoffel_partial P hP]
    simp_rw [hSym i k, hSym j k, hSym j i]
    rw [SpaceTime.deriv_commute k j _ (hP k i), SpaceTime.deriv_commute k i _ (hP k j)]
    ring
  simp only [linearizedRicci, hTerm, hDiv, flat_box_diagonal, metric_trace_second P hP]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma partial_scale (μ : I) (c : ℝ) (f : X → ℝ) (hf : Differentiable ℝ f) :
    ∂_ μ (fun x => c * f x) = fun x => c * ∂_ μ f x := by
  funext x
  rw [SpaceTime.deriv_eq, fderiv_const_mul (hf x)]
  rfl

private lemma flat_box_sub_scaled (f g : X → ℝ) (c : ℝ) (hF : ContDiff ℝ 2 f)
    (hG : ContDiff ℝ 2 g) (x : X) :
    minkowskiDalembertian (fun y => f y - c * g y) x =
      minkowskiDalembertian f x - c * minkowskiDalembertian g x := by
  have hTerm (i : I) : ∂_ i (∂_ i (fun y => f y - c * g y)) x =
      ∂_ i (∂_ i f) x - c * ∂_ i (∂_ i g) x := by
    rw [partial_subtract_scaled i f g c (hF.differentiable (by simp)) (hG.differentiable (by simp)),
      partial_subtract_scaled i _ _ c (SpaceTime.differentiable_deriv i f hF)
        (SpaceTime.differentiable_deriv i g hG)]
  simp only [flat_box_diagonal, hTerm, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma flat_box_metric_trace (P : MetricPerturbation 3)
    (hP : ∀ μ ν, ContDiff ℝ 2 (fun x => P.hComp x μ ν)) (x : X) :
    minkowskiDalembertian (perturbationTrace P) x =
      ∑ k : I, η k k * minkowskiDalembertian (fun y => P.hComp y k k) x := by
  simp only [flat_box_diagonal, metric_trace_second P hP, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- In Lorenz gauge the actual flat linearized Einstein tensor is minus one
half of the actual d'Alembertian of the trace-reversed perturbation. -/
theorem linearized_einstein_lorenz_wave (P : MetricPerturbation 3)
    (hP : ∀ μ ν, ContDiff ℝ 2 (fun x => P.hComp x μ ν))
    (hGauge : ∀ x μ, IsLorenzGauge P x μ) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) :
    linearizedEinstein P x i j =
      -(1 / 2 : ℝ) * minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x := by
  have hTrace := metric_trace_contDiff P hP
  have hRicci (a b : I) :
      linearizedRicci P x a b = -(1 / 2 : ℝ) * minkowskiDalembertian (fun y => P.hComp y a b) x := by
    rw [linearized_ricci_divergence_form P hP, lorenz_gauge_divergence_trace P hP hGauge a,
      lorenz_gauge_divergence_trace P hP hGauge b,
      partial_scale b _ _ (SpaceTime.differentiable_deriv a _ hTrace),
      partial_scale a _ _ (SpaceTime.differentiable_deriv b _ hTrace),
      SpaceTime.deriv_commute a b _ hTrace]
    ring
  have hScalar : linearizedRicciScalar P x =
      -(1 / 2 : ℝ) * minkowskiDalembertian (perturbationTrace P) x := by
    simp only [linearizedRicciScalar, ginvComp_minkowski, minkowski_row_contract, hRicci,
      flat_box_metric_trace P hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [linearizedEinstein_def, hRicci, hScalar, gComp_minkowski, trace_reverse_components,
    flat_box_sub_scaled _ _ _ (hP i j) hTrace]
  ring

end Coelestis.GeneralRelativity
