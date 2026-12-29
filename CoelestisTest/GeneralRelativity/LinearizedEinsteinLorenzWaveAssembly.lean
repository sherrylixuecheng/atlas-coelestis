import Coelestis.GeneralRelativity.LinearizedEinsteinLorenzWaveAssembly
import Mathlib.Tactic

/-! # GR-09 · Sign of the actual curvature for a quadratic-time perturbation -/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.Metrics.Conformal
  GeneralRelativity.CoordinateMetric Coelestis.GeneralRelativity SpaceTime minkowskiMatrix
open scoped ContDiff

local notation "I" => Fin 1 ⊕ Fin 3
local notation "X" => SpaceTime 3
local notation "τ" => (Sum.inl (0 : Fin 1) : I)
local notation "a" => (Sum.inr (0 : Fin 3) : I)

private noncomputable def quadraticTraceReverse : MetricPerturbation 3 where
  h x := covTensorOfComp (fun i j => if i = a ∧ j = a then (x τ) ^ 2 else 0)
  symm x := covTensorOfComp_symm _ (by intro i j; simp [and_comm])

private lemma quadratic_component (i j : I) :
    (fun x => quadraticTraceReverse.hComp x i j) =
      fun x => if i = a ∧ j = a then (x τ) ^ 2 else 0 := by
  funext x
  simp [quadraticTraceReverse, MetricPerturbation.hComp]

private lemma time_square_partial (μ : I) :
    ∂_ μ (fun x : X => (x τ) ^ 2) = fun x => if μ = τ then 2 * x τ else 0 := by
  have h : Differentiable ℝ (fun x : X => x τ) := (Lorentz.Vector.coordCLM τ).differentiable
  funext x
  simp only [pow_two]
  rw [SpaceTime.deriv_eq, fderiv_fun_mul (h x) (h x)]
  change x τ * ∂_ μ (fun y : X => y τ) x + x τ * ∂_ μ (fun y : X => y τ) x = _
  rw [SpaceTime.deriv_coord]
  split_ifs <;> simp only [Pi.one_apply, Pi.zero_apply] <;> ring

private lemma time_square_second (μ : I) (x : X) :
    ∂_ μ (∂_ μ (fun x : X => (x τ) ^ 2)) x = if μ = τ then 2 else 0 := by
  rw [time_square_partial]
  by_cases hμ : μ = τ
  · subst μ
    simp only [ite_true]
    have h : DifferentiableAt ℝ (fun y : X => y τ) x :=
      (Lorentz.Vector.coordCLM τ).differentiableAt
    rw [SpaceTime.deriv_eq, fderiv_const_mul h]
    change 2 * ∂_ τ (fun y : X => y τ) x = 2
    simp [SpaceTime.deriv_coord]
  · simp [hμ, SpaceTime.deriv_const]

/-- An actual symmetric trace-reversed perturbation with the sole spatial
component `h̄₁₁=t²` is in Lorenz gauge and yields `G⁽¹⁾₁₁=−1` under the
implemented Minkowski signature. -/
example : linearizedEinstein quadraticTraceReverse.traceReversed 0 a a = -1 := by
  have hBar (i j : I) : ContDiff ℝ 2 (fun x => quadraticTraceReverse.hComp x i j) := by
    rw [quadratic_component]
    by_cases hij : i = a ∧ j = a
    · simp only [hij]
      exact (Lorentz.Vector.coordCLM τ).contDiff.pow 2
    · simp only [hij, ite_false]
      exact contDiff_const
  have hTrace : ContDiff ℝ 2 (perturbationTrace quadraticTraceReverse) := by
    rw [show perturbationTrace quadraticTraceReverse =
      (fun x => ∑ i : I, ∑ j : I, η i j * quadraticTraceReverse.hComp x i j) from by
      funext x
      simp only [perturbationTrace_def, ginvComp_minkowski]]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul (hBar i j)
  have hP (i j : I) : ContDiff ℝ 2 (fun x => quadraticTraceReverse.traceReversed.hComp x i j) := by
    simp_rw [MetricPerturbation.hComp_traceReversed, gComp_minkowski]
    exact (hBar i j).sub (contDiff_const.mul hTrace)
  have hGauge (x : X) (j : I) : IsLorenzGauge quadraticTraceReverse.traceReversed x j := by
    simp only [IsLorenzGauge, lorenzDivergence_def, MetricPerturbation.traceReversed_involutive,
      ginvComp_minkowski]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    rw [quadratic_component]
    by_cases hij : i = a ∧ j = a
    · obtain ⟨rfl, rfl⟩ := hij
      by_cases hk : k = a
      · subst k
        simp [time_square_partial]
      · simp [minkowskiMatrix.off_diag_zero (Ne.symm hk)]
    · simp [hij, SpaceTime.deriv_const]
  have hWave : minkowskiDalembertian (fun y : X => (y τ) ^ 2) 0 = 2 := by
    have hRow (i : I) :
        (∑ j : I, η i j * ∂_ i (∂_ j (fun y : X => (y τ) ^ 2)) 0) =
          η i i * ∂_ i (∂_ i (fun y : X => (y τ) ^ 2)) 0 := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        simp [minkowskiMatrix.off_diag_zero hji.symm]
      · simp
    simp only [minkowskiDalembertian_def, ginvComp_minkowski, hRow, time_square_second,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inl_0_inl_0, one_mul]
  rw [linearized_einstein_lorenz_wave _ hP hGauge, MetricPerturbation.traceReversed_involutive,
    quadratic_component]
  simp only [true_and, ite_true]
  rw [hWave]
  norm_num
