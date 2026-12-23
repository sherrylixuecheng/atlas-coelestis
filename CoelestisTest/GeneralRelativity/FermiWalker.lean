import Coelestis.GeneralRelativity.FermiWalker
import Lightlike.GR.Schwarzschild

/-!
# Tests for GR-24 · Fermi–Walker transport and Fermi normal coordinates

* **Inertial observer.** In Minkowski space `ℝ⁴` with `g = η`, the inertial worldline
  `τ ↦ (τ, 0, 0, 0)` with the constant coordinate tetrad satisfies every hypothesis of
  `IsFermiChart` with `Ω = 0` (non-vacuity witness), and `metric_firstDeriv` returns zero
  acceleration terms.
* **Uniformly accelerated observer.** In 1+1 Minkowski space the hyperbola
  `γ(τ) = (sinh τ, cosh τ)` has `u = (cosh τ, sinh τ)` with `g(u, u) = -1` and acceleration
  `a = (sinh τ, cosh τ)` with `g(a, a) = 1`: proper acceleration `1`, the known answer
  `|a| = 1/ρ` for the hyperbola of radius `ρ = 1`. Direct computation shows that `a` itself is
  Fermi–Walker transported (no Thomas rotation in one spatial dimension), and the theorems give
  that `u` is transported and `g(a, u) = 0`.
* **Rindler observer.** The Rindler metric `-(1 + α x)² dτ² + dx²` on `1 + α x > 0` is a Fermi
  chart along `x = 0` with a Fermi–Walker tetrad and acceleration `a = (0, α)` (non-vacuity
  witness with acceleration; Christoffel symbols computed from the definitions). The theorem's
  `∂_x g_{ττ} = -2 a_x = -2α` agrees with differentiating `-(1 + α x)²` directly.
-/

open Lightlike Matrix Real Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity.Test.FermiWalkerTests

/-! ## Inertial observer in Minkowski space -/

/-- The Minkowski metric `η` on `ℝ⁴`. -/
private def minkowski4 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun _ => eta 4

private theorem minkowski4_isCoordMetric : IsCoordMetric minkowski4 univ :=
  isCoordMetric_const (G := eta 4) (by simp [eta]) (eta_isUnit_det 4)

private theorem christoffel_minkowski4 (k i j : Fin 4) : christoffel minkowski4 k i j = fun _ => 0 :=
  christoffel_const (eta 4) k i j

private theorem worldlineAccel_inertial (τ : ℝ) :
    worldlineAccel minkowski4 fermiAxis τ = 0 := by
  rw [worldlineAccel_fermiAxis]
  funext k
  simp [christoffel_minkowski4]

/-- Non-vacuity witness: the inertial frame is a Fermi chart with `Ω = 0`. -/
private theorem inertial_isFermiChart : IsFermiChart minkowski4 univ univ 0 0 where
  coordMetric := minkowski4_isCoordMetric
  isOpen_param := isOpen_univ
  isPreconnected_param := isPreconnected_univ
  base_mem := mem_univ _
  axis_mem := fun _ _ => mem_univ _
  orthonormal_base := rfl
  tetrad_transport := fun j τ _ => by
    rw [worldlineCovD_const_coordBasisVec]
    funext k
    simp [fermiWalkerOp, worldlineAccel_inertial, christoffel_minkowski4, metricInner]
  rotation_antisymm := fun _ _ v w => by simp [metricInner]
  rotation_velocity := fun _ _ => by simp
  spatial_geodesic := fun _ _ ξ _ => Eventually.of_forall fun s μ => by
    simp [christoffel_minkowski4]

/-- Known answer: an inertial observer has no first-derivative terms, `∂_k g_{00} = 0`. -/
private theorem inertial_firstDeriv (k : Fin 4) (hk : k ≠ 0) :
    pd k (fun y => minkowski4 y 0 0) (fermiAxis 0) = 0 := by
  rw [(inertial_isFermiChart.metric_firstDeriv (mem_univ 0)).2.1 k hk,
    worldlineAccel_inertial]
  simp

/-! ## Uniformly accelerated observer in 1+1 dimensions -/

/-- The Minkowski metric `η = diag(-1, 1)` on `ℝ²`. -/
private def minkowski2 : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => eta 2

private theorem christoffel_minkowski2 (k i j : Fin 2) : christoffel minkowski2 k i j = fun _ => 0 :=
  christoffel_const (eta 2) k i j

/-- The hyperbola `γ(τ) = (sinh τ, cosh τ)`, proper-time parametrised. -/
private def accelHyperbola (τ : ℝ) : Fin 2 → ℝ := ![sinh τ, cosh τ]

private theorem worldlineVelocity_accelHyperbola (τ : ℝ) :
    worldlineVelocity accelHyperbola τ = ![cosh τ, sinh τ] := by
  funext k; fin_cases k <;> simp [worldlineVelocity, accelHyperbola]

private theorem worldlineAccel_accelHyperbola (τ : ℝ) :
    worldlineAccel minkowski2 accelHyperbola τ = ![sinh τ, cosh τ] := by
  have hv : worldlineVelocity accelHyperbola = fun τ => ![cosh τ, sinh τ] :=
    funext worldlineVelocity_accelHyperbola
  funext k
  simp only [worldlineAccel, worldlineCovD, christoffel_minkowski2, zero_mul,
    Finset.sum_const_zero, add_zero, hv]
  fin_cases k <;> simp

private theorem metricInner_eta2 (v w : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    metricInner minkowski2 x v w = -(v 0 * w 0) + v 1 * w 1 := by
  simp [metricInner, minkowski2, eta, etaDiag, Fin.sum_univ_two]

/-- `g(u, u) = -1`: the accelHyperbola is parametrised by proper time. -/
private theorem accelHyperbola_unit (τ : ℝ) :
    metricInner minkowski2 (accelHyperbola τ) (worldlineVelocity accelHyperbola τ)
      (worldlineVelocity accelHyperbola τ) = -1 := by
  rw [metricInner_eta2, worldlineVelocity_accelHyperbola]
  simp
  nlinarith [cosh_sq τ]

/-- Known answer: proper acceleration `g(a, a) = 1`. -/
private theorem accelHyperbola_accel_norm (τ : ℝ) :
    metricInner minkowski2 (accelHyperbola τ) (worldlineAccel minkowski2 accelHyperbola τ)
      (worldlineAccel minkowski2 accelHyperbola τ) = 1 := by
  rw [metricInner_eta2, worldlineAccel_accelHyperbola]
  simp
  nlinarith [cosh_sq τ]

/-- Known answer: the spatial direction `a(τ) = (sinh τ, cosh τ)` is Fermi–Walker transported. -/
private theorem accelHyperbola_accel_transported :
    IsFermiWalkerTransported minkowski2 accelHyperbola (fun τ => ![sinh τ, cosh τ]) univ := by
  intro τ _
  funext k
  simp only [fermiWalkerOp, worldlineAccel_accelHyperbola, worldlineVelocity_accelHyperbola,
    metricInner_eta2, worldlineCovD, christoffel_minkowski2, zero_mul, Finset.sum_const_zero,
    add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k
  · simp; linear_combination (-cosh τ) * cosh_sq τ
  · simp; linear_combination (-sinh τ) * cosh_sq τ

private theorem accelHyperbola_differentiable (τ : ℝ) (k : Fin 2) :
    DifferentiableAt ℝ (fun t => accelHyperbola t k) τ := by
  fin_cases k <;> simp [accelHyperbola]

private theorem accelHyperbola_velocity_differentiable (τ : ℝ) (k : Fin 2) :
    DifferentiableAt ℝ (fun t => worldlineVelocity accelHyperbola t k) τ := by
  simp only [worldlineVelocity_accelHyperbola]
  fin_cases k <;> simp

/-- The theorems applied: `u` is Fermi–Walker transported and `g(a, u) = 0`. -/
private theorem accelHyperbola_velocity_transported :
    IsFermiWalkerTransported minkowski2 accelHyperbola (worldlineVelocity accelHyperbola) univ ∧
      metricInner minkowski2 (accelHyperbola 0) (worldlineAccel minkowski2 accelHyperbola 0)
        (worldlineVelocity accelHyperbola 0) = 0 :=
  ⟨velocity_isFermiWalkerTransported (isCoordMetric_const (G := eta 2) (by simp [eta])
      (eta_isUnit_det 2)) isOpen_univ (fun _ _ => mem_univ _)
      (fun τ _ => accelHyperbola_differentiable τ)
      (fun τ _ => accelHyperbola_velocity_differentiable τ)
      (fun τ _ => accelHyperbola_unit τ),
    metricInner_accel_velocity (isCoordMetric_const (G := eta 2) (by simp [eta])
      (eta_isUnit_det 2)) isOpen_univ (fun _ _ => mem_univ _)
      (fun τ _ => accelHyperbola_differentiable τ)
      (fun τ _ => accelHyperbola_velocity_differentiable τ)
      (fun τ _ => accelHyperbola_unit τ) (mem_univ 0)⟩

/-! ## Rindler observer: a Fermi chart with acceleration -/

/-- Diagonal entries `(-(1 + α x)², 1)` of the Rindler metric in the chart `(τ, x)`. -/
private def rindlerD (α : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![-(1 + α * y 1) ^ 2, 1]

/-- The Rindler metric `-(1 + α x)² dτ² + dx²`: flat space seen by an observer with constant
proper acceleration `α`. -/
private def rindlerMetric (α : ℝ) (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal (rindlerD α y)

/-- The chart `1 + α x > 0`. -/
private def rindlerChart (α : ℝ) : Set (Fin 2 → ℝ) := {y | 0 < 1 + α * y 1}

private theorem rindlerChart_isOpen (α : ℝ) : IsOpen (rindlerChart α) :=
  isOpen_lt continuous_const (by fun_prop)

private theorem rindlerD_ne {α : ℝ} {y : Fin 2 → ℝ} (hy : y ∈ rindlerChart α) (i : Fin 2) :
    rindlerD α y i ≠ 0 := by
  have : 0 < 1 + α * y 1 := hy
  fin_cases i
  · simp [rindlerD]; exact this.ne'
  · simp [rindlerD]

private theorem rindlerMetric_isCoordMetric (α : ℝ) :
    IsCoordMetric (rindlerMetric α) (rindlerChart α) :=
  isCoordMetric_diagonal (rindlerD α) (rindlerChart_isOpen α)
    (fun i => by
      fin_cases i
      · simpa [rindlerD] using
          (by fun_prop : ContDiff ℝ ∞ fun y : Fin 2 → ℝ => -(1 + α * y 1) ^ 2).contDiffOn
      · simpa [rindlerD] using
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Fin 2 → ℝ => (1 : ℝ)) _))
    (fun _ hy i => rindlerD_ne hy i)

private theorem pd_rindler_lapse (α : ℝ) (y : Fin 2 → ℝ) (j : Fin 2) :
    pd j (fun y : Fin 2 → ℝ => -(1 + α * y 1) ^ 2) y =
      if j = 1 then -(2 * α * (1 + α * y 1)) else 0 := by
  have hd : HasDerivAt (fun x : ℝ => -(1 + α * x) ^ 2) (-(2 * α * (1 + α * y 1))) (y 1) := by
    have := ((((hasDerivAt_id' (y 1)).const_mul α).const_add 1).pow 2).neg
    convert this using 1
    norm_num
    ring
  have h : HasFDerivAt (fun y : Fin 2 → ℝ => -(1 + α * y 1) ^ 2) _ y :=
    hasFDerivAt_coord (n := 2) (1 : Fin 2) hd
  simp only [pd, h.fderiv]
  fin_cases j <;> simp

/-- Christoffel symbols of the Rindler metric: `Γ^0_{01} = Γ^0_{10} = α/(1 + α x)`,
`Γ^1_{00} = α (1 + α x)`, all others zero. -/
private theorem rindler_christoffel {α : ℝ} {y : Fin 2 → ℝ} (hy : y ∈ rindlerChart α) (k i j : Fin 2) :
    christoffel (rindlerMetric α) k i j y =
      if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then α / (1 + α * y 1)
      else if k = 1 ∧ i = 0 ∧ j = 0 then α * (1 + α * y 1)
      else 0 := by
  have hpos : 0 < 1 + α * y 1 := hy
  have e : christoffel (rindlerMetric α) k i j y = _ :=
    christoffel_diagonal (rindlerD α) y (fun i => rindlerD_ne hy i) k i j
  rw [e]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [rindlerD, pd_rindler_lapse, pd_const] <;> field_simp

private theorem fermiAxis_mem_rindlerChart (α τ : ℝ) : fermiAxis τ ∈ rindlerChart α := by
  simp [rindlerChart, fermiAxis]

private theorem rindler_accel (α τ : ℝ) :
    worldlineAccel (rindlerMetric α) fermiAxis τ = ![0, α] := by
  rw [worldlineAccel_fermiAxis]
  funext k
  rw [rindler_christoffel (fermiAxis_mem_rindlerChart α τ)]
  fin_cases k <;> simp [fermiAxis]

private theorem rindler_metric_axis (α τ : ℝ) : rindlerMetric α (fermiAxis τ) = eta 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rindlerMetric, rindlerD, fermiAxis, eta, etaDiag]

/-- Non-vacuity witness with acceleration: the Rindler chart is a Fermi chart along the observer
at `x = 0`, with a Fermi–Walker (non-rotating) tetrad. -/
private theorem rindler_isFermiChart (α : ℝ) :
    IsFermiChart (rindlerMetric α) (rindlerChart α) univ 0 0 where
  coordMetric := rindlerMetric_isCoordMetric α
  isOpen_param := isOpen_univ
  isPreconnected_param := isPreconnected_univ
  base_mem := mem_univ _
  axis_mem := fun τ _ => fermiAxis_mem_rindlerChart α τ
  orthonormal_base := rindler_metric_axis α 0
  tetrad_transport := fun j τ _ => by
    rw [worldlineCovD_const_coordBasisVec]
    funext k
    rw [rindler_christoffel (fermiAxis_mem_rindlerChart α τ)]
    simp only [fermiWalkerOp, rindler_accel, worldlineVelocity_fermiAxis, metricInner,
      rindler_metric_axis, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.zero_mulVec, add_zero]
    fin_cases j <;> fin_cases k <;>
      simp [fermiAxis, coordBasisVec, eta, etaDiag, Fin.sum_univ_two]
  rotation_antisymm := fun _ _ v w => by simp [metricInner]
  rotation_velocity := fun _ _ => by simp
  spatial_geodesic := fun τ _ ξ hξ => by
    have hc : ContinuousAt (fun s : ℝ => 1 + α * (fermiAxis (n := 2) τ + s • ξ) 1) 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have h0 : (0 : ℝ) < 1 + α * (fermiAxis (n := 2) τ + (0 : ℝ) • ξ) 1 := by simp [fermiAxis]
    filter_upwards [hc.eventually (lt_mem_nhds h0)] with s hs μ
    have hmem : fermiAxis τ + s • ξ ∈ rindlerChart α := hs
    simp only [rindler_christoffel hmem, Fin.sum_univ_two, hξ]
    fin_cases μ <;> simp

/-- Known answer: `∂_x g_{ττ} = -2α` on the observer's worldline, both from the theorem
(`-2 a_x`) and by differentiating `-(1 + α x)²` directly. -/
private theorem rindler_firstDeriv (α τ : ℝ) :
    pd 1 (fun y => rindlerMetric α y 0 0) (fermiAxis τ) = -2 * α ∧
      pd 1 (fun y : Fin 2 → ℝ => -(1 + α * y 1) ^ 2) (fermiAxis τ) = -2 * α := by
  constructor
  · rw [((rindler_isFermiChart α).metric_firstDeriv (mem_univ τ)).2.1 1 (by decide),
      rindler_accel]
    simp
  · rw [pd_rindler_lapse]; simp [fermiAxis]

end Coelestis.GeneralRelativity.Test.FermiWalkerTests
