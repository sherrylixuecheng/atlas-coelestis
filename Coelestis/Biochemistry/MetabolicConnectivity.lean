import Coelestis.Biochemistry.MetabolicControl
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# BC-14 · Metabolic control analysis connectivity theorems

Same rate law as BC-06 (`CoelestisStatements.Biochemistry.MetabolicControl`): finitely many
reactions `ι` and metabolites `μ`, the rate of reaction `i` at capacities `e` and concentrations
`x` is `e i * turnover x i`, and `N : Matrix μ ι ℝ` is the stoichiometric matrix. The
control coefficients are BC-06's `metabolicControlCoefficient`. The scaled elasticity of rate `i`
with respect to metabolite `k` at fixed capacities is
`ε^i_k = (x k / v_i) ∂v_i/∂x_k` (`metabolicElasticity`).

Hypotheses, each explicit:
* `hBalance`: the steady-state map `steady` balances the network for all capacities near the
  reference `e` (implied by BC-06's `IsMetabolicSteadyBranch`);
* `hSteady`, `hTurnover`: `steady` is differentiable at `e`, and `turnover` at `steady e`;
* `hRates`: every steady reaction rate is nonzero at the reference point, so all elasticities are
  normalized by a nonzero rate;
* `hJacobian`: the linearized balance `w ↦ N (e ⊙ (D turnover) w)` is injective on all
  concentration perturbations. This is the "no conserved moieties" case: the reduced Jacobian
  is nonsingular.

Conclusions for every metabolite `k` (the connectivity theorems of Kacser and Burns and of
Westerhoff and Chen):
* flux connectivity `∑ᵢ C^{J_j}_i ε^i_k = 0` for each steady flux `J_j`;
* concentration connectivity `∑ᵢ C^{S_m}_i ε^i_k = −δ_{mk}` for each steady concentration
  `S_m ≠ 0`.

Version: finite-dimensional local (implicit-function) version. The proof perturbs the capacities
along `δe_i = −(e_i / v_i) ∂v_i/∂x_k`, which leaves every rate unchanged to first order when
`x_k` moves by one unit. Injectivity forces the steady state to follow exactly that move.

Proof sketch: the balance `N v(a, steady a) = 0` holds near `e`, so its derivative vanishes; by
the chain and product rules this is `N (h ⊙ turnover(x) + e ⊙ D turnover (D steady h)) = 0` for
every capacity perturbation `h`. Both sums collapse by linearity to the derivative of the
observable along `h*_i = e_i ∂_k turnover_i / turnover_i`, and the balance at `−h*` with
injectivity gives `D steady h* = −δ_k`.

Not covered: networks with conservation relations (link-matrix generalization of Reder), existence
and differentiability of the steady branch (assumed), dynamic stability, the matrix form
`C · E = I` of the summation and connectivity theorems combined, and response coefficients of
external effectors.

Catalogue: connectivity theorems of metabolic control analysis (BC-06 setting); not yet
registered. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Biochemistry

open Filter
open scoped BigOperators Topology

noncomputable section

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- Scaled elasticity `ε^i_k = (x k / v_i) ∂v_i/∂x_k` of the rate of reaction `i` with respect to
metabolite `k`, at fixed capacities `e`. -/
def metabolicElasticity (turnover : (μ → ℝ) → ι → ℝ) (e : ι → ℝ) (x : μ → ℝ) (i : ι) (k : μ) :
    ℝ :=
  (x k / metabolicRates turnover e x i) *
    fderiv ℝ (fun y => metabolicRates turnover e y i) x (Pi.single k 1)

/-! ### Linearized balance (proof-only) -/

/-- Derivative at `e` of the steady rates `a ↦ v(a, steady a)`. -/
private def balanceDeriv (turnover : (μ → ℝ) → ι → ℝ) (steady : (ι → ℝ) → μ → ℝ)
    (e : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    e i • (ContinuousLinearMap.proj i).comp
        ((fderiv ℝ turnover (steady e)).comp (fderiv ℝ steady e)) +
      turnover (steady e) i • ContinuousLinearMap.proj i

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
private theorem balanceDeriv_apply (turnover : (μ → ℝ) → ι → ℝ) (steady : (ι → ℝ) → μ → ℝ)
    (e h : ι → ℝ) (i : ι) :
    balanceDeriv turnover steady e h i =
      e i * fderiv ℝ turnover (steady e) (fderiv ℝ steady e h) i + turnover (steady e) i * h i := by
  simp [balanceDeriv]

omit [DecidableEq ι] [DecidableEq μ] in
private theorem hasFDerivAt_steadyRates {turnover : (μ → ℝ) → ι → ℝ}
    {steady : (ι → ℝ) → μ → ℝ} {e : ι → ℝ}
    (hSteady : DifferentiableAt ℝ steady e)
    (hTurnover : DifferentiableAt ℝ turnover (steady e)) :
    HasFDerivAt (fun a => metabolicRates turnover a (steady a))
      (balanceDeriv turnover steady e) e := by
  have hComp := hTurnover.hasFDerivAt.comp e hSteady.hasFDerivAt
  refine (hasFDerivAt_pi (φ := fun i a => a i * turnover (steady a) i)).2 fun i => ?_
  exact (hasFDerivAt_apply i e).mul (hasFDerivAt_pi'.1 hComp i)

omit [DecidableEq ι] [DecidableEq μ] in
/-- The linearized balance: every capacity perturbation keeps `N v = 0` to first order. -/
private theorem mulVec_balanceDeriv {N : Matrix μ ι ℝ} {turnover : (μ → ℝ) → ι → ℝ}
    {steady : (ι → ℝ) → μ → ℝ} {e : ι → ℝ}
    (hBalance : ∀ᶠ a in 𝓝 e, N.mulVec (metabolicRates turnover a (steady a)) = 0)
    (hSteady : DifferentiableAt ℝ steady e)
    (hTurnover : DifferentiableAt ℝ turnover (steady e)) (h : ι → ℝ) :
    N.mulVec (balanceDeriv turnover steady e h) = 0 := by
  let L : (ι → ℝ) →L[ℝ] (μ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)
  have hL : ∀ y, L y = N.mulVec y := fun y => by
    simp [L, LinearMap.coe_toContinuousLinearMap']
  have hComp : HasFDerivAt (fun a => N.mulVec (metabolicRates turnover a (steady a)))
      (L.comp (balanceDeriv turnover steady e)) e := by
    have := L.hasFDerivAt.comp e (hasFDerivAt_steadyRates hSteady hTurnover)
    simpa only [Function.comp_def, hL] using this
  have hZero : HasFDerivAt (fun a => N.mulVec (metabolicRates turnover a (steady a)))
      (0 : (ι → ℝ) →L[ℝ] (μ → ℝ)) e :=
    (hasFDerivAt_const (0 : μ → ℝ) e).congr_of_eventuallyEq hBalance
  have hEq := congrArg (fun A : (ι → ℝ) →L[ℝ] (μ → ℝ) => A h) (hComp.unique hZero)
  simpa [hL] using hEq

omit [Fintype ι] [DecidableEq ι] in
private theorem metabolicElasticity_eq {turnover : (μ → ℝ) → ι → ℝ} {e : ι → ℝ}
    {x : μ → ℝ} (hTurnover : DifferentiableAt ℝ turnover x) (i : ι) (k : μ) :
    metabolicElasticity turnover e x i k =
      (x k / metabolicRates turnover e x i) *
        (e i * fderiv ℝ turnover x (Pi.single k 1) i) := by
  have hRate : HasFDerivAt (fun y => e i * turnover y i)
      (e i • (ContinuousLinearMap.proj i).comp (fderiv ℝ turnover x)) x :=
    (hasFDerivAt_pi'.1 hTurnover.hasFDerivAt i).const_mul (e i)
  change (x k / metabolicRates turnover e x i) * fderiv ℝ (fun y => e i * turnover y i) x
    (Pi.single k 1) = _
  rw [hRate.fderiv]
  simp

omit [DecidableEq μ] in
/-- Linearity collapses the weighted control sum to one directional derivative. -/
private theorem weighted_control_sum (φ : (ι → ℝ) →L[ℝ] ℝ) (e v w : ι → ℝ) (F c : ℝ) :
    ∑ i, (e i / F) * φ (Pi.single i 1) * ((c / v i) * w i) =
      (c / F) * φ (fun i => e i * w i / v i) := by
  have hCoordinates : (fun i => e i * w i / v i) =
      ∑ i, (e i * w i / v i) • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hCoordinates, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The steady state follows a unit move of metabolite `k` under the compensating perturbation. -/
private theorem steady_response {N : Matrix μ ι ℝ} {turnover : (μ → ℝ) → ι → ℝ}
    {steady : (ι → ℝ) → μ → ℝ} {e : ι → ℝ} (k : μ)
    (hBalance : ∀ᶠ a in 𝓝 e, N.mulVec (metabolicRates turnover a (steady a)) = 0)
    (hSteady : DifferentiableAt ℝ steady e)
    (hTurnover : DifferentiableAt ℝ turnover (steady e))
    (hRates : ∀ i, metabolicRates turnover e (steady e) i ≠ 0)
    (hJacobian : ∀ w : μ → ℝ,
      N.mulVec (fun i => e i * fderiv ℝ turnover (steady e) w i) = 0 → w = 0) :
    fderiv ℝ steady e (fun i => e i * fderiv ℝ turnover (steady e) (Pi.single k 1) i /
        turnover (steady e) i) = -Pi.single k 1 := by
  set T' := fderiv ℝ turnover (steady e)
  set S' := fderiv ℝ steady e
  set hStar : ι → ℝ := fun i => e i * T' (Pi.single k 1) i / turnover (steady e) i
  have hTurn : ∀ i, turnover (steady e) i ≠ 0 := fun i =>
    right_ne_zero_of_mul (hRates i)
  have hMove : (fun i => e i * T' (S' (-hStar) - Pi.single k 1) i) =
      balanceDeriv turnover steady e (-hStar) := by
    ext i
    rw [balanceDeriv_apply]
    simp only [map_sub, Pi.sub_apply, Pi.neg_apply, hStar]
    field_simp [hTurn i]
    ring
  have hZero := hJacobian _ (hMove ▸ mulVec_balanceDeriv hBalance hSteady hTurnover (-hStar))
  rw [sub_eq_zero, map_neg] at hZero
  rw [← neg_neg (S' hStar), hZero]

/-- **Flux connectivity.** Flux control coefficients weighted by the elasticities with respect
to any one metabolite sum to zero. -/
theorem metabolic_flux_connectivity (N : Matrix μ ι ℝ) (turnover : (μ → ℝ) → ι → ℝ)
    (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) (j : ι) (k : μ)
    (hBalance : ∀ᶠ a in 𝓝 e, N.mulVec (metabolicRates turnover a (steady a)) = 0)
    (hSteady : DifferentiableAt ℝ steady e)
    (hTurnover : DifferentiableAt ℝ turnover (steady e))
    (hRates : ∀ i, metabolicRates turnover e (steady e) i ≠ 0)
    (hJacobian : ∀ w : μ → ℝ,
      N.mulVec (fun i => e i * fderiv ℝ turnover (steady e) w i) = 0 → w = 0) :
    ∑ i, metabolicControlCoefficient (fun a => metabolicRates turnover a (steady a) j) e i *
      metabolicElasticity turnover e (steady e) i k = 0 := by
  have hDiff : HasFDerivAt (fun a => metabolicRates turnover a (steady a) j)
      ((ContinuousLinearMap.proj j).comp (balanceDeriv turnover steady e)) e :=
    hasFDerivAt_pi'.1 (hasFDerivAt_steadyRates hSteady hTurnover) j
  have hTurn : ∀ i, turnover (steady e) i ≠ 0 := fun i =>
    right_ne_zero_of_mul (hRates i)
  have hCap : ∀ i, e i ≠ 0 := fun i => left_ne_zero_of_mul (hRates i)
  simp only [metabolicControlCoefficient, metabolicElasticity_eq hTurnover]
  rw [weighted_control_sum, hDiff.fderiv]
  have hStar : (fun i => e i * (e i * fderiv ℝ turnover (steady e) (Pi.single k 1) i) /
      metabolicRates turnover e (steady e) i) =
      fun i => e i * fderiv ℝ turnover (steady e) (Pi.single k 1) i / turnover (steady e) i := by
    ext i
    simp only [metabolicRates]
    field_simp [hCap i, hTurn i]
  rw [hStar]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    balanceDeriv_apply, steady_response k hBalance hSteady hTurnover hRates hJacobian, map_neg,
    Pi.neg_apply]
  field_simp [hTurn j]
  ring

/-- **Concentration connectivity.** Concentration control coefficients weighted by the
elasticities with respect to metabolite `k` sum to `−δ_{mk}`. -/
theorem metabolic_concentration_connectivity (N : Matrix μ ι ℝ)
    (turnover : (μ → ℝ) → ι → ℝ) (steady : (ι → ℝ) → μ → ℝ) (e : ι → ℝ) (m k : μ)
    (hBalance : ∀ᶠ a in 𝓝 e, N.mulVec (metabolicRates turnover a (steady a)) = 0)
    (hSteady : DifferentiableAt ℝ steady e)
    (hTurnover : DifferentiableAt ℝ turnover (steady e))
    (hRates : ∀ i, metabolicRates turnover e (steady e) i ≠ 0)
    (hJacobian : ∀ w : μ → ℝ,
      N.mulVec (fun i => e i * fderiv ℝ turnover (steady e) w i) = 0 → w = 0)
    (hConc : steady e m ≠ 0) :
    ∑ i, metabolicControlCoefficient (fun a => steady a m) e i *
      metabolicElasticity turnover e (steady e) i k = -(if m = k then 1 else 0) := by
  have hDiff : HasFDerivAt (fun a => steady a m)
      ((ContinuousLinearMap.proj m).comp (fderiv ℝ steady e)) e :=
    hasFDerivAt_pi'.1 hSteady.hasFDerivAt m
  have hTurn : ∀ i, turnover (steady e) i ≠ 0 := fun i =>
    right_ne_zero_of_mul (hRates i)
  have hCap : ∀ i, e i ≠ 0 := fun i => left_ne_zero_of_mul (hRates i)
  simp only [metabolicControlCoefficient, metabolicElasticity_eq hTurnover]
  rw [weighted_control_sum, hDiff.fderiv]
  have hStar : (fun i => e i * (e i * fderiv ℝ turnover (steady e) (Pi.single k 1) i) /
      metabolicRates turnover e (steady e) i) =
      fun i => e i * fderiv ℝ turnover (steady e) (Pi.single k 1) i / turnover (steady e) i := by
    ext i
    simp only [metabolicRates]
    field_simp [hCap i, hTurn i]
  rw [hStar]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    steady_response k hBalance hSteady hTurnover hRates hJacobian, Pi.neg_apply, Pi.single_apply]
  split_ifs with hEq
  · subst hEq
    field_simp [hConc]
  · simp

end

end Coelestis.Biochemistry
