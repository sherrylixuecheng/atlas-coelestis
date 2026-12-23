import CoelestisStatements.Biochemistry.MetabolicControl
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# BC-14 · Metabolic control analysis connectivity theorems (statements)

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

Not covered: networks with conservation relations (link-matrix generalization of Reder), existence
and differentiability of the steady branch (assumed), dynamic stability, the matrix form
`C · E = I` of the summation and connectivity theorems combined, and response coefficients of
external effectors.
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
  sorry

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
  sorry

end

end Coelestis.Biochemistry
