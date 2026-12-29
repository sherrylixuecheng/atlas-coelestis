import CoelestisStatements.Elasticity.EshelbyKelvinScalarKernelJets
import LiebThirring.Analysis.FundamentalSolutionIntegrability

/-! # EA-14 · Local integrability of the differentiated scalar Kelvin kernels -/

set_option autoImplicit false

open LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The inverse-square singularity is locally integrable in three Euclidean dimensions. -/
theorem eshelby_inverse_square_locallyIntegrable (x : Position) :
    LocallyIntegrable (fun y : Position => ‖x - y‖⁻¹ ^ 2) := by
  sorry

/-- The first Newtonian and third radius derivative kernels are locally volume-integrable. -/
theorem eshelby_kelvin_odd_scalar_jets_locallyIntegrable (x : Position) (i j k : Fin 3) :
    LocallyIntegrable (fun y => eshelbyKelvinNewtonFirst i (ofLp (x - y))) ∧
      LocallyIntegrable (fun y => eshelbyKelvinRadiusThird i j k (ofLp (x - y))) := by
  sorry

end Coelestis.Elasticity
