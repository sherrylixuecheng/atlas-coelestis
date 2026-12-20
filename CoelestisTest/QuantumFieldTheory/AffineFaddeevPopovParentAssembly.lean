import Coelestis.QuantumFieldTheory.AffineFaddeevPopovParentAssembly
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory
example : ∃! x : ℝ, x + 3 = 0 := affine_faddeevPopov_unique_slice (LinearEquiv.refl ℝ ℝ) 3
end Coelestis.QuantumFieldTheory
