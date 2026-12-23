import CoelestisShared.Physlib.Relativity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Continuity of the spin–Lorentz map (SR-19)

The imported Pauli trace formula expresses each real matrix entry as the real
part of a polynomial in the SL(2,C) entries and their complex conjugates.
The group map is therefore continuous in the subspace topology.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C

noncomputable section

/-- The restricted Lorentz image varies continuously with the spin matrix. -/
theorem spin_lorentz_map_continuous :
    letI : TopologicalSpace SL(2, ℂ) :=
      TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance
    Continuous (fun M : SL(2, ℂ) => toRestrictedLorentzGroup M) := by
  letI : TopologicalSpace SL(2, ℂ) :=
    TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance
  have hM : Continuous (fun M : SL(2, ℂ) => M.1) := continuous_induced_dom
  have hC : Continuous (fun M : SL(2, ℂ) => M.1ᴴ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hEntry : Continuous (fun M : SL(2, ℂ) => M.1 j i) :=
      continuous_pi_iff.mp (continuous_pi_iff.mp hM j) i
    change Continuous (fun M : SL(2, ℂ) => (starRingEnd ℂ) (M.1 j i))
    exact Complex.continuous_conj.comp hEntry
  have hVal : Continuous (fun M : SL(2, ℂ) => (toLorentzGroup M).1) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    let F := fun M : SL(2, ℂ) =>
      (PauliMatrix.pauliSelfAdjoint' i).1 * (M.1 * (PauliMatrix.pauliSelfAdjoint' j).1 * M.1ᴴ)
    have hF : Continuous F := continuous_const.matrix_mul ((hM.matrix_mul continuous_const).matrix_mul hC)
    have hTrace : Continuous (fun M => Matrix.trace (F M)) :=
      continuous_finsetSum _ fun a _ => (continuous_apply a).comp ((continuous_apply a).comp hF)
    have h := Complex.continuous_re.comp (hTrace.div_const 2)
    convert h using 1
    funext M
    exact (congrArg Complex.re (toLorentzGroup_eq_trace M i j))
  exact (hVal.subtype_mk _).subtype_mk _

end

end Coelestis.SpecialRelativity
