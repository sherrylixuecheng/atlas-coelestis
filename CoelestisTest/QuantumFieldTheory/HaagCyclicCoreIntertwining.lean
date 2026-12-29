import Coelestis.QuantumFieldTheory.HaagCyclicCoreIntertwining

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private abbrev scalarCore : Submodule ℂ ℂ := ⊤

private def doubledField (_ : Bool) : scalarCore →ₗ[ℂ] scalarCore :=
  (2 : ℂ) • LinearMap.id

private def scalarVacuum : scalarCore := ⟨1, Submodule.mem_top⟩

-- Applying the field twice to the scalar vacuum gives four.
example : ∃ word : List Bool,
    ((word.foldr (fun i x ↦ doubledField i x) scalarVacuum : scalarCore) : ℂ) = 4 := by
  refine ⟨[false, true], ?_⟩
  change (2 : ℂ) * (2 * 1) = 4
  norm_num

private theorem scalarCyclic :
    Dense (haagCoreWordSpan scalarCore doubledField scalarVacuum : Set ℂ) := by
  have hOne : (1 : ℂ) ∈ haagCoreWordSpan scalarCore doubledField scalarVacuum :=
    Submodule.subset_span ⟨[], rfl⟩
  intro x
  apply subset_closure
  simpa using (haagCoreWordSpan scalarCore doubledField scalarVacuum).smul_mem x hOne

-- The hypotheses are realized on the scalar core; transport by minus the
-- identity between the two trivial spatial actions gives a scalar vacuum multiple.
example : ∃ z : ℂ, -(1 : ℂ) = z • (1 : ℂ) := by
  let V (_ : Unit) := LinearIsometryEquiv.refl ℂ ℂ
  have hIff := haag_cyclic_core_spatial_iff_vacuum_line scalarCore scalarCore
    doubledField doubledField (LinearIsometryEquiv.neg ℂ) (fun (_ : Unit) i ↦ i)
    V V scalarVacuum 1
    (fun _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ Submodule.mem_top)
    (by intro i x; change -(2 * (x : ℂ)) = 2 * -(x : ℂ); ring)
    (by intro s i x; rfl) (by intro s i x; rfl)
    (by intro s; rfl) (by intro s; rfl)
    (fun y _ ↦ ⟨y, by simp⟩) scalarCyclic
  exact hIff.mp (by intro s x; rfl)

end Coelestis.QuantumFieldTheory
