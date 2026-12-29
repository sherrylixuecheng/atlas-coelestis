import Physlib.SpaceAndTime.Space.Module
import Mathlib.Topology.Path

/-!
# Boundary loop of a parametrized square

For a continuous map `surface : ℝ → ℝ → Space 3`, `squareBoundaryLoop` is the closed path through
the images of the four edges of the unit square `[0,1]²`, traversed counterclockwise in the
parameter plane: `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)`. With the normal `∂ₛΣ × ∂ₜΣ`, this is
the orientation of Stokes' theorem. `edgePath` turns a continuous curve `c : ℝ → Space 3` into the
path `t ↦ c t` on `[0,1]`.

These definitions carry continuity proofs (with one proved lemma, `squareBoundaryLoop_mem_range`), so they live in `CoelestisShared/` and are shared by the
EL-17 proof and statement modules (`Electromagnetism.BiotSavartStokes`).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Shared

/-- The path `t ↦ c t` for `t ∈ [0,1]`. -/
def edgePath (c : ℝ → Space 3) (hc : Continuous c) : Path (c 0) (c 1) where
  toFun t := c t
  continuous_toFun := hc.comp continuous_subtypeVal
  source' := rfl
  target' := rfl

/-- The boundary of the parametrized unit square, counterclockwise in the parameter plane:
bottom edge `s ↦ Σ(s,0)`, right edge `t ↦ Σ(1,t)`, top edge `s ↦ Σ(s,1)` reversed and left edge
`t ↦ Σ(0,t)` reversed. -/
noncomputable def squareBoundaryLoop (surface : ℝ → ℝ → Space 3)
    (hSurf : Continuous fun p : ℝ × ℝ => surface p.1 p.2) : Path (surface 0 0) (surface 0 0) :=
  (((edgePath (fun s => surface s 0) (hSurf.comp (continuous_id.prodMk continuous_const))).trans
    (edgePath (fun t => surface 1 t) (hSurf.comp (continuous_const.prodMk continuous_id)))).trans
    (edgePath (fun s => surface s 1) (hSurf.comp (continuous_id.prodMk continuous_const))).symm).trans
    (edgePath (fun t => surface 0 t) (hSurf.comp (continuous_const.prodMk continuous_id))).symm

/-- Every point of the boundary loop is a value of the surface. -/
theorem squareBoundaryLoop_mem_range (surface : ℝ → ℝ → Space 3)
    (hSurf : Continuous fun p : ℝ × ℝ => surface p.1 p.2) (t : unitInterval) :
    ∃ s u : ℝ, squareBoundaryLoop surface hSurf t = surface s u := by
  have h : squareBoundaryLoop surface hSurf t ∈ Set.range (squareBoundaryLoop surface hSurf) :=
    ⟨t, rfl⟩
  simp only [squareBoundaryLoop, Path.trans_range, Path.symm_range, Set.mem_union] at h
  rcases h with ((⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, hr⟩) | ⟨r, hr⟩
  · exact ⟨r, 0, hr.symm⟩
  · exact ⟨1, r, hr.symm⟩
  · exact ⟨r, 1, hr.symm⟩
  · exact ⟨0, r, hr.symm⟩

end Coelestis.Shared
