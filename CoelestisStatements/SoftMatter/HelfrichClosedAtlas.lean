import CoelestisStatements.SoftMatter.HelfrichPatchStokes
import CoelestisStatements.SoftMatter.PolyhedralGaussBonnet

/-!
# PS-20 · Gaussian Helfrich energy on a closed quadrilateral atlas

The two incidences of every edge traverse it in opposite directions.
Their signed turning rates therefore cancel under parameter reversal.
Smooth vertices have a full angle of 2π. The result concerns the total
Gaussian term with constant modulus, not the mean-curvature energy.
A comparison with polyhedral triangulations uses only equality of Euler
characteristics; it does not imply local convergence of curvature.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.SoftMatter

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]

theorem helfrich_closed_patch_energy (p : F → HelfrichPatch)
    (vertex : F → Fin 4 → V) (side : (E × Fin 2) ≃ (F × Fin 4))
    (hp : ∀ f, (p f).Regular)
    (hv : ∀ v, (∑ f, ∑ j, if vertex f j = v then (p f).corner j else 0) = 2 * Real.pi)
    (hglue : ∀ e t,
      (p (side (e,1)).1).turn (side (e,1)).2 t =
        -(p (side (e,0)).1).turn (side (e,0)).2 (1-t)) (κ : ℝ) :
    (∑ f, κ * (p f).total) =
      κ * (2 * Real.pi * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F)) := by
  sorry

theorem helfrich_total_defect_transfer {W T : Type*} [Fintype W] [Fintype T] [DecidableEq W]
    (p : F → HelfrichPatch) (vertex : F → Fin 4 → V) (side : (E × Fin 2) ≃ (F × Fin 4))
    (hp : ∀ f, (p f).Regular)
    (hv : ∀ v, (∑ f, ∑ j, if vertex f j = v then (p f).corner j else 0) = 2 * Real.pi)
    (hglue : ∀ e t,
      (p (side (e,1)).1).turn (side (e,1)).2 t =
        -(p (side (e,0)).1).turn (side (e,0)).2 (1-t))
    (tri : T → Fin 3 → W) (angle : T → Fin 3 → ℝ) (edges : ℕ)
    (hA : ∀ f, ∑ j, angle f j = Real.pi) (hI : 3 * Fintype.card T = 2 * edges)
    (hχ : (Fintype.card W : ℤ) - edges + Fintype.card T =
      (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F) (κ : ℝ) :
    κ * (∑ v : W, (2 * Real.pi - ∑ f, ∑ j, if tri f j = v then angle f j else 0)) =
      ∑ f, κ * (p f).total := by
  sorry

end Coelestis.SoftMatter
