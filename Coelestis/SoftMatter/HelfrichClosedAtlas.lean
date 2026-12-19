import Coelestis.SoftMatter.HelfrichPatchStokes
import Coelestis.SoftMatter.PolyhedralGaussBonnet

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
  let turnIntegral (f : F) (i : Fin 4) := ∫ t in (0 : ℝ)..1, (p f).turn i t
  let edgeTurn (q : E × Fin 2) := turnIntegral (side q).1 (side q).2
  have opposite (e : E) : edgeTurn (e, 1) = -edgeTurn (e, 0) := by
    unfold edgeTurn turnIntegral
    simp_rw [hglue]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
      sub_self, sub_zero]
  have no_boundary : (∑ f, ∑ i, turnIntegral f i) = 0 := by
    calc
      _ = ∑ q : E × Fin 2, edgeTurn q := by
        rw [← Fintype.sum_prod_type (fun q : F × Fin 4 => turnIntegral q.1 q.2)]
        exact (side.sum_comp _).symm
      _ = 0 := by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, opposite, add_neg_cancel, sum_const_zero]
  have corners : (∑ f, ∑ i, (p f).corner i) = (Fintype.card V : ℝ) * (2 * Real.pi) := by
    let weight (v : V) (q : F × Fin 4) :=
      if vertex q.1 q.2 = v then (p q.1).corner q.2 else 0
    have count_corner (f : F) (i : Fin 4) : (∑ v, weight v (f,i)) = (p f).corner i := by
      simp [weight]
    have around_vertex (v : V) : (∑ q, weight v q) = 2 * Real.pi :=
      (Fintype.sum_prod_type (weight v)).trans (hv v)
    calc
      _ = ∑ f, ∑ i, ∑ v, weight v (f,i) := by simp only [count_corner]
      _ = ∑ q : F × Fin 4, ∑ v, weight v q :=
        (Fintype.sum_prod_type (fun q : F × Fin 4 => ∑ v, weight v q)).symm
      _ = ∑ v, ∑ q : F × Fin 4, weight v q := sum_comm
      _ = _ := by simp only [around_vertex, sum_const, card_univ, nsmul_eq_mul]
  have e_double : Fintype.card E = 2 * Fintype.card F := by
    have h := Fintype.card_congr side
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    omega
  have total : (∑ f, (p f).total) = (Fintype.card V : ℝ) * (2 * Real.pi) -
      (Fintype.card F : ℝ) * (2 * Real.pi) := by
    calc
      _ = (∑ f, (p f).total) + (∑ f, ∑ i, turnIntegral f i) := by rw [no_boundary, add_zero]
      _ = ∑ f, ((p f).total + ∑ i, turnIntegral f i) := sum_add_distrib.symm
      _ = ∑ f, ((∑ i, (p f).corner i) - 2 * Real.pi) :=
        sum_congr rfl fun f _ => helfrich_patch_stokes _ (hp f)
      _ = _ := by rw [sum_sub_distrib, corners, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, total, e_double]
  push_cast
  ring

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
  have euler_same : (Fintype.card W : ℝ) - edges + Fintype.card T =
      (Fintype.card V : ℝ) - Fintype.card E + Fintype.card F := by exact_mod_cast hχ
  calc
    _ = κ * (2 * Real.pi * ((Fintype.card W : ℝ) - edges + Fintype.card T)) :=
      congrArg (κ * ·) (polyhedral_gauss_bonnet tri angle edges hA hI)
    _ = κ * (2 * Real.pi * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F)) :=
      congrArg (fun c => κ * (2 * Real.pi * c)) euler_same
    _ = _ := (helfrich_closed_patch_energy p vertex side hp hv hglue κ).symm

end Coelestis.SoftMatter
