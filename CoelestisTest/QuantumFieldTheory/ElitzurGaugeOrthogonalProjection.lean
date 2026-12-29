import CoelestisStatements.QuantumFieldTheory.ElitzurGaugeOrthogonalProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-! QF-29 · Exact squared-error decomposition on a two-configuration gauge orbit. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private abbrev Link := Multiplicative (ZMod 2)

local instance : Fintype Link := inferInstanceAs (Fintype (Fin 2))

private noncomputable def tiltedLink (x : Link) : ℝ :=
  if (show Fin 2 from x) = 0 then 4 else 2

private theorem tiltedLink_average (x : Link) : localGaugeAverage Link tiltedLink x = 3 := by
  have hsum : (∑ g : Link, tiltedLink (g • x)) = 6 := by
    calc
      _ = ∑ g : Link, tiltedLink g :=
        Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
      _ = 6 := by
        change (∑ g : Fin 2, tiltedLink g) = 6
        norm_num [Fin.sum_univ_two, tiltedLink]
  unfold localGaugeAverage
  rw [hsum]
  change (6 : ℝ) / (Fintype.card (Fin 2) : ℝ) = 3
  norm_num

example (B : Link → ℝ) (hInv : ∀ g x : Link, B (g • x) = B x) :
    (∑ x, (tiltedLink x - B x) ^ 2) = 2 ↔ B = fun _ => 3 := by
  have h := (local_gauge_average_unique_approximation (fun _ : Link => 1) tiltedLink B
    (fun _ _ => rfl) (fun _ => one_pos) hInv).2
  have hLoss : (∑ x : Link, (tiltedLink x - 3) ^ 2) = 2 := by
    change (∑ x : Fin 2, (tiltedLink x - 3) ^ 2) = 2
    norm_num [Fin.sum_univ_two, tiltedLink]
  simp only [tiltedLink_average, one_mul, hLoss] at h
  have hAverage : localGaugeAverage Link tiltedLink = fun _ => 3 := funext tiltedLink_average
  rw [hAverage] at h
  exact ⟨fun hEq => h.mp hEq.symm, fun hEq => (h.mpr hEq).symm⟩

end Coelestis.QuantumFieldTheory
