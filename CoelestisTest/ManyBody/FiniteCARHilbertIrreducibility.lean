import Coelestis.ManyBody.FiniteCARHilbertIrreducibility
import Coelestis.ManyBody.FiniteCARHilbertMultiplicity

/-! On the scalar Hilbert space the empty-mode representation has multiplicity one. -/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

private noncomputable def emptyFamily (_ : MajoranaIndex 0) : ℂ →L[ℂ] ℂ := 0

example :
    ∃ K : Submodule ℂ ℂ, IsClosed (K : Set ℂ) ∧
      Nonempty (ℂ ≃ₗᵢ[ℂ] PiLp 2 (fun _ : FockIndex 0 => K)) ∧
      ∃ k : K, k ≠ 0 ∧ ∀ w : K, ∃ z : ℂ, z • k = w := by
  have hEmpty (a : MajoranaIndex 0) : False := by
    rcases a with a | a <;> exact Fin.elim0 a
  have hStar (a) : star (emptyFamily a) = emptyFamily a := (hEmpty a).elim
  have hSquare (a) : emptyFamily a * emptyFamily a = 1 := (hEmpty a).elim
  have hAnti (a b) (h : a ≠ b) :
      emptyFamily a * emptyFamily b = -(emptyFamily b * emptyFamily a) := (hEmpty a).elim
  obtain ⟨K, hClosed, U, hU⟩ := finite_car_hilbert_multiplicity emptyFamily hStar hSquare hAnti
  refine ⟨K, hClosed, ⟨U⟩, (finite_car_irreducible_iff_multiplicity_one
    emptyFamily hStar hSquare hAnti K U hU).mp ?_⟩
  intro S _ _
  by_cases hBot : S = ⊥
  · exact Or.inl hBot
  · right
    obtain ⟨x, hxS, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
    rw [eq_top_iff]
    intro y _
    have hy := S.smul_mem (y / x) hxS
    simpa only [smul_eq_mul, div_mul_cancel₀ _ hx] using hy

end Coelestis.ManyBody
