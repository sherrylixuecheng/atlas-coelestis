import Coelestis.Spectroscopy.TRKDiscreteSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! A two-level model with a nonzero position transition that exhausts the normalized sum
from its ground state. The commutator identity is required at that state only. -/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

private abbrev State := EuclideanSpace ℂ (Fin 2)

private noncomputable def b : HilbertBasis (Fin 2) ℂ State :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis

private noncomputable def coupling (i j : Fin 2) : State →ₗ[ℂ] State :=
  (innerSL ℂ (b j)).toLinearMap.smulRight (b i)

private theorem coupling_apply (i j : Fin 2) (v : State) :
    coupling i j v = inner ℂ (b j) v • b i := rfl

private theorem coupling_basis (i j k : Fin 2) :
    coupling i j (b k) = if j = k then b i else 0 := by
  rw [coupling_apply]
  split_ifs with h
  · subst k
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one j]
    simp
  · rw [b.orthonormal.inner_eq_zero h, zero_smul]

private theorem coupling_adjoint (i j : Fin 2) (v w : State) :
    inner ℂ (coupling i j v) w = inner ℂ v (coupling j i w) := by
  simp only [coupling_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private noncomputable def H : State →ₗ.[ℂ] State := (coupling 1 1).toPMap ⊤
private noncomputable def X : State →ₗ.[ℂ] State := (coupling 0 1 + coupling 1 0).toPMap ⊤

private theorem H_apply (v : H.domain) : H v = coupling 1 1 v := rfl

private theorem X_apply (v : X.domain) : X v = coupling 0 1 v + coupling 1 0 v := rfl

private theorem hH : H.IsFormalAdjoint H := by
  intro v w
  exact coupling_adjoint 1 1 v w

private theorem hX : X.IsFormalAdjoint X := by
  intro v w
  change inner ℂ (coupling 0 1 v + coupling 1 0 v) w =
    inner ℂ (v : State) (coupling 0 1 w + coupling 1 0 w)
  rw [inner_add_left, inner_add_right, coupling_adjoint 0 1, coupling_adjoint 1 0, add_comm]

private def e (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private theorem hb (i : Fin 2) : b i ∈ H.domain := Submodule.mem_top

private theorem he (i : Fin 2) : H ⟨b i, hb i⟩ = (e i : ℂ) • b i := by
  change coupling 1 1 (b i) = (e i : ℂ) • b i
  fin_cases i <;> norm_num [e, coupling_basis]

private theorem memX (v : State) : v ∈ X.domain := Submodule.mem_top
private theorem memH (v : State) : v ∈ H.domain := Submodule.mem_top

private theorem ground_strength :
    HasSum (fun i : Fin 2 => (2 * (1 / 2 : ℝ) / 1 ^ 2) * ((e i - e 0) *
      ‖inner ℂ (b i) (X ⟨b 0, memX (b 0)⟩)‖ ^ 2)) 1 := by
  refine hasSum_trk_of_discrete_spectrum b H X hH hX e hb he 0 (1 / 2) 1
    (by norm_num) one_ne_zero (memX _) (memH _) (memX _) (memX _) (memH _) ?_
  norm_num [H_apply, X_apply, e, coupling_basis]

example :
    (2 * (1 / 2 : ℝ) / 1 ^ 2) * ((e 1 - e 0) *
      ‖inner ℂ (b 1) (X ⟨b 0, memX (b 0)⟩)‖ ^ 2) = 1 := by
  have hX0 : X ⟨b 0, memX (b 0)⟩ = b 1 := by
    norm_num [X_apply, coupling_basis]
  rw [hX0, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one 1]
  norm_num [e]

end Coelestis.Spectroscopy
