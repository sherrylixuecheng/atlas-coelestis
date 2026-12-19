import Mathlib

/-!
# Finite phantom-network mode count (extends PS-12)

A connected finite network is specified by the two endpoints of each strand.
A junction displacement changes the strand offsets by their endpoint
differences. Quotienting strand offsets by these changes leaves E - J + 1
cycle modes, since uniform junction translation is the only zero mode of
the difference map. For the idealized constitutive rule assigning energy
θ per cycle mode to the shear modulus times volume, f-functional junctions
give the finite-size modulus factor 1 - 2/f + 1/E relative to affine νθ.
The constitutive rule is an input; excluded volume and the microscopic
Gaussian ensemble are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- An oriented edge relation, with one oriented representative per strand. -/
def TubeStrandAdjacent {J E : Type*} (tail head : E → J) (i j : J) : Prop :=
  ∃ e, tail e = i ∧ head e = j

/-- The change of the strand offsets induced by a junction displacement. -/
def phantomJunctionDifference {J E : Type*} (tail head : E → J) :
    (J → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun u e := u (head e) - u (tail e)
  map_add' u v := by ext e; simp only [Pi.add_apply]; ring
  map_smul' a u := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The cycle-mode dimension plus the number of junctions is the number of strands plus one. -/
theorem phantomCycleModeCount {J E : Type*} [Fintype J] [Fintype E]
    (tail head : E → J) (root : J)
    (connected : ∀ j, Relation.EqvGen (TubeStrandAdjacent tail head) root j) :
    Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range) +
      Fintype.card J = Fintype.card E + 1 := by
  let d := phantomJunctionDifference tail head
  have hconst (u : d.ker) (j : J) : u.val root = u.val j := by
    have hwalk (i j : J) (hij : Relation.EqvGen (TubeStrandAdjacent tail head) i j) :
        u.val i = u.val j := by
      induction hij with
      | rel i j h =>
        obtain ⟨e, rfl, rfl⟩ := h
        have he := congrFun (LinearMap.mem_ker.mp u.property) e
        change u.val (head e) - u.val (tail e) = 0 at he
        exact (sub_eq_zero.mp he).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hwalk root j (connected j)
  let constants : ℝ ≃ₗ[ℝ] d.ker :=
    { toFun := fun a => ⟨fun _ => a, LinearMap.mem_ker.mpr (by ext e; exact sub_self a)⟩
      invFun := fun u => u.val root
      left_inv := fun _ => rfl
      right_inv := fun u => Subtype.ext (funext (hconst u))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank ℝ d.ker = 1 := by
    rw [← constants.finrank_eq, Module.finrank_self]
  have hrange := d.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hker] at hrange
  have hquot := d.range.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hquot
  change Module.finrank ℝ ((E → ℝ) ⧸ d.range) + Fintype.card J = Fintype.card E + 1
  omega

/-- The finite-network phantom modulus, under the additive cycle-mode constitutive rule. -/
theorem phantomShearModulus_finite {J E : Type*} [Fintype J] [Fintype E]
    (tail head : E → J) (root : J)
    (connected : ∀ j, Relation.EqvGen (TubeStrandAdjacent tail head) root j)
    (f θ V : ℝ) (hf : f ≠ 0) (hV : V ≠ 0) (hE : (Fintype.card E : ℝ) ≠ 0)
    (hdegree : f * (Fintype.card J : ℝ) = 2 * (Fintype.card E : ℝ)) :
    θ * (Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range) : ℝ) / V =
      (Fintype.card E : ℝ) / V * θ * (1 - 2 / f + 1 / (Fintype.card E : ℝ)) := by
  have hdim := phantomCycleModeCount tail head root connected
  have hdimreal :
      (Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range) : ℝ) +
        (Fintype.card J : ℝ) = (Fintype.card E : ℝ) + 1 := by exact_mod_cast hdim
  have hj : (Fintype.card J : ℝ) = 2 * (Fintype.card E : ℝ) / f :=
    (eq_div_iff hf).mpr (by simpa [mul_comm] using hdegree)
  have hmode :
      (Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range) : ℝ) =
        (Fintype.card E : ℝ) + 1 - (Fintype.card J : ℝ) := by linarith
  rw [hmode, hj]
  field_simp [hf, hV, hE] <;> ring

end Coelestis.SoftMatter
