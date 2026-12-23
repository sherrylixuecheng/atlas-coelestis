import Coelestis.QuantumFieldTheory.WightmanWeakSmearing

/-! QF-09 · the scalar algebra `A = ℂ` acting by multiplication on `D = ⊤ ≤ ℂ`,
vacuum `Ω = 1`, state `ω a = a`, and the real-valued smeared field `f ↦ f`. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

/-- The common domain: all of `ℂ`. -/
local notation "Dtop" => (⊤ : Submodule ℂ ℂ)

/-- Multiplication representation of `ℂ` on the domain. -/
local notation "πC" => Algebra.ofId ℂ (Module.End ℂ Dtop)

/-- The vacuum vector `1`. -/
noncomputable def wightmanVacuum : Dtop := ⟨1, Submodule.mem_top⟩

theorem wightman_piC_apply (a : ℂ) (y : Dtop) : (((πC a) y : Dtop) : ℂ) = a * (y : ℂ) := by
  rw [Algebra.ofId_apply, Module.algebraMap_end_apply, Submodule.coe_smul, smul_eq_mul]

/-- Known answer for the representation data: `⟪Ω, π(a) Ω⟫ = a`. -/
theorem wightman_vacuum_expectation (a : ℂ) :
    ⟪((wightmanVacuum : Dtop) : ℂ), ((πC a wightmanVacuum : Dtop) : ℂ)⟫_ℂ = a := by
  rw [wightman_piC_apply]
  simp [wightmanVacuum, RCLike.inner_apply']

/-- Witness: all hypotheses hold for the multiplication representation, so every
matrix element of the smeared field is continuous in the test function. -/
theorem wightman_scalar_weak_continuity : ∀ x y : Dtop,
    Continuous (fun f : ℝ => ⟪(x : ℂ), ((πC (f : ℂ) y : Dtop) : ℂ)⟫_ℂ) :=
  wightman_weak_smearing_continuous (A := ℂ) (H := ℂ) (T := ℝ) Dtop πC wightmanVacuum
    (fun a => a) (fun f => (f : ℂ))
    (fun y => ⟨(y : ℂ), Subtype.ext (by simp [wightman_piC_apply, wightmanVacuum])⟩)
    (fun _ _ _ => by
      rw [wightman_piC_apply, wightman_piC_apply]
      simp only [RCLike.inner_apply', starRingEnd_apply, star_mul', star_star]
      ring)
    wightman_vacuum_expectation
    (fun _ _ => (continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

/-- Known answer: the vacuum matrix element of the field smeared with `3` is `3`. -/
example : ⟪((wightmanVacuum : Dtop) : ℂ), ((πC ((3 : ℝ) : ℂ) wightmanVacuum : Dtop) : ℂ)⟫_ℂ =
    3 := by
  rw [wightman_vacuum_expectation] <;> norm_num

end CoelestisTest.QuantumFieldTheory
