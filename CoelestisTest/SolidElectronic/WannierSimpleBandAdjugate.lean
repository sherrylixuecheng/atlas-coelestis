import Coelestis.SolidElectronic.WannierSimpleBandAdjugate

/-! BS-10 tests for finite-orbital normalized adjugates. -/

set_option autoImplicit false
open Matrix
open scoped Matrix

namespace Coelestis.SolidElectronic

-- A three-orbital model has a simple lowest band even with a degenerate upper level.
example :
    IsIdempotentElem (wannierAdjugateProjector
      (diagonal (fun j : Fin 3 => if j = 0 then (0 : ℂ) else 1)) 0) := by
  let ε : Fin 3 → ℂ := fun j => if j = 0 then 0 else 1
  have hSimple (x : ℝ) : ∃ (U V : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 → ℂ),
      U * V = 1 ∧ V * U = 1 ∧ diagonal ε = U * diagonal e * V ∧
      e 0 = 0 ∧ ∀ j ≠ 0, e j ≠ 0 := by
    refine ⟨1,1,ε,by simp,by simp,by simp,by simp [ε],?_⟩
    intro j hj
    simp [ε, hj]
  obtain ⟨_, hP, _⟩ := wannier_simple_band_adjugate_strip
    (fun _ => diagonal ε) (fun _ => 0) 0 (fun i j => differentiable_const (diagonal ε i j))
    (differentiable_const 0) (fun _ => rfl) (fun _ => rfl) hSimple
  exact (hP 0).1

-- In a single orbital the selected projector is the identity.
example : wannierAdjugateProjector (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 = 1 := by
  simp [wannierAdjugateProjector, Matrix.adjugate_fin_one]

/-- A dispersing two-band model `H(z) = diag(cos z, 3 + cos z)` with the lowest band
`E(z) = cos z`, simple at every real momentum; the adjugate projector theorem applies. -/
example := wannier_simple_band_adjugate_strip
  (fun z => diagonal ![Complex.cos z, 3 + Complex.cos z]) Complex.cos 0
  (fun i j => by fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> fun_prop)
  Complex.differentiable_cos
  (fun z => by simp [Complex.cos_periodic z]) Complex.cos_periodic
  (fun x => ⟨1, 1, ![Complex.cos x, 3 + Complex.cos x], by simp, by simp, by simp, by simp,
    fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · simp⟩)

end Coelestis.SolidElectronic
