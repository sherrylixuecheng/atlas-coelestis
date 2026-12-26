import Coelestis.Electrochemistry.CurvedPBUniqueness

/-! Tests for EC-08: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- A 2:1 electrolyte (`Ca²⁺`, `Cl⁻`): the source is strictly increasing. -/
example : StrictMono (pbIonSource ![2, -1] ![1, 2]) := by
  refine pbIonSource_strictMono ?_ ⟨0, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num
  · norm_num

/-- Without packing the Bikerman source is the Gouy–Chapman source. -/
example (ψ : ℝ) : bikermanSource 0 ψ = Real.sinh ψ := by
  simp [bikermanSource]

/-- Non-vacuity in cylindrical geometry (`a x = x`): the zero potential between the radii 1 and 2
solves the Bikerman problem with grounded walls, and it is the only solution. -/
example (u p : ℝ → ℝ) (hu : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivAt u (p x) x)
    (hEq : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      HasDerivAt (fun y => y * p y) (x * bikermanSource (1 / 2) (u x)) x)
    (h1 : u 1 = 0) (h2 : u 2 = 0) : ∀ x ∈ Set.Icc (1 : ℝ) 2, u x = 0 := by
  refine monotoneFlux_unique (by norm_num) (fun x => x) (fun _ => bikermanSource (1 / 2)) u
    (fun _ => 0) p (fun _ => 0) ?_ ?_ hu ?_ hEq ?_ ?_ ?_
  · intro x hx
    exact lt_of_lt_of_le one_pos hx.1
  · intro x _
    exact bikermanSource_strictMono (by norm_num) (by norm_num)
  · intro x _
    exact hasDerivAt_const x (0 : ℝ)
  · intro x _
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x (0 : ℝ)
    simpa [bikermanSource] using h
  · simp [h1]
  · simp [h2]

end Coelestis.Electrochemistry
