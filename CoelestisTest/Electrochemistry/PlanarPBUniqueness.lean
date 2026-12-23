import Coelestis.Electrochemistry.PlanarPBUniqueness

/-! Tests for planar Poisson–Boltzmann uniqueness (EC-08 extension). -/

set_option autoImplicit false

namespace Coelestis.Electrochemistry.PlanarPBUniquenessTest

open Coelestis.Electrochemistry

/-- Known answer: the zero potential solves `ψ'' = κ² sinh ψ`, since `sinh 0 = 0`. -/
private theorem zero_solves (κ x : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (κ ^ 2 * Real.sinh 0) x := by
  rw [Real.sinh_zero, mul_zero]
  exact hasDerivAt_const x (0 : ℝ)

/-- Non-vacuity witness: the zero potential and zero field satisfy every hypothesis of the slab
theorem (for `κ = 1`, `L = 1`) together. -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, (fun _ : ℝ => (0 : ℝ)) x = (fun _ : ℝ => (0 : ℝ)) x :=
  planarPB_unique_interval 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun x _ => hasDerivAt_const x (0 : ℝ)) (fun x _ => hasDerivAt_const x (0 : ℝ))
    (fun x _ => zero_solves 1 x) (fun x _ => zero_solves 1 x) rfl rfl

/-- Consequence: a slab solution with grounded walls `ψ(0) = ψ(L) = 0` vanishes identically. -/
example (κ L : ℝ) (ψ dψ : ℝ → ℝ)
    (hψ : ∀ x ∈ Set.Icc 0 L, HasDerivAt ψ (dψ x) x)
    (hPB : ∀ x ∈ Set.Icc 0 L, HasDerivAt dψ (κ ^ 2 * Real.sinh (ψ x)) x)
    (hLeft : ψ 0 = 0) (hRight : ψ L = 0) :
    ∀ x ∈ Set.Icc 0 L, ψ x = 0 :=
  planarPB_unique_interval κ L ψ (fun _ => 0) dψ (fun _ => 0) hψ
    (fun x _ => hasDerivAt_const x (0 : ℝ)) hPB (fun x _ => zero_solves κ x) hLeft hRight

/-- Consequence on the half-line: a decaying solution with zero wall potential vanishes. -/
example (κ : ℝ) (ψ dψ : ℝ → ℝ)
    (hψ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt ψ (dψ x) x)
    (hPB : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt dψ (κ ^ 2 * Real.sinh (ψ x)) x)
    (hWall : ψ 0 = 0) (hBulk : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hField : Filter.Tendsto dψ Filter.atTop (nhds 0)) :
    ∀ x ∈ Set.Ici (0 : ℝ), ψ x = 0 :=
  planarPB_unique_halfLine κ ψ (fun _ => 0) dψ (fun _ => 0) hψ
    (fun x _ => hasDerivAt_const x (0 : ℝ)) hPB (fun x _ => zero_solves κ x) hWall
    hBulk tendsto_const_nhds hField tendsto_const_nhds

end Coelestis.Electrochemistry.PlanarPBUniquenessTest
