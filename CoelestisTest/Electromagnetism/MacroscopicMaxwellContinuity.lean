import Coelestis.Electromagnetism.MacroscopicMaxwellContinuity

/-! EL-50 tests: charge continuity for linear macroscopic fields.

Coordinates are `(t, x, y, z) = (x₀, x₁, x₂, x₃)`. Take `D = (t, y, z)` and `H = (y, t, t)`.
Gauss's law gives the uniform charge density `ρ = 2`, and Ampère–Maxwell gives the free
current `J = (-1, 0, -1)`, which combines a displacement current and a curl term. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset

example (x : Fin 4 → ℝ) :
    pd (fun _ => 1) 0 x + (∑ _i : Fin 3, pd (fun _ => 0) 0 x) = 0 := by
  simp [pd]

example (i : Fin 3) : ((fun _ : Fin 3 => fun _ : Fin 4 → ℝ => (0 : ℝ)) i) =
    pd (fun _ => 0) (i + 1).succ - pd (fun _ => 0) (i + 2).succ - pd (fun _ => 0) 0 := by
  funext x
  simp [pd]

/-- Partial derivatives of a coordinate function. -/
private lemma pd_coord {n : ℕ} (k j : Fin n) (x : Fin n → ℝ) :
    pd (fun y : Fin n → ℝ => y k) j x = (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
  rw [pd, (hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv] <;> rfl

private lemma coord_contDiff (k : Fin 4) : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).contDiff

/-- Electric displacement `D = (t, y, z)`. -/
private def displacement (i : Fin 3) : (Fin 4 → ℝ) → ℝ := fun y => y (![0, 2, 3] i)

private lemma displacement_eq (i : Fin 3) : displacement i = fun y => y (![0, 2, 3] i) := rfl

/-- Magnetic intensity `H = (y, t, t)`. -/
private def magnetic (i : Fin 3) : (Fin 4 → ℝ) → ℝ := fun y => y (![2, 0, 0] i)

private lemma magnetic_eq (i : Fin 3) : magnetic i = fun y => y (![2, 0, 0] i) := rfl

/-- Free current defined by the Ampère–Maxwell law. -/
private noncomputable def current (i : Fin 3) : (Fin 4 → ℝ) → ℝ :=
  pd (magnetic (i + 2)) (i + 1).succ - pd (magnetic (i + 1)) (i + 2).succ - pd (displacement i) 0

/-- Free charge density defined by Gauss's law. -/
private noncomputable def density : (Fin 4 → ℝ) → ℝ :=
  fun x => ∑ i : Fin 3, pd (displacement i) i.succ x

/-- Known answer: `ρ = ∂ₓt + ∂ᵧy + ∂_z z = 0 + 1 + 1 = 2`. -/
example (x : Fin 4 → ℝ) : density x = 2 := by
  simp only [density, Fin.sum_univ_three, displacement_eq, pd_coord]
  simp +decide [Pi.single_apply] <;> norm_num

/-- Known answer: `J₀ = ∂ᵧH_z - ∂_z H_y - ∂ₜD_x = 0 - 0 - 1 = -1`. -/
example (x : Fin 4 → ℝ) : current 0 x = -1 := by
  simp +decide [current, magnetic_eq, displacement_eq, pd_coord, Pi.single_apply]

/-- Non-vacuity witness: every hypothesis of `macroscopic_maxwell_free_charge_continuity`
holds for the linear fields, with Gauss and Ampère–Maxwell satisfied by definition. -/
example (x : Fin 4 → ℝ) : pd density 0 x + (∑ i : Fin 3, pd (current i) i.succ x) = 0 :=
  macroscopic_maxwell_free_charge_continuity displacement magnetic current density
    (fun i => coord_contDiff _) (fun i => coord_contDiff _) rfl (fun _ => rfl) x

end Coelestis.Electromagnetism
