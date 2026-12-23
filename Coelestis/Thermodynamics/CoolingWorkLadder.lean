import Coelestis.Thermodynamics.CoolingJointResources
import Mathlib

/-!
# TH-40 · An explicit integer work ladder

Lift a finite unitary to the two-sided integer work ladder. The energy
sector label is conserved and every sector carries the same unitary.
Both row and column orthogonality are checked on the product basis.
For a sharp work input, summing out the ladder gives the original
unistochastic transition. A bound on the absolute displacement for
nonzero amplitudes therefore implies the work and volume constraints.
This is an ideal translation-invariant ladder, not a general battery.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {X : Type*}

noncomputable def coolingLadder (e : X → ℤ) (U : Matrix X X ℂ)
    (y : X) (m : ℤ) (x : X) (n : ℤ) : ℂ :=
  if e y + m = e x + n then U y x else 0

private theorem cooling_ladder_sector_iff (e : X → ℤ) (y x : X) (m n : ℤ) :
    e y + m = e x + n ↔ m = e x + n - e y := by omega

theorem cooling_ladder_translation (e : X → ℤ) (U : Matrix X X ℂ)
    (y : X) (m : ℤ) (x : X) (n r : ℤ) :
    coolingLadder e U y (m+r) x (n+r) = coolingLadder e U y m x n := by
  simp only [coolingLadder, ← add_assoc, add_right_cancel_iff]

theorem cooling_ladder_marginal (e : X → ℤ) (U : Matrix X X ℂ)
    (y x : X) (n : ℤ) :
    (∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) = Complex.normSq (U y x) := by
  let m₀ := e x + n - e y
  have hMass (m : ℤ) : Complex.normSq (coolingLadder e U y m x n) =
      if m = m₀ then Complex.normSq (U y x) else 0 := by
    have hSector : e y + m = e x + n ↔ m = m₀ := cooling_ladder_sector_iff e y x m n
    simp only [coolingLadder, hSector, apply_ite, Complex.normSq_zero]
    split_ifs <;> rfl
  simp_rw [hMass, tsum_ite_eq]

variable [Fintype X] [DecidableEq X]

theorem cooling_ladder_columns (e : X → ℤ) (U : Matrix X X ℂ)
    (hu : U ∈ Matrix.unitaryGroup X ℂ) (x z : X) (n l : ℤ) :
    (∑ y, ∑' m : ℤ, star (coolingLadder e U y m x n) * coolingLadder e U y m z l) =
      if (x,n) = (z,l) then 1 else 0 := by
  have hContribution (y : X) :
      (∑' m : ℤ, star (coolingLadder e U y m x n) * coolingLadder e U y m z l) =
        if e x + n = e z + l then star (U y x) * U y z else 0 := by
    let m₀ := e x + n - e y
    have hTerm (m : ℤ) :
        star (coolingLadder e U y m x n) * coolingLadder e U y m z l =
          if m = m₀ then (if e x + n = e z + l then star (U y x) * U y z else 0) else 0 := by
      have hSector : e y + m = e x + n ↔ m = m₀ := cooling_ladder_sector_iff e y x m n
      by_cases hm : m = m₀
      · have hEnergy := hSector.mpr hm
        simp only [coolingLadder, hEnergy, ite_true, ite_eq_left hm, mul_ite, mul_zero]
      · simp only [coolingLadder, ite_eq_right (mt hSector.mp hm), star_zero, zero_mul,
          ite_eq_right hm]
    simp_rw [hTerm, tsum_ite_eq]
  have hGram : (∑ y, star (U y x) * U y z) = (1 : Matrix X X ℂ) x z := by
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
      congrArg (fun A : Matrix X X ℂ => A x z) (Matrix.mem_unitaryGroup_iff'.mp hu)
  have hLabel : (e x + n = e z + l ∧ x = z) ↔ (x, n) = (z, l) := by
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨henergy, rfl⟩
      exact ⟨rfl, add_left_cancel henergy⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  calc
    _ = if e x + n = e z + l then (1 : Matrix X X ℂ) x z else 0 := by
      simp_rw [hContribution]
      by_cases he : e x + n = e z + l
      · simpa only [ite_eq_left he] using hGram
      · simp only [ite_eq_right he, Finset.sum_const_zero]
    _ = _ := by
      simp only [Matrix.one_apply, ← ite_and, hLabel]

theorem cooling_ladder_rows (e : X → ℤ) (U : Matrix X X ℂ)
    (hu : U ∈ Matrix.unitaryGroup X ℂ) (y z : X) (m l : ℤ) :
    (∑ x, ∑' n : ℤ, coolingLadder e U y m x n * star (coolingLadder e U z l x n)) =
      if (y,m) = (z,l) then 1 else 0 := by
  have hAdj (x : X) (n : ℤ) (y : X) (m : ℤ) :
      coolingLadder e (star U) x n y m = star (coolingLadder e U y m x n) := by
    by_cases hm : e y + m = e x + n
    · simp only [coolingLadder, ite_eq_left (Eq.symm hm), ite_eq_left hm,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    · simp only [coolingLadder, ite_eq_right (Ne.symm hm), ite_eq_right hm, star_zero]
  have hColumns := cooling_ladder_columns e (star U) (Unitary.star_mem hu) y z m l
  simpa only [hAdj, star_star] using hColumns

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem cooling_ladder_temperature {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  let P : Matrix (Bool × ι) (Bool × ι) ℝ := Matrix.of fun y x => Complex.normSq (U y x)
  have hPopulation : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i) P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)) := by
    simpa only [P, cooling_ladder_marginal] using hg
  have hWork (y x : Bool × ι) (hNZ : P y x ≠ 0) :
      coolingJointEnergy Δ (fun i => ∑ j, ε j i) x -
        coolingJointEnergy Δ (fun i => ∑ j, ε j i) y ≤ W := by
    have hU : U y x ≠ 0 := by
      intro hzero
      exact hNZ (by simp [P, Matrix.of_apply, hzero])
    let m := e x + n - e y
    have hEnergy : e y + m = e x + n := (cooling_ladder_sector_iff e y x m n).2 rfl
    have hAmplitude : coolingLadder e U y m x n ≠ 0 := by
      simpa only [coolingLadder, hEnergy, ite_true] using hU
    have hDisplacement : (m : ℝ) - n = (e x : ℝ) - (e y : ℝ) := by
      dsimp only [m]
      push_cast
      ring
    rw [← hgrid, ← hgrid, ← hDisplacement]
    exact (le_abs_self _).trans (hw y m x hAmplitude)
  exact cooling_joint_resource_bound β Δ W J T ε lo P hβ hΔ hT he
    (coolingTransition_of_unitary U hu) hWork hPopulation

/- Human route: Masanes--Oppenheim combines independent work and bandwidth
   restrictions by taking the stronger of the two lower bounds. -/
theorem cooling_ladder_temperature_combined
    {N : ℕ} (β Δ W J T : ℝ) (h₁ h₂ : ℝ)
    (hA : Δ / T ≤ h₁) (hB : Δ / T ≤ h₂) :
    Δ / T ≤ min h₁ h₂ := by
  exact le_min hA hB

theorem cooling_ladder_finite_resource_bound
    {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  exact cooling_ladder_temperature β Δ W J T ε lo e U n hu hβ hΔ hT he hgrid hw hg

theorem cooling_ladder_finite_gibbs_resource_bound
    {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  exact cooling_ladder_finite_resource_bound β Δ W J T ε lo e U n hu hβ hΔ hT he hgrid hw hg

end Coelestis.Thermodynamics
