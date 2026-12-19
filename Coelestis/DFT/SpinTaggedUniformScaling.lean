import QM.ManyBody.CoordinateScaling
import Mathlib.Tactic.FieldSimp

/-!
# DF-30 · Uniform coordinate scaling of a spin-tagged density

A finite set of spin configurations labels nonnegative spatial joint
probability densities. A spin-resolved marginal uses only electron
coordinates of the selected spin in each configuration. Uniform
coordinate dilation scales every such marginal by γᵈ at γx: integration
over the remaining coordinates cancels their part of the Jacobian.
This is a kinematic spin-density scaling result, not a
spin-dependent correlation-functional inequality.
-/
namespace Coelestis.DFT

open QM.ManyBody.CoordinateScaling MeasureTheory

/-- Sum the particle marginals with the selected spin tag. -/
noncomputable def spinTaggedDensity {σ : Type*} [Fintype σ] {d n : ℕ}
    (tag : σ → Fin (n + 1) → Bool) (a : Bool) (w : σ → Config d (n + 1) → ℝ)
    (x : Site d) : ℝ :=
  ∑ s, ∑ j : Fin (n + 1), if tag s j = a then
    ∫ z : Config d n, w s (j.insertNth (α := fun _ ↦ Site d) x z) else 0

/-- The spin-resolved marginals have the same spatial scaling law as total density. -/
theorem spin_tagged_density_scale {σ : Type*} [Fintype σ] {d n : ℕ}
    (tag : σ → Fin (n + 1) → Bool) (a : Bool) (w : σ → Config d (n + 1) → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (x : Site d) :
    spinTaggedDensity tag a (fun s q ↦ γ ^ ((n + 1) * d) * w s (γ • q)) x =
      γ ^ d * spinTaggedDensity tag a w (γ • x) := by
  unfold spinTaggedDensity
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : tag s j = a
  · simp only [h, ite_true]
    have hInsert (z : Config d n) :
        γ • j.insertNth (α := fun _ ↦ Site d) x z =
          j.insertNth (α := fun _ ↦ Site d) (γ • x) (γ • z) := by
      funext i
      refine j.succAboveCases ?_ (fun _ ↦ ?_) i <;> simp [Pi.smul_apply]
    simp_rw [hInsert]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun z : Config d n ↦ w s (j.insertNth (α := fun _ ↦ Site d) (γ • x) z))
      γ (hR := hγ.le), config_finrank, Nat.succ_mul, pow_add]
    simp only [smul_eq_mul]
    field_simp
  · simp [h]

end Coelestis.DFT
