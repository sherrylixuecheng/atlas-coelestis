import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Coelestis.Microstructure.AllenCahnRadialAnnulusBarrier

/-!
# MK-14 · Radial drift conjugation and homogeneous Dirichlet lifting

On a positive annulus put `u(t,x)=f(x)+x^{-m/2}v(t,x)`, where the
time-independent lift `f` takes the prescribed pure-phase endpoint
values. The first spatial derivative of `v` cancels. The conjugated
equation has the one-dimensional heat operator, the potential
`m(2-m)/(4x^2)`, and an explicit forcing from the background and the
cubic reaction. The physical Dirichlet values become homogeneous
Dirichlet values for `v`. Initial data matching `f` become zero
initial data for `v`.

This is an exact classical residual and data transformation for the
radial Allen–Cahn equation used in the local MK-14 annulus results
(Evans, Soner and Souganidis 1992, `evans1992phase`,
doi:10.1002/cpa.3160450903). The homogeneous linear interval heat
theorem from PDEAtlas is a prospective linear input. Classical
existence for the transformed nonlinear forced equation remains a
separate problem.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set
open scoped Topology

namespace Coelestis.Microstructure

/-- Recover the physical field from the time-independent lift and the
homogeneous Dirichlet unknown. -/
noncomputable def allenCahnAnnulusLift (m : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  f p.2 + p.2 ^ (-m / 2) * v p

/-- The lower-order source for the one-dimensional conjugated heat equation. -/
noncomputable def allenCahnAnnulusLiftSource (ε m : ℝ) (f : ℝ → ℝ)
    (x z : ℝ) : ℝ :=
  let w := x ^ (-m / 2)
  let u := f x + w * z
  m * (2 - m) / (4 * x ^ 2) * z +
    (deriv (deriv f) x + m / x * deriv f x + 1 / ε ^ 2 * (u - u ^ 3)) / w

set_option maxHeartbeats 900000 in
/-- At a positive radius the radial residual is the nonzero weight times
the forced one-dimensional heat residual. -/
theorem allenCahn_annulus_lift_residual (ε m t x : ℝ)
    (f : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (hx : 0 < x)
    (hf : Differentiable ℝ f) (hfSecond : DifferentiableAt ℝ (deriv f) x)
    (hvTime : DifferentiableAt ℝ (fun s : ℝ => v (s, x)) t)
    (hvSpace : Differentiable ℝ (fun y : ℝ => v (t, y)))
    (hvSecond : DifferentiableAt ℝ (deriv (fun y : ℝ => v (t, y))) x) :
    allenCahnAnnulusResidual ε m (allenCahnAnnulusLift m f v) t x =
      x ^ (-m / 2) *
        (deriv (fun s : ℝ => v (s, x)) t -
          deriv (deriv (fun y : ℝ => v (t, y))) x -
          allenCahnAnnulusLiftSource ε m f x (v (t, x))) := by
  let p : ℝ := -m / 2
  let w := fun y : ℝ => y ^ p
  let w₁ := fun y : ℝ => p * y ^ (p - 1)
  let w₂ := p * (p - 1) * x ^ (p - 2)
  let V := fun y : ℝ => v (t, y)
  have hw (y : ℝ) (hy : 0 < y) : HasDerivAt w (w₁ y) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hw₁ : HasDerivAt w₁ w₂ x := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inl hx.ne')).const_mul p
    rw [show p - 1 - 1 = p - 2 by ring] at h
    simpa only [w₁, w₂, mul_assoc] using h
  have hFirst (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun z => allenCahnAnnulusLift m f v (t, z))
        (deriv f y + w₁ y * V y + w y * deriv V y) y := by
    change HasDerivAt (f + w * V) _ y
    rw [add_assoc]
    have hV : HasDerivAt V (deriv V y) y := (hvSpace y).hasDerivAt
    exact (hf y).hasDerivAt.add ((hw y hy).mul hV)
  have hSecond :
      HasDerivAt (deriv (fun z => allenCahnAnnulusLift m f v (t, z)))
        (deriv (deriv f) x + (w₂ * V x + w₁ x * deriv V x) +
          (w₁ x * deriv V x + w x * deriv (deriv V) x)) x := by
    apply (hfSecond.hasDerivAt.add (hw₁.mul (hvSpace x).hasDerivAt) |>.add
      ((hw x hx).mul hvSecond.hasDerivAt)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hFirst y hy).deriv
  have hTime : HasDerivAt (fun s => allenCahnAnnulusLift m f v (s, x))
      (w x * deriv (fun s : ℝ => v (s, x)) t) t :=
    (hvTime.hasDerivAt.const_mul (w x)).const_add (f x)
  have hPos : w x ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hw₁x : w₁ x = p * (w x / x) := by
    simp only [w₁, w, Real.rpow_sub hx, Real.rpow_one]
  have hw₂x : w₂ = p * (p - 1) * (w x / x ^ 2) := by
    simp only [w₂, w, Real.rpow_sub hx, Real.rpow_two]
  rw [allenCahnAnnulusResidual, hTime.deriv, (hFirst x hx).deriv, hSecond.deriv,
    hw₁x, hw₂x]
  let reaction := 1 / ε ^ 2 *
    ((f x + w x * V x) - (f x + w x * V x) ^ 3)
  change
    w x * deriv (fun s : ℝ => v (s, x)) t -
      (deriv (deriv f) x +
        (p * (p - 1) * (w x / x ^ 2) * V x + p * (w x / x) * deriv V x) +
        (p * (w x / x) * deriv V x + w x * deriv (deriv V) x) +
        m / x * (deriv f x + p * (w x / x) * V x + w x * deriv V x) + reaction) =
    w x * (deriv (fun s : ℝ => v (s, x)) t - deriv (deriv V) x -
      (m * (2 - m) / (4 * x ^ 2) * V x +
        (deriv (deriv f) x + m / x * deriv f x + reaction) / w x))
  dsimp only [p]
  field_simp [hx.ne', hPos] <;> ring

/-- Pure-phase Dirichlet values and the lifted initial profile correspond
exactly to homogeneous Dirichlet and zero initial values. -/
theorem allenCahn_annulus_lift_data (a b m t : ℝ) (f : ℝ → ℝ)
    (v : ℝ × ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hLeft : f a = -1) (hRight : f b = 1) :
    let u := allenCahnAnnulusLift m f v
    ((u (t, a) = -1 ∧ u (t, b) = 1) ↔ (v (t, a) = 0 ∧ v (t, b) = 0)) ∧
      ∀ x ∈ Icc a b, (u (0, x) = f x ↔ v (0, x) = 0) := by
  have hNonzero (x : ℝ) (hx : 0 < x) : x ^ (-m / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hx _).ne'
  dsimp only
  constructor
  · simp [allenCahnAnnulusLift, hLeft, hRight, hNonzero a ha,
      hNonzero b (ha.trans_le hab)]
  · intro x hx
    simp [allenCahnAnnulusLift, hNonzero x (ha.trans_le hx.1)]

end Coelestis.Microstructure
