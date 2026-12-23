import Coelestis.GeneralRelativity.StaticVacuumSchwarzschildMass

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GRLab Set Filter
open scoped Topology

example : ∃! M : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2, (1 : ℝ) = 1 - 2 * M / r := by
  refine ⟨0, by simp, ?_⟩
  intro m hm
  have h := hm (3 / 2) (by norm_num)
  linarith

/-! A non-degenerate witness: the unit-mass Schwarzschild lapse `f r = 1 - 2/r` on the
exterior interval `(3, 4)`, with its first and second radial derivatives. -/

private theorem schw_inv_sq (r : ℝ) : (r ^ 2)⁻¹ = r⁻¹ * r⁻¹ := by
  rw [pow_two, mul_inv]

private theorem schw_hasDeriv (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 - 2 * y⁻¹) (2 * r⁻¹ * r⁻¹) r := by
  have h : HasDerivAt (fun y : ℝ => 1 - 2 * y⁻¹) (-(2 * -(r ^ 2)⁻¹)) r :=
    ((hasDerivAt_inv hr).const_mul 2).const_sub 1
  exact h.congr_deriv (by rw [schw_inv_sq]; ring)

private theorem schw_hasDeriv₂ (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => 2 * y⁻¹ * y⁻¹) (-4 * r⁻¹ * r⁻¹ * r⁻¹) r := by
  have h : HasDerivAt (fun y : ℝ => 2 * y⁻¹ * y⁻¹)
      (2 * -(r ^ 2)⁻¹ * r⁻¹ + 2 * r⁻¹ * -(r ^ 2)⁻¹) r :=
    ((hasDerivAt_inv hr).const_mul 2).mul (hasDerivAt_inv hr)
  exact h.congr_deriv (by rw [schw_inv_sq]; ring)

private theorem schw_radius_ne (r : ℝ) (hr : r ∈ Ioo (3 : ℝ) 4) : r ≠ 0 :=
  (show (0 : ℝ) < r by linarith [hr.1]).ne'

private theorem schw_lapse_ne (r : ℝ) (hr : r ∈ Ioo (3 : ℝ) 4) : 1 - 2 * r⁻¹ ≠ 0 := by
  have hPos : (0 : ℝ) < r := by linarith [hr.1]
  have hSmall : 2 * r⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hPos]
    linarith [hr.1]
  exact (show (0 : ℝ) < 1 - 2 * r⁻¹ by linarith).ne'

/-- The unit-mass Schwarzschild chart is Ricci-flat at every point of the exterior band. -/
private theorem schw_ricciFlat (x : Fin 4 → ℝ) (hx : x 1 ∈ Ioo (3 : ℝ) 4)
    (hSin : Real.sin (x 2) ≠ 0) :
    RicciFlatAt (ssMetric fun r : ℝ => 1 - 2 * r⁻¹) x := by
  have hN : ∀ᶠ s in 𝓝 (x 1), s ∈ Ioo (3 : ℝ) 4 := isOpen_Ioo.mem_nhds hx
  have hR : x 1 ≠ 0 := schw_radius_ne _ hx
  refine (ricciFlatAt_ss_iff (f₁ := fun y : ℝ => 2 * y⁻¹ * y⁻¹)
    (f₂ := fun y : ℝ => -4 * y⁻¹ * y⁻¹ * y⁻¹)
    (hN.mono fun s hs => schw_hasDeriv s (schw_radius_ne s hs))
    (hN.mono schw_lapse_ne) (hN.mono schw_radius_ne)
    (schw_hasDeriv₂ (x 1) hR) hSin).mpr ⟨?_, ?_⟩
  · try dsimp only
    ring
  · try dsimp only
    have hInv : x 1 * (x 1)⁻¹ = 1 := mul_inv_cancel₀ hR
    linear_combination (-2 * (x 1)⁻¹) * hInv

/-- GR-41 applied to the unit-mass Schwarzschild lapse on `(3, 4)`, every hypothesis
discharged (derivatives, nonvanishing lapse and radius, Ricci flatness). -/
example : ∃! M : ℝ, ∀ r ∈ Ioo (3 : ℝ) 4, 1 - 2 * r⁻¹ = 1 - 2 * M / r :=
  static_areal_ricci_flat_schwarzschild (f := fun r : ℝ => 1 - 2 * r⁻¹)
    (f₁ := fun y : ℝ => 2 * y⁻¹ * y⁻¹) (f₂ := fun y : ℝ => -4 * y⁻¹ * y⁻¹ * y⁻¹)
    (by norm_num)
    (fun r hr => schw_hasDeriv r (schw_radius_ne r hr))
    (fun r hr => schw_hasDeriv₂ r (schw_radius_ne r hr))
    schw_lapse_ne schw_radius_ne
    (fun x hx hSin => schw_ricciFlat x hx hSin)

/-- Known answer: the mass recovered from that lapse is `M = 1`. -/
example (M : ℝ) (hM : ∀ r ∈ Ioo (3 : ℝ) 4, 1 - 2 * r⁻¹ = 1 - 2 * M / r) : M = 1 := by
  have h := hM (7 / 2) (by norm_num)
  norm_num at h
  linarith

end Coelestis.GeneralRelativity
