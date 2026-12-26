import Stoodfast.Physics.StatMech.FermiGas
import Stoodfast.Materials.FreeElectronHeatCapacity
import Mathlib

/-!
# Heat capacity of the ideal Fermi gas at fixed density (CD-02)

Theory: the vendored free-electron heat capacity is a formula in the degeneracy parameter; its
derivation from the energy density at fixed particle density is listed there as not proved.
Setting: the grand-canonical parabolic-band gas in the bulk, a degeneracy parameter `η(T)` that
is differentiable at the temperature considered, and density stationary in temperature.
Proved: the slope of `η`, and that the temperature derivative of the energy density equals the
density times the vendored heat capacity per particle.
Proof sketch: product rule with `F_j' = j F_(j-1)`, then elimination of the slope.
Not covered: existence of `η(T)`, the canonical ensemble, discreteness of levels.
Catalogue id: CD-02. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Stoodfast.Physics.FermiDirac Stoodfast.Physics.StatMech.FermiGas Filter
open scoped Topology

private lemma thermal_power_hasDerivAt {k T p : ℝ} (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun t : ℝ => (k * t) ^ p) (k * p * (k * T) ^ (p - 1)) T := by
  have hInner : HasDerivAt (fun t : ℝ => k * t) k T := by
    simpa using (hasDerivAt_id' T).const_mul k
  exact hInner.rpow_const (Or.inl (mul_pos hk hT).ne')

/-- Fixed density determines the slope of the degeneracy parameter:
`3 F_(1/2) + T F_(-1/2) η' = 0`. -/
theorem fixed_density_degeneracy_slope {C k T slope : ℝ} {η : ℝ → ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (hT : 0 < T) (hSlope : HasDerivAt η slope T)
    (hFixed : HasDerivAt (fun t => density C k t (η t)) 0 T) :
    3 * fermi (1 / 2) (η T) + T * fermi (-1 / 2) (η T) * slope = 0 := by
  have hx : 0 < k * T := mul_pos hk hT
  let q : ℝ := (k * T) ^ (1 / 2 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hx _
  have hPower : (k * T) ^ (3 / 2 : ℝ) = k * T * q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
  have hFermi := (fermi_hasDerivAt (1 / 2) (η T) (by norm_num)).comp T hSlope
  have hProduct := ((thermal_power_hasDerivAt (p := 3 / 2) hk hT).const_mul C).mul hFermi
  have hFormula : (fun t => density C k t (η t)) =ᶠ[𝓝 T]
      fun t => C * (k * t) ^ (3 / 2 : ℝ) * fermi (1 / 2) (η t) := by
    filter_upwards [eventually_gt_nhds hT] with t ht
    exact density_eq C (η t) hk ht
  have hZero := hProduct.unique (hFixed.congr_of_eventuallyEq hFormula.symm)
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
    hPower] at hZero
  change C * (k * (3 / 2) * q) * fermi (1 / 2) (η T) +
    C * (k * T * q) * (1 / 2 * fermi (-1 / 2) (η T) * slope) = 0 at hZero
  have hFactor : C * k * q / 2 ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero hC hk.ne') hq.ne'
    exact div_ne_zero this two_ne_zero
  refine (mul_eq_zero.mp (?_ : C * k * q / 2 * _ = 0)).resolve_left hFactor
  linear_combination hZero

/-- The constant-density temperature derivative of the energy density is the density times the
vendored heat capacity per particle. -/
theorem fixed_density_heatCapacity {C k T slope : ℝ} {η : ℝ → ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (hT : 0 < T) (hSlope : HasDerivAt η slope T)
    (hFixed : HasDerivAt (fun t => density C k t (η t)) 0 T) :
    HasDerivAt (fun t => energyDensity C k t (η t))
      (density C k T (η T) * Stoodfast.Materials.FreeElectron.heatCapacity k (η T)) T := by
  have hx : 0 < k * T := mul_pos hk hT
  let q : ℝ := (k * T) ^ (1 / 2 : ℝ)
  have hPower : (k * T) ^ (3 / 2 : ℝ) = k * T * q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
  have hPower' : (k * T) ^ (5 / 2 : ℝ) = (k * T) ^ 2 * q := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_natCast]
  have hFermi := (fermi_hasDerivAt (3 / 2) (η T) (by norm_num)).comp T hSlope
  have hProduct := ((thermal_power_hasDerivAt (p := 5 / 2) hk hT).const_mul C).mul hFermi
  have hFormula : (fun t => energyDensity C k t (η t)) =ᶠ[𝓝 T]
      fun t => C * (k * t) ^ (5 / 2 : ℝ) * fermi (3 / 2) (η t) := by
    filter_upwards [eventually_gt_nhds hT] with t ht
    exact energyDensity_eq C (η t) hk ht
  refine (hProduct.congr_of_eventuallyEq hFormula).congr_deriv ?_
  have hBalance := fixed_density_degeneracy_slope hC hk hT hSlope hFixed
  have hPlus : 0 < fermi (1 / 2) (η T) := fermi_pos _ _ (by norm_num)
  have hMinus : 0 < fermi (-1 / 2) (η T) := fermi_pos _ _ (by norm_num)
  have hEliminate : T * slope = -3 * fermi (1 / 2) (η T) / fermi (-1 / 2) (η T) := by
    rw [eq_div_iff hMinus.ne']
    linear_combination hBalance
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    hPower, hPower', density_eq C (η T) hk hT, hPower,
    Stoodfast.Materials.FreeElectron.heatCapacity]
  change C * (k * (5 / 2) * (k * T * q)) * fermi (3 / 2) (η T) +
    C * ((k * T) ^ 2 * q) * (3 / 2 * fermi (1 / 2) (η T) * slope) = _
  have hSecond : C * ((k * T) ^ 2 * q) * (3 / 2 * fermi (1 / 2) (η T) * slope) =
      C * k ^ 2 * T * q * (3 / 2) * fermi (1 / 2) (η T) *
        (-3 * fermi (1 / 2) (η T) / fermi (-1 / 2) (η T)) := by
    rw [← hEliminate]
    ring
  rw [hSecond]
  field_simp
  ring

end Coelestis.CondensedMatter
