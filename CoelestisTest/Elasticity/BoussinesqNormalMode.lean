import Coelestis.Elasticity.BoussinesqNormalMode

/-!
# EA-22 · Mode checks at a positive angular wavenumber

Lamé moduli `λ = μ = 1`, wavenumber 2 and inward traction amplitude 8 give the inward
surface displacement 3 and the longitudinal surface displacement −1.
-/

set_option autoImplicit false

open Coelestis.Elasticity

example :
    boussinesqNormalModeSolves 1 1 2 8 (boussinesqLongitudinalMode 1 1 2 8)
      (boussinesqInwardMode 1 1 2 8) :=
  (boussinesq_normal_mode 1 1 2 8 (by norm_num) (by norm_num) (by norm_num)).1

example : boussinesqInwardMode 1 1 2 8 0 = 3 := by
  rw [(boussinesq_normal_mode 1 1 2 8 (by norm_num) (by norm_num) (by norm_num)).2.2.2]
  norm_num

example : boussinesqLongitudinalMode 1 1 2 8 0 = -1 := by
  norm_num [boussinesqLongitudinalMode]

open Filter Topology in
example (U W : ℝ → ℝ) (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W)
    (hSol : boussinesqNormalModeSolves 1 1 2 8 U W)
    (hUDecay : Tendsto U atTop (𝓝 0)) (hWDecay : Tendsto W atTop (𝓝 0))
    (hUDerivDecay : Tendsto (deriv U) atTop (𝓝 0))
    (hWDerivDecay : Tendsto (deriv W) atTop (𝓝 0)) :
    W 0 = 3 := by
  rw [(boussinesq_normal_mode_unique (by norm_num) (by norm_num) (by norm_num) hU hW hSol
    hUDecay hWDecay hUDerivDecay hWDerivDecay 0 le_rfl).2,
    (boussinesq_normal_mode 1 1 2 8 (by norm_num) (by norm_num) (by norm_num)).2.2.2]
  norm_num
