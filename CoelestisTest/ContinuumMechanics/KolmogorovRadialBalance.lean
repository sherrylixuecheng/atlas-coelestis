import Coelestis.ContinuumMechanics.KolmogorovRadialBalance

namespace Coelestis.ContinuumMechanics

/-- The exact linear profile with dissipation 5 realizes the balance on (0, 2). -/
example : (fun t : ℝ ↦ -4 * t) 1 = -4 := by
  have h := kolmogorov_four_fifths_of_radial_balance
    (S₃ := fun t ↦ -4 * t) (ε := 5) (R := 2) (by norm_num)
    (continuousAt_const.mul continuousAt_id) (by
      intro r _
      have hp := ((hasDerivAt_id r).pow 5).const_mul (-4 : ℝ)
      convert hp using 1
      · funext t
        simp only [Pi.pow_apply, id_eq]
        ring
      · norm_num <;> ring) (r := 1) (by constructor <;> norm_num)
  convert h using 1 <;> norm_num

end Coelestis.ContinuumMechanics
