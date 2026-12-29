import Coelestis.Astrophysics.BondiMonatomicNormalizedLimit

/-! AC-16 · At normalized radius 17/48 the endpoint density ratio is
(√(48/17))³, corresponding to the subsonic Mach number 1/4. -/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

example (y : ℝ → ℝ)
    (h : ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ),
      IsBondiNormalizedExteriorDensity (17 / 48) γ
        (bondiPolytropicLambda γ / (17 / 48) ^ 2) (y γ)) :
    Tendsto y (𝓝[<] (5 / 3 : ℝ)) (𝓝 ((Real.sqrt (48 / 17)) ^ 3)) := by
  let a := Real.sqrt (48 / 17 : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hSq : a ^ 2 = (48 / 17 : ℝ) := Real.sq_sqrt (by norm_num)
  have hPow : (a ^ (3 : ℕ)) ^ ((5 / 3 : ℝ) + 1) = a ^ (8 : ℕ) := by
    calc
      _ = (a ^ (3 : ℝ)) ^ (8 / 3 : ℝ) := by norm_num [Real.rpow_natCast]
      _ = a ^ (3 * (8 / 3) : ℝ) := (Real.rpow_mul ha.le _ _).symm
      _ = _ := by norm_num [Real.rpow_natCast]
  apply bondi_normalized_density_tendsto_monatomic (17 / 48) (by norm_num) y (a ^ 3) h
  refine ⟨pow_pos ha _, ?_, ?_⟩
  · rw [hPow, show (a ^ 3) ^ 2 = (a ^ 2) ^ 3 by ring,
      show a ^ 8 = (a ^ 2) ^ 4 by ring, hSq]
    norm_num
  · rw [hPow, show a ^ 8 = (a ^ 2) ^ 4 by ring, hSq]
    norm_num

end Coelestis.Astrophysics
