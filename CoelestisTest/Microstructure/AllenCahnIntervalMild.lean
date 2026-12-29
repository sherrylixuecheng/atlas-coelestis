import Coelestis.Microstructure.AllenCahnIntervalMild

/-! MK-14 · A short-time fixed point for the identity force has zero initial trace. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set
open scoped NNReal

example : ∃ u : C(Icc (0 : ℝ) (1 / 2), AllenCahnIntervalL2),
    (∀ t, allenCahnIntervalOddReal (u t)) ∧
      u ⟨0, by constructor <;> norm_num⟩ = 0 := by
  obtain ⟨u, hu, _⟩ := allenCahn_interval_mild_exists_unique 1 (1 / 2)
    (by norm_num) id 1 (LipschitzWith.of_dist_le_mul fun _ _ => by simp)
    (by norm_num) (fun _ h => h)
  refine ⟨u, hu.1, ?_⟩
  simpa [allenCahnIntervalDuhamel] using hu.2 ⟨0, by constructor <;> norm_num⟩

end Coelestis.Microstructure
