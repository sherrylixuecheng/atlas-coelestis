import Coelestis.Microstructure.AllenCahnIntervalGlobalMild

/-! MK-14 · The unit Lipschitz source has a unique length-two path with zero initial trace. -/

set_option autoImplicit false

open Set

namespace Coelestis.Microstructure

example : ∃! u : C(Icc (0 : ℝ) 2, AllenCahnIntervalL2),
    (∀ t, allenCahnIntervalOddReal (u t)) ∧
      (∀ t, u t = allenCahnIntervalDuhamel 1 (fun s => u (projIcc 0 2 (by norm_num) s)) t) ∧
        u ⟨0, by constructor <;> norm_num⟩ = 0 := by
  obtain ⟨u, ⟨huOdd, huEq⟩, hUnique⟩ := allenCahn_interval_mild_exists_unique_global 1 2
    (by norm_num) (id : AllenCahnIntervalL2 → AllenCahnIntervalL2) 1 LipschitzWith.id (fun _ h => h)
  refine ⟨u, ⟨huOdd, ?_, ?_⟩, ?_⟩
  · exact huEq
  · simpa [allenCahnIntervalDuhamel] using huEq ⟨0, by constructor <;> norm_num⟩
  · intro v hv
    exact hUnique v ⟨hv.1, hv.2.1⟩

end Coelestis.Microstructure
