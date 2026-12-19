import Coelestis.GeneralRelativity.NullCutClockCoordinates

/-! GR-27 witness with a continuously shifting time origin on each generator. -/

section

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example : Continuous (fun x : ℝ => -x) := by
  apply null_cut_continuous_hitting (fun p : ℝ × ℝ => p.1 + p.2)
    (continuous_fst.add continuous_snd) 0
  · intro x s t h
    change x + s < x + t
    linarith
  · intro x
    simp

example : ∀ x : ℝ, x + (-x) = 0 := by simp

end Coelestis.GeneralRelativity

end

/-! GR-27 test for joint cut coordinates. -/

section

namespace Coelestis.GeneralRelativity

example : ∃ hit : Unit × (Set.Icc (0 : ℝ) 2) → ℝ,
    Continuous hit ∧ hit ((), ⟨1, by norm_num⟩) = 1 := by
  obtain ⟨hit, hc, hEq, _⟩ := null_cut_clock_coordinates
    (Prod.snd : Unit × ℝ → ℝ) continuous_snd (fun _ _ _ h => h)
    (Set.Icc (0 : ℝ) 2) (fun _ b => ⟨b, rfl⟩)
  exact ⟨hit, hc, hEq ((), ⟨1, by norm_num⟩)⟩

end Coelestis.GeneralRelativity

end
