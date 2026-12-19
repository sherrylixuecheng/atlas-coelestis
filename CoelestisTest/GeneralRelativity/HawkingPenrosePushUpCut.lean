import Coelestis.GeneralRelativity.HawkingPenrosePushUpCut

/-! GR-14 uniform-exit witness with one label and a half-line as the closed survival set. -/

section

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

example : ∃ n : ℕ, ∀ v ∈ (univ : Set Unit), ∀ t : ℝ,
    (n : ℝ) ≤ t → (fun p : Unit × ℝ => p.2) (v, t) ∉ Iic 1 := by
  apply hawking_penrose_uniform_exit (K := (univ : Set Unit))
    isCompact_univ isClosed_Iic Prod.snd continuous_snd
  · exact fun _ _ => ⟨2, by norm_num, by norm_num⟩
  · intro v hv s t _ hst ht
    exact hst.trans ht

example : ∀ t : ℝ, 2 ≤ t → t ∉ Iic (1 : ℝ) := by
  intro t h
  change ¬ t ≤ 1
  linarith

end Coelestis.GeneralRelativity

end

/-! GR-14 witness with one right-moving causal generator, entering the
chronological future after time one. -/

section

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

example : IsCompact (Ici (0 : ℝ) \ Ioi 1) := by
  apply hawking_penrose_horismos_compact_of_push_up (· ≤ ·) isOpen_Ioi isClosed_Ici
    (K := (univ : Set Unit)) isCompact_univ Prod.snd continuous_snd
  · exact fun _ _ _ ht => ht
  · exact fun _ _ _ _ _ h => h
  · intro p hp q hpq
    exact mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp hp) hpq)
  · exact fun _ _ => ⟨2, by norm_num, by norm_num⟩
  · exact fun x hx => ⟨(), mem_univ (), x, hx.1, rfl⟩

example : (1 : ℝ) ∈ Ici (0 : ℝ) \ Ioi 1 := by
  norm_num

end Coelestis.GeneralRelativity

end
