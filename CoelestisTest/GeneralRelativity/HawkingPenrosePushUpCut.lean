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

end Coelestis.GeneralRelativity

end

/-! GR-14 witnesses with a compact interval of labels `K = [0, 1]` and endpoints
`γ(v, t) = v + t` on the real line. -/

section

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Set

/-- Uniform exit from the closed set `H = (−∞, 2]` for a whole interval of generators. -/
example : ∃ n : ℕ, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
    (n : ℝ) ≤ t → (fun p : ℝ × ℝ => p.1 + p.2) (v, t) ∉ Iic 2 := by
  apply hawking_penrose_uniform_exit isCompact_Icc isClosed_Iic (fun p : ℝ × ℝ => p.1 + p.2)
    (continuous_fst.add continuous_snd)
  · intro v hv
    exact ⟨3, by norm_num, by simp only [mem_Iic, not_le]; linarith [hv.1]⟩
  · intro v _ s t _ hst ht
    simp only [mem_Iic] at ht ⊢
    linarith

/-- Push-up horismos: `J = [0, ∞)`, `I = (2, ∞)`; the cut `J \ I = [0, 2]` is compact. -/
example : IsCompact (Ici (0 : ℝ) \ Ioi 2) := by
  apply hawking_penrose_horismos_compact_of_push_up (· ≤ ·) isOpen_Ioi isClosed_Ici
    (K := Icc (0 : ℝ) 1) isCompact_Icc (fun p : ℝ × ℝ => p.1 + p.2)
    (continuous_fst.add continuous_snd)
  · intro v hv t ht
    simp only [mem_Ici]
    linarith [hv.1]
  · intro v _ s t _ hst
    show v + s ≤ v + t
    linarith
  · intro p hp q hpq
    exact mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp hp) hpq)
  · intro v hv
    exact ⟨3, by norm_num, by simp only [mem_Ioi]; linarith [hv.1]⟩
  · intro x hx
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx.1, by simp⟩

end Coelestis.GeneralRelativity

end
