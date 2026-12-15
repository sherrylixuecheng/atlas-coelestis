import PaperVerify.MLZeroAsym

/-! # ML zeros paper, proof of thm:main (conditional assembly)

The zero set and the monotonicity of `(α_k)` from: [CEMY] for `α ≤ 3/5`, prop:cap (a)(b)
(computer-assisted, `k ≤ 401`) and prop:tail (`k ≥ 401`), all entered as hypotheses; the strips
`S_k` partition `[3/5,1) × (0,∞)` (index map `s`). -/

namespace PaperVerify.MLZero

theorem thm_main_assembly {Z : ℝ → ℝ → Prop} {αs xs : ℕ → ℝ} {s : ℝ → ℝ → ℕ}
    (hcemy : ∀ α x, 0 < α → α ≤ 3 / 5 → 0 < x → ¬ Z α x)
    (hcapa : ∀ α x, 3 / 5 ≤ α → α < 1 → 0 < x → x ≤ 3 → ¬ Z α x)
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Z α x → s α x ≤ 401 →
      1 ≤ s α x ∧ α = αs (s α x) ∧ x = xs (s α x))
    (htail : ∀ α x, 3 / 5 ≤ α → α < 1 → 0 < x → Z α x → 402 ≤ s α x →
      α = αs (s α x) ∧ x = xs (s α x))
    (hzero : ∀ k, 1 ≤ k → Z (αs k) (xs k))
    (hmonocap : ∀ k, 1 ≤ k → k < 401 → αs k < αs (k + 1))
    (hmonotail : ∀ k, 401 ≤ k → αs k < αs (k + 1)) :
    (∀ α x, 0 < α → α < 1 → 0 < x → (Z α x ↔ ∃ k, 1 ≤ k ∧ α = αs k ∧ x = xs k)) ∧
      ∀ k, 1 ≤ k → αs k < αs (k + 1) := by
  have hmono : ∀ k, 1 ≤ k → αs k < αs (k + 1) := fun k hk => by
    rcases lt_or_ge k 401 with h | h
    · exact hmonocap k hk h
    · exact hmonotail k h
  refine ⟨fun α x hα0 hα1 hx => ⟨fun hz => ?_, ?_⟩, hmono⟩
  · by_cases h35 : α ≤ 3 / 5
    · exact absurd hz (hcemy α x hα0 h35 hx)
    push Not at h35
    have hx3 : 3 ≤ x := by
      by_contra h; push Not at h
      exact hcapa α x h35.le hα1 hx h.le hz
    rcases le_or_gt (s α x) 401 with hk | hk
    · obtain ⟨h1, h2, h3⟩ := hcapb α x h35.le hα1 hx3 hz hk
      exact ⟨s α x, h1, h2, h3⟩
    · obtain ⟨h2, h3⟩ := htail α x h35.le hα1 hx hz hk
      exact ⟨s α x, by omega, h2, h3⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact hzero k hk

end PaperVerify.MLZero
