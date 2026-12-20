import CoelestisStatements.CondensedMatter.GLWholeLineEnergy
import CoelestisStatements.CondensedMatter.GLPlanarCompetitor

/-!
# CD-20 · Planar surface-energy transition for smooth whole-line interfaces

Below the critical parameter every admissible competitor has positive
energy. At the critical value an interface attains the minimum zero.
Above it an explicit interface has negative energy. These results imply
the sign of any attained minimum. Existence of minimizers off criticality
and a uniform positive lower bound below criticality are not asserted.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- The sign comparison uses the same gradient coefficient on the two sides. -/
theorem gl_interface_transition (κ : ℝ) (hk : 0 < κ) :
    (κ < 1 / Real.sqrt 2 → ∀ E ∈ glInterfaceEnergies κ, 0 < E) ∧
    (κ = 1 / Real.sqrt 2 → IsLeast (glInterfaceEnergies κ) 0) ∧
    (1 / Real.sqrt 2 < κ → ∃ E ∈ glInterfaceEnergies κ, E < 0) := by
  have hs : (1 / Real.sqrt 2 : ℝ)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hc : 0 < 1 / Real.sqrt 2 := by positivity
  obtain ⟨L,hL,trial⟩ := gl_exact_whole_line_trial
  refine ⟨?_,?_,?_⟩
  · intro h E hE
    obtain ⟨f,df,A,dA,hf,ha,cf,ca,fl,fr,_,_,_,bl,br,he⟩ := hE
    refine gl_planar_competitor_pos κ E f df A dA hf ha cf ca fl fr bl br he ?_
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀ (sq_pos_of_pos hk)]
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos hc hk)]
  · intro h
    have hz : (κ^2)⁻¹ - 2 = 0 := by rw [h, hs]; norm_num
    refine ⟨by simpa only [hz, zero_mul] using trial κ, ?_⟩
    intro E hE
    obtain ⟨f,df,A,dA,hf,ha,cf,ca,_,_,_,_,_,bl,br,he⟩ := hE
    exact gl_planar_competitor_nonneg κ E f df A dA hf ha cf ca bl br he hz.ge
  · intro h
    refine ⟨_,trial κ,mul_neg_of_neg_of_pos ?_ hL⟩
    rw [sub_neg, inv_eq_one_div, div_lt_iff₀ (sq_pos_of_pos hk)]
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos hk hc)]

/-- Trichotomy for the minimum whenever the variational problem attains it. -/
theorem gl_minimum_sign (κ E : ℝ) (hk : 0 < κ) (hm : IsLeast (glInterfaceEnergies κ) E) :
    (0 < E ↔ κ < 1 / Real.sqrt 2) ∧
    (E = 0 ↔ κ = 1 / Real.sqrt 2) ∧
    (E < 0 ↔ 1 / Real.sqrt 2 < κ) := by
  obtain ⟨lo,eq,hi⟩ := gl_interface_transition κ hk
  have hp (h : κ < 1 / Real.sqrt 2) := lo h E hm.1
  have hz (h : κ = 1 / Real.sqrt 2) := hm.unique (eq h)
  have hn (h : 1 / Real.sqrt 2 < κ) : E < 0 := by
    obtain ⟨e,he,he0⟩ := hi h
    exact (hm.2 he).trans_lt he0
  rcases lt_trichotomy κ (1 / Real.sqrt 2) with h|h|h
  · simp only [one_div] at h ⊢
    have hE := hp (by simpa only [one_div] using h)
    simp [h, hE, hE.ne', hE.not_gt, h.ne, h.not_gt]
  · simp [h, hz h]
  · simp only [one_div] at h ⊢
    have hE := hn (by simpa only [one_div] using h)
    simp [h, hE, hE.ne, hE.not_gt, h.ne', h.not_gt]

end Coelestis.CondensedMatter
