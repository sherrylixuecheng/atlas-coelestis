import CoelestisStatements.CondensedMatter.GLInterfaceWindowCoercivity
import CoelestisStatements.CondensedMatter.GLInterfaceTransition

/-!
# CD-20 · Sign of the planar surface-energy infimum

The uniform bound gives strict positivity without a minimizing profile.
Above criticality the negative trial bounds the real infimum only when
the admissible set is bounded below; state that condition explicitly.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

theorem gl_subcritical_infimum_pos {κ : ℝ} (hk : 0 < κ)
    (h : κ < 1 / Real.sqrt 2) :
    BddBelow (glInterfaceEnergies κ) ∧ 0 < sInf (glInterfaceEnergies κ) := by
  have hs : (1 / Real.sqrt 2 : ℝ)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hc : 0 < 1 / Real.sqrt 2 := by positivity
  have hgrad : 0 < (κ ^ 2)⁻¹ - 2 := by
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀ (sq_pos_of_pos hk)]
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos hc hk)]
  obtain ⟨ε, hε, hl⟩ := gl_interface_uniform_positive κ hgrad
  obtain ⟨L, _, htrial⟩ := gl_exact_whole_line_trial
  exact ⟨⟨ε, fun _ hE => hl _ hE⟩, hε.trans_le (le_csInf ⟨_, htrial κ⟩ hl)⟩

theorem gl_critical_infimum :
    sInf (glInterfaceEnergies (1 / Real.sqrt 2)) = 0 := by
  have hl := (gl_interface_transition (1 / Real.sqrt 2) (by positivity)).2.1 rfl
  exact le_antisymm (csInf_le ⟨0, hl.2⟩ hl.1) (le_csInf ⟨0, hl.1⟩ (fun _ h => hl.2 h))

theorem gl_supercritical_infimum_neg {κ : ℝ} (h : 1 / Real.sqrt 2 < κ)
    (hb : BddBelow (glInterfaceEnergies κ)) :
    sInf (glInterfaceEnergies κ) < 0 := by
  have hp : 0 < κ := lt_trans (by positivity) h
  obtain ⟨E, hE, hn⟩ := (gl_interface_transition κ hp).2.2 h
  exact (csInf_le hb hE).trans_lt hn

end Coelestis.CondensedMatter
