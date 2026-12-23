import Coelestis.ChemicalEngineering.GraetzParentScopeClosed

set_option autoImplicit false
namespace Coelestis.ChemicalEngineering

/- The parent theorem is exactly CE-26 (`graetz_finite_radial_scope_closed`). A joint witness
   of all hypotheses needs the first Graetz eigenfunction (a confluent hypergeometric profile,
   λ₁ ≈ 7.313); the CE-26 tests check the separate parts. Here the re-export is checked to have
   the same statement. -/
example : @graetz_parent_scope_closed = @graetz_finite_radial_scope_closed := rfl

end Coelestis.ChemicalEngineering

namespace Coelestis.ChemicalEngineering

example :
    ((∫ r in (0 : ℝ)..1, r * (0 : ℝ)^2) =
        0 * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (0 : ℝ)^2)) ∧
      (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (0 : ℝ) * (0 : ℝ)) = 0 := by
  exact graetz_parent_energy_orthogonality
    (fun _ : ℝ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    0 1 continuous_const continuous_const continuous_const continuous_const
    (by intro r hr; simpa using (hasDerivAt_const r 0))
    (by intro r hr; simpa using (hasDerivAt_const r 0))
    (by intro r hr; simp) (by intro r hr; simp)
    (by intro r hr; simpa using (hasDerivAt_const r 0))
    (by intro r hr; simpa using (hasDerivAt_const r 0))
    (by simp) (by simp) (by simp) (by simp) (by norm_num)

end Coelestis.ChemicalEngineering
