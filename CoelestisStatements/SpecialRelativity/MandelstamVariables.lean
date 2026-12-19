import CoelestisStatements.SpecialRelativity.TwoBodyKinematics

/-!
# SR-13 supplement · Mandelstam variables t and u and the sum rule s + t + u = Σ m²c²

**Theory.** For a two-to-two reaction `a + b → c + d` with four-momenta `p_a, p_b` (incoming) and
`p_c, p_d` (outgoing), the Mandelstam invariants are
`s = ⟨p_a + p_b, p_a + p_b⟩`, `t = ⟨p_a − p_c, p_a − p_c⟩` and `u = ⟨p_a − p_d, p_a − p_d⟩`.
Under four-momentum conservation and the four mass shells, `s + t + u` is the sum of the
squared masses times `c²`, and each invariant has its equivalent crossed form
(`s = ⟨p_c + p_d, ·⟩`, `t = ⟨p_b − p_d, ·⟩`, `u = ⟨p_b − p_c, ·⟩`).

**Setting.** Physlib's `Lorentz.Vector 3` with the Minkowski product `⟪·, ·⟫ₘ` of signature
`(+, −, −, −)`, the speed of light `c` explicit as in SR-06 and SR-13 (`⟪p, p⟫ₘ = m² c²`).
`s` is SR-13's `mandelstamS`.

**Assumptions** (explicit hypotheses): conservation `p_a + p_b = p_c + p_d` and the mass shells
`⟪p_i, p_i⟫ₘ = m_i² c²`. Positivity of energies and of masses is not needed; the sum rule is an
algebraic identity of the bilinear form.

**Version.** Real four-vectors, one fixed labelling of the final particles (`t` from `a → c`).

**Proof sketch.** Expand the three quadratic forms bilinearly, substitute `p_d = p_a + p_b − p_c`
and use symmetry of the Minkowski product.

**Not covered.** Physical regions of the Mandelstam plane (Kibble function), crossing symmetry of
amplitudes, the centre-of-momentum expressions of `t` in terms of the scattering angle.

Catalogue parent SR-13 (extends SR-13.5). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

/-- The Mandelstam invariant `t = ⟨p_a − p_c, p_a − p_c⟩` (momentum transfer from `a` to `c`). -/
noncomputable def mandelstamT (pa pc : Lorentz.Vector 3) : ℝ := ⟪pa - pc, pa - pc⟫ₘ

/-- The Mandelstam invariant `u = ⟨p_a − p_d, p_a − p_d⟩` (momentum transfer from `a` to `d`). -/
noncomputable def mandelstamU (pa pd : Lorentz.Vector 3) : ℝ := ⟪pa - pd, pa - pd⟫ₘ

/-- **Crossed forms of the Mandelstam invariants.** Under conservation `p_a + p_b = p_c + p_d`,
`s = ⟨p_c + p_d, p_c + p_d⟩`, `t = ⟨p_b − p_d, p_b − p_d⟩` and `u = ⟨p_b − p_c, p_b − p_c⟩`. -/
theorem mandelstam_crossed {pa pb pc pd : Lorentz.Vector 3} (hCons : pa + pb = pc + pd) :
    mandelstamS pa pb = ⟪pc + pd, pc + pd⟫ₘ ∧
      mandelstamT pa pc = ⟪pb - pd, pb - pd⟫ₘ ∧
      mandelstamU pa pd = ⟪pb - pc, pb - pc⟫ₘ := by
  sorry

/-- **Mandelstam sum rule.** For `a + b → c + d` with conserved four-momentum and on-shell
particles, `s + t + u = (m_a² + m_b² + m_c² + m_d²) c²`. -/
theorem mandelstam_sum {ma mb mc md c : ℝ} {pa pb pc pd : Lorentz.Vector 3}
    (hCons : pa + pb = pc + pd)
    (ha : ⟪pa, pa⟫ₘ = ma ^ 2 * c ^ 2) (hb : ⟪pb, pb⟫ₘ = mb ^ 2 * c ^ 2)
    (hc : ⟪pc, pc⟫ₘ = mc ^ 2 * c ^ 2) (hd : ⟪pd, pd⟫ₘ = md ^ 2 * c ^ 2) :
    mandelstamS pa pb + mandelstamT pa pc + mandelstamU pa pd =
      (ma ^ 2 + mb ^ 2 + mc ^ 2 + md ^ 2) * c ^ 2 := by
  sorry

end Coelestis.SpecialRelativity
