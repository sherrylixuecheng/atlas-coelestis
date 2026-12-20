import CoelestisStatements.Thermodynamics.VanDerWaalsCoexistence

/-!
# Existence of a van der Waals Maxwell pair below the critical temperature (TH-11 extension)

**Theory.** For a van der Waals isotherm `p(v) = RT/(v − b) − a/v²` (`maxwellVdwPressure`) below
the critical temperature, `27 b RT < 8 a` (i.e. `T < T_c = 8a/(27Rb)`, TH-42), there exist a
liquid volume `v_l`, a gas volume `v_g > v_l` and a pressure `p` forming a Maxwell coexistence
pair (`IsVdwMaxwellPair` of `VanDerWaalsCoexistence`): equal pressures and zero signed area.
Together with `vdw_maxwell_pair_unique` and `vdw_no_maxwell_pair_of_supercritical` this gives
existence and uniqueness of the coexistence pair exactly for `0 < T < T_c`.

**Setting and assumptions.** One mole of a classical van der Waals fluid; `0 < a` (`hA`),
`0 < b` (`hB`), `0 < RT` (`hRT`, positive absolute temperature) and the subcritical condition
`27 b RT < 8 a` (`hSub`). No further hypothesis is needed; in particular the case of a negative
lower spinodal pressure at low temperature is covered, because the proof never uses roots of
`p(v) = p` for a prescribed `p`.

**Version and method.** Lekner's parametric solution of the coexistence curve
(J. Lekner, "Parametric solution of the van der Waals liquid–vapor coexistence curve", Am. J. Phys. 50 (1982), doi:10.1119/1.12877), re-derived in the proof; the source is cited for
orientation only. With `x = v_l/b`, `z = v_g/b`, `x − 1 = c e^{−y}`, `z − 1 = c e^{y}` and
`c(y) = (sinh y cosh y − y)/(y cosh y − sinh y)`, every `y > 0` gives a Maxwell pair at the
reduced temperature `τ(y) = b RT/a = (x + z)(x − 1)(z − 1)/(x² z²)`; `τ` is continuous, tends to
`8/27` as `y → 0⁺` and to `0` as `y → ∞`, and the intermediate value theorem gives the pair.

**Not covered.** Monotonicity of `τ` (a parametrization of the whole coexistence curve), the
shape of the binodal, and critical exponents.

Statement file note: it imports the coexistence statement module (not only Mathlib) because
the conclusion uses `IsVdwMaxwellPair`.

Catalogue: extension of TH-11 (builds on TH-25 and the TH-11 coexistence module). Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- **Existence of a Maxwell coexistence pair below the critical temperature.** For `a, b > 0`,
`RT > 0` and `27 b RT < 8 a` (`T < T_c = 8a/(27Rb)`), there are volumes `v_l < v_g` and a
pressure `p` forming a Maxwell pair on the van der Waals isotherm. -/
theorem vdw_maxwell_pair_exists {a b RT : ℝ} (hA : 0 < a) (hB : 0 < b) (hRT : 0 < RT)
    (hSub : 27 * b * RT < 8 * a) : ∃ vl vg p, IsVdwMaxwellPair a b RT vl vg p := by
  sorry

end Coelestis.Thermodynamics
