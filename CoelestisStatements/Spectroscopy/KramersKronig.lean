import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# SP-16 · Kramers–Kronig relations for a single relaxation pole

For the susceptibility `χ(ω) = 1 / (a - iω)` with a positive decay rate `a`, both
dispersion relations follow from the complex principal value `PV ∫ χ(x)/(x-ω) dx = iπχ(ω)`.
This convention corresponds to the Fourier kernel `exp(+iωt)`. Both the outer cutoff and
the removed neighbourhood are symmetric about the observation frequency, and their limits
are independent. This statement covers the single-pole response family. General analytic susceptibilities are
listed as SP-08.
-/

namespace Coelestis.Spectroscopy

open Complex Filter Topology MeasureTheory Set

/-- Frequency response with one relaxation pole in the lower complex half-plane. -/
noncomputable def relaxationPole (a ω : ℝ) : ℂ :=
  ((a : ℂ) - (ω : ℂ) * I)⁻¹

/-- The symmetrically truncated Cauchy integral at `ω`, with outer radius `R` and hole
radius `ε`. Pairing the two sides gives the indicated integral over offsets. -/
noncomputable def dispersionCutoff (χ : ℝ → ℂ) (ω R ε : ℝ) : ℂ :=
  ∫ t in ε..R, (χ (ω + t) - χ (ω - t)) / (t : ℂ)

/-- The complex Kramers–Kronig relation for one relaxation pole. The limit in the
product filter allows the outer radius to grow and the inner radius to shrink independently. -/
theorem relaxationPole_kramersKronig {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Tendsto (fun (p : ℝ × ℝ) => dispersionCutoff (relaxationPole a) ω p.1 p.2)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.pi : ℂ) * relaxationPole a ω)) := by
  sorry

/-- The two real Kramers–Kronig relations, in unnormalized form. The cutoff integral
of the absorptive part tends to `π Re χ`, and that of the dispersive part to `−π Im χ`. -/
theorem relaxationPole_kramersKronig_components {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (relaxationPole a) ω p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (relaxationPole a ω).re)) ∧
      Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (relaxationPole a) ω p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * (relaxationPole a ω).im)) := by
  sorry

end Coelestis.Spectroscopy
