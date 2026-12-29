import CoelestisStatements.Microstructure.AllenCahnRadialTrapping

/-!
# MK-14 · Shift and amplitude barriers on a fixed radial annulus

The scalar Allen–Cahn equation in diffusive scaling has the tanh
standing wave `allenCahnWave ε`. For a spherical reference radius
following mean-curvature speed `R' = -m/R`, this module constructs
differential upper and lower barriers on a fixed positive annulus.
The construction uses horizontal shift `δ exp((2m/a²+4)t)` and
amplitude correction `ε²`. Near the shifted interface the time shift
dominates the radial residual and the possibly adverse reaction.
Away from the shifted interface a quantitative tanh tail bound makes
the radial error smaller than the favorable reaction correction.

The same tail estimate orders both barriers against pure Dirichlet
values −1 and +1 at the inner and outer boundaries, when the shifted
centres stay separated from those boundaries. The Allen–Cahn
sharp-interface context is Evans, Soner and Souganidis (1992),
`evans1992phase`, doi:10.1002/cpa.3160450903, and Chen (1992),
`chen1992generation`, doi:10.1016/0022-0396(92)90146-e.
The result concerns explicit classical barriers before extinction
while the reference radius stays within the annulus.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Microstructure

/-- Positive time-dependent horizontal displacement of each annulus barrier. -/
noncomputable def allenCahnAnnulusMargin (a m δ t : ℝ) : ℝ :=
  δ * Real.exp ((2 * (m / a ^ 2) + 4) * t)

/-- Choose `σ = 1` for the upper barrier and `σ = -1` for the lower one. -/
noncomputable def allenCahnAnnulusBarrier (ε a m δ σ : ℝ) (R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  allenCahnWave ε (p.2 - R p.1 + σ * allenCahnAnnulusMargin a m δ p.1) + σ * ε ^ 2

/-- Radial Allen–Cahn residual at positive spatial radius. -/
noncomputable def allenCahnAnnulusResidual (ε m : ℝ) (u : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u (s, x)) t -
    (deriv (deriv (fun y => u (t, y))) x + m / x * deriv (fun y => u (t, y)) x +
      1 / ε ^ 2 * (u (t, x) - u (t, x) ^ 3))

/-- Beyond distance δ the profile is within ε² of its corresponding
pure phase, with slope at most ε. -/
theorem allenCahn_annulus_wave_tail (ε δ z : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hThin : 4 * ε ≤ δ ^ 2) (hz : δ ≤ |z|) :
    1 - allenCahnWave ε z ^ 2 ≤ ε ^ 2 ∧ deriv (allenCahnWave ε) z ≤ ε := by
  sorry

/-- The explicit shifted, amplitude-corrected profiles have their
respective differential barrier signs on the positive annulus. -/
theorem allenCahn_annulus_barrier_residual (ε a m δ σ : ℝ) (R : ℝ → ℝ) (t x : ℝ)
    (ha : 0 < a) (hm : 0 ≤ m) (hδ : 0 < δ) (hε : 0 < ε) (hSmall : ε ≤ 1 / 4)
    (hThin : 4 * ε ≤ δ ^ 2) (hDrift : m / a * ε ≤ 1) (hEpsδ : ε ≤ δ)
    (hσ : σ = -1 ∨ σ = 1) (ht : 0 ≤ t) (hx : a ≤ x) (hR : a ≤ R t)
    (hFlow : HasDerivAt R (-(m / R t)) t) :
    0 ≤ σ * allenCahnAnnulusResidual ε m (allenCahnAnnulusBarrier ε a m δ σ R) t x := by
  sorry

/-- Sufficient separation of the shifted centres gives the pure-phase
orders at both fixed boundaries. -/
theorem allenCahn_annulus_barrier_boundary (ε a b m δ : ℝ) (R : ℝ → ℝ) (t : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hThin : 4 * ε ≤ δ ^ 2)
    (hInner : a + allenCahnAnnulusMargin a m δ t + δ ≤ R t)
    (hOuter : R t + allenCahnAnnulusMargin a m δ t + δ ≤ b) :
    (allenCahnAnnulusBarrier ε a m δ (-1) R (t, a) ≤ -1 ∧
      -1 ≤ allenCahnAnnulusBarrier ε a m δ 1 R (t, a)) ∧
    (allenCahnAnnulusBarrier ε a m δ (-1) R (t, b) ≤ 1 ∧
      1 ≤ allenCahnAnnulusBarrier ε a m δ 1 R (t, b)) := by
  sorry

end Coelestis.Microstructure
