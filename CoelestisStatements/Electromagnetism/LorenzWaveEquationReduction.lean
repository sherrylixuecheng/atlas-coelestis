import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.GreenOperators
import Physlib.Electromagnetism.Kinematics.EMPotential
import Physlib.Electromagnetism.Dynamics.CurrentDensity
import Physlib.Electromagnetism.Kinematics.GaugeTransformation
import ContinuumMechanics.Elastostatics.Variational
import PhyslibAlpha.Electromagnetism.BoxChargeConservation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# The Lorenz-gauge wave reduction of Maxwell's equations (EL-52)

In flat Cartesian coordinates the field tensor is the antisymmetrized raised
gradient. Its ordinary divergence equals the wave operator of the potential
minus a raised gradient of its divergence. For a Lorenz-gauge potential the
last term vanishes, leaving the inhomogeneous wave equation componentwise.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset
open scoped ContDiff

/-- In Lorenz gauge the divergence of the field tensor is the wave operator on the potential. -/
theorem lorenz_field_divergence_wave {n : ℕ} (η : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hLorenz : (fun x => ∑ i, pd (A i) i x) = 0) (j : Fin n) (x : Fin n → ℝ) :
    (∑ i, pd (fun y => η i * pd (A j) i y - η j * pd (A i) j y) i x) =
      ∑ i, η i * pd (pd (A j) i) i x := by
  sorry

end Coelestis.Electromagnetism

/-! ## Appended section: retarded potentials of a conserved current are in Lorenz gauge (EL-08 restore)

Marker: EL-08 restore, propositions EL-52.2 and EL-52.3 (draft numbering), written by
Claude Opus 5.5 medium.

Space-time is Physlib's `SpaceTime d` with `c = 1`; the d'Alembertian is PhyslibAlpha's
`smoothWaveOperator = ∑ ν, η ν ν ∂_ν ∂_ν = ∂ₜ² − Δ`. For a smooth compactly supported Lorentz
current `J`, each component of the retarded potential `A_ret^μ` is the real scalar retarded
solution of `□ u = J^μ` (PhyslibAlpha `realRetardedGreenOperator`, the scalar retarded solution of
EL-08.1/EL-08.2). The divergence `∂_μ A_ret^μ` solves `□ D = ∂_μ J^μ`, which vanishes by the
continuity equation; it is supported in the causal future of the compact support of `J`, so the
uniqueness of past-compact solutions of the wave equation (QF-17, `pastCompact_unique`) gives
`D = 0`. Units: `μ₀` is absorbed into `J`.
-/

section RetardedLorenz

open Electromagnetism Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime
  minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The `μ`-th component of a smooth compactly supported Lorentz current as a real test field. -/
noncomputable def currentComponent {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (μ : Fin 1 ⊕ Fin d) : TestField d ℝ :=
  ⟨⟨fun x => J x μ, (Lorentz.Vector.coordCLM μ).contDiff.comp hJ⟩,
    hJc.comp_left (g := fun v : Lorentz.Vector d => v μ) rfl⟩

/-- The retarded potential of a smooth compactly supported current: componentwise, the real
scalar retarded solution of `□ A^μ = J^μ`. -/
noncomputable def retardedPotential {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) : ElectromagneticPotential d :=
  ⟨fun x => ⟨fun μ =>
    ((realRetardedGreenOperator (d := d) 0).toLinearMap (currentComponent J hJ hJc μ) :
      SpaceTime d → ℝ) x⟩⟩

/-- Each component of the retarded potential solves the inhomogeneous wave equation
`(∂ₜ² − Δ) A^μ = J^μ` (with `c = 1`) and is supported in the causal future of the support of `J`. -/
theorem retardedPotential_wave_equation {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (μ : Fin 1 ⊕ Fin d) :
    ContDiff ℝ ∞ (fun x => retardedPotential J hJ hJc x μ) ∧
    (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => retardedPotential J hJ hJc x μ))) =
      (fun x => J x μ) ∧
    tsupport (fun x => retardedPotential J hJ hJc x μ) ⊆
      (causalRelation d).causalFuture (tsupport J) := by
  sorry

/-- **Retarded potentials are in Lorenz gauge.** For a smooth compactly supported current obeying
the continuity equation `∂_μ J^μ = 0`, the componentwise retarded potential satisfies the Lorenz
condition `∂_μ A_ret^μ = 0` everywhere. -/
theorem retardedPotential_lorenz {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (hCont : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) (x : SpaceTime d) :
    ∑ μ, ∂_ μ (fun y => retardedPotential J hJ hJc y μ) x = 0 := by
  sorry

end Coelestis.Electromagnetism

end RetardedLorenz

/-! ## Appended section: existence of the Lorenz gauge (EL-07 restore)

Marker: EL-07 restore, propositions EL-52.4 to EL-52.6 (draft numbering), written by
Claude Opus 5.5 medium.

Space-time is Physlib's `SpaceTime d` with `c = 1` and the d'Alembertian `□ = ∑ ν, η ν ν ∂_ν ∂_ν`
(PhyslibAlpha `smoothWaveOperator`). For a smooth potential `A` whose divergence `∂_μ A^μ` has
compact support in space-time, the gauge function `χ` is the real scalar retarded solution of
`□ χ = −∂_μ A^μ` (PhyslibAlpha `realRetardedGreenOperator`, the scalar retarded solution of EL-08 and
QF-17). Physlib's gauge transformation `A^μ ↦ A^μ + η^{μμ} ∂_μ χ` then has divergence
`∂_μ A^μ + □ χ = 0`, and leaves the field-strength tensor unchanged (EL-07.1). The same holds
for a divergence with past-compact support, using PhyslibAlpha's glued retarded solution on
past-compact sources (EL-52.5). For an arbitrary smooth potential (EL-52.6) a time cutoff splits
the divergence into a part supported after `t = 0`, solved retardedly, and a part supported before
`t = 1`, solved with the advanced solution.
-/

section LorenzGaugeExistence

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- **Existence of the Lorenz gauge.** Every smooth potential whose divergence `∂_μ A^μ` has
compact support in space-time is gauge-equivalent to a potential in Lorenz gauge: there is a
smooth gauge function `χ`, supported in the causal future of the support of `∂_μ A^μ`, such that
the gauge-transformed potential satisfies `∂_μ A'^μ = 0` and has the same field-strength tensor. -/
theorem lorenz_gauge_exists {d : ℕ} (A : ElectromagneticPotential d) (hA : ContDiff ℝ ∞ A)
    (hDiv : HasCompactSupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) :
    ∃ χ : SpaceTime d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ (causalRelation d).causalFuture
        (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  sorry

/-- **Existence of the Lorenz gauge, past-compact divergence.** The same conclusion holds when the
support of `∂_μ A^μ` is only past-compact (its intersection with the causal past of every compact
set is compact), for instance when `A` is in Lorenz gauge before some time. The gauge function is
the glued retarded solution of `□ χ = −∂_μ A^μ` on past-compact sources (PhyslibAlpha
`retardedSection`). -/
theorem lorenz_gauge_exists_of_pastCompact {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A)
    (hDiv : (causalRelation d).IsPastCompact (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x))) :
    ∃ χ : SpaceTime d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ (causalRelation d).causalFuture
        (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  sorry

/-- **Existence of the Lorenz gauge for every smooth potential.** For every smooth potential `A`
there is a smooth gauge function `χ` with `∂_μ (A + ∂χ)^μ = 0`; the field-strength tensor is
unchanged. The divergence is split by a time cutoff into a part supported after `t = 0`
(past-compact, retarded solution) and a part supported before `t = 1` (future-compact, advanced
solution). -/
theorem lorenz_gauge_exists_smooth {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) :
    ∃ χ : SpaceTime d → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  sorry

end Coelestis.Electromagnetism

end LorenzGaugeExistence

/-! ## Appended section: covariant continuity from the (t, x) continuity equation (EL-08 bridge)

Marker: EL-08 bridge, propositions EL-52.7 and EL-52.8 (draft numbering), written by
Claude Opus 5.5 medium.

With Physlib's `chargeDensity c J = (1/c) J⁰` and `currentDensity c J = (Jⁱ)`, read in the time and
space coordinates `toTimeAndSpace c`, the (t, x) continuity equation `∂ₜ ρ + ∇·j = 0` (EL-05.5)
is the covariant equation `∂_μ J^μ = 0` (EL-52.7). For a smooth compactly supported current that
sources a smooth Maxwell solution in three dimensions, EL-05.5 and EL-52.3 then put its retarded
potential in Lorenz gauge with no further hypothesis (EL-52.8).
-/

section ContinuityBridge

open Electromagnetism Minkowski SpaceTime Time Space
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The (t, x) continuity equation for a differentiable Lorentz current, in any units `c`, is the
covariant continuity equation `∂_μ J^μ = 0`. -/
theorem covariant_continuity_of_timeSpace {d : ℕ} (c : SpeedOfLight)
    (J : LorentzCurrentDensity d) (hJ : Differentiable ℝ J)
    (hCont : ∀ (t : Time) (x : Space d),
      ∂ₜ (fun t => J.chargeDensity c t x) t + (∇ ⬝ J.currentDensity c t) x = 0)
    (x : SpaceTime d) : ∑ μ, ∂_ μ (fun y => J y μ) x = 0 := by
  sorry

/-- **Retarded potentials of a Maxwell source are in Lorenz gauge.** In three dimensions, if a
smooth compactly supported current `J₄` sources a smooth Maxwell solution `V` (`IsExtrema`), its
retarded potential satisfies the Lorenz condition: the continuity equation is derived (EL-05.5)
rather than assumed. -/
theorem retardedPotential_lorenz_of_isExtrema {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (J₄ : LorentzCurrentDensity 3) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J₄)
    (hJc : HasCompactSupport J₄) (hMax : ElectromagneticPotential.IsExtrema 𝓕 V J₄)
    (x : SpaceTime 3) :
    ∑ μ, ∂_ μ (fun y => retardedPotential J₄ hJ hJc y μ) x = 0 := by
  sorry

end Coelestis.Electromagnetism

end ContinuityBridge
