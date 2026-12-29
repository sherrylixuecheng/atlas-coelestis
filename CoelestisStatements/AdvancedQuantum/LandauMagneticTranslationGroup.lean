import CoelestisStatements.AdvancedQuantum.LandauSchwartzCore

/-!
# QA-19 · Magnetic translations as a strongly continuous projective representation; the core `C_c^∞(ℝ²)` (statement)

**Theory.** The magnetic translations `(T_u ψ)(p) = e^{iφ_u(p)} ψ(p − u)`,
`φ_u(x, y) = (eB/ħ)((1 − α) u₁ y − α u₂ x)` (gauge `A = (−α B y, (1 − α) B x)`, QA-46's
`magneticTranslation`), realised as unitaries `U u` of `L²(ℝ²)`, form a strongly continuous
projective unitary representation of `ℝ²`: `u ↦ U u f` is continuous, `U 0 = 1`, and
`U u U v = e^{iω(u,v)} U (u + v)` with the gauge-dependent cocycle
`ω(u, v) = (eB/ħ)(α u₁ v₂ − (1 − α) u₂ v₁)`. The smooth compactly supported functions form a
core for the Landau-gauge Hamiltonian: its restriction to `C_c^∞(ℝ²)` has the same closure as on
`𝓢(ℝ²)`, and for `m, e, B > 0` it is essentially self-adjoint there.

**Setting.** QA-37/QA-46 conventions; Lebesgue measure on `ℝ × ℝ`; unitaries are linear isometric
equivalences of `L²`, characterised by acting as `T_u` almost everywhere. The Hamiltonian is
`landauSchwartzHamiltonian m e B` of `LandauSchwartzCore` (Landau gauge, domain the Schwartz
classes); `C_c^∞(ℝ²)` is the submodule of `L²` classes a.e. equal to a smooth compactly supported
function (characterised by the membership clause).

**Assumptions.** All explicit: the gauge `α` (arbitrary for the representation); no sign
conditions on `m, e, B` for the core statement; `m, e, B > 0` for essential self-adjointness.

**Not covered.** Commutation with `H̄` in gauges `α ≠ 0`; the Stone generators (magnetic momenta);
weak eigenfunctions in `𝒟'(ℝ²)`; the spectral measure.

Catalogue: toward QA-19 (proposed QA-19.66–QA-19.70).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants Filter Topology
open scoped ContDiff Pointwise

namespace Coelestis.AdvancedQuantum

/-- **Strong continuity of the magnetic translations.** For every gauge `α` and all `e, B`, every
family of unitaries `U u` of `L²(ℝ²)` acting almost everywhere as the magnetic translations `T_u`
is strongly continuous: `u ↦ U u f` is continuous for every `f ∈ L²(ℝ²)`. -/
theorem magneticTranslation_L2_strongContinuous (α e B : ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U u f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B u.1 u.2 (fun x y => f (x, y)) p.1 p.2)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Continuous fun u : ℝ × ℝ => U u f := by
  sorry

/-- **Projective representation.** For every gauge `α` and all `e, B`, a family of unitaries
`U u` of `L²(ℝ²)` acting almost everywhere as the magnetic translations `T_u` satisfies `U 0 = 1`
and `U u (U v f) = e^{iω(u,v)} U (u + v) f` with the gauge-dependent cocycle
`ω(u, v) = (eB/ħ)(α u₁ v₂ − (1 − α) u₂ v₁)`. -/
theorem magneticTranslation_L2_projective (α e B : ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U u f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B u.1 u.2 (fun x y => f (x, y)) p.1 p.2) :
    U 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∧
    ∀ (u v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      U u (U v f) = cexp (I * ((e * B / (ℏ : ℝ) * (α * u.1 * v.2 - (1 - α) * u.2 * v.1) : ℝ) : ℂ)) •
        U (u + v) f := by
  sorry

/-- **Strongly continuous projective unitary representation.** For every gauge `α` and all
`e, B` there is a family `U` of unitaries of `L²(ℝ²)` acting almost everywhere as the magnetic
translations, with `U 0 = 1`, `U u U v = e^{iω(u,v)} U (u + v)`,
`ω(u, v) = (eB/ħ)(α u₁ v₂ − (1 − α) u₂ v₁)`, and `u ↦ U u f` continuous for every `f`. -/
theorem magneticTranslation_L2_representation (α e B : ℝ) :
    ∃ U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      (∀ (u : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U u f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => magneticTranslation α e B u.1 u.2 (fun x y => f (x, y)) p.1 p.2) ∧
      U 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∧
      (∀ (u v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
        U u (U v f) = cexp (I * ((e * B / (ℏ : ℝ) * (α * u.1 * v.2 - (1 - α) * u.2 * v.1) : ℝ) : ℂ)) •
          U (u + v) f) ∧
      ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), Continuous fun u : ℝ × ℝ => U u f := by
  sorry

/-- **`C_c^∞(ℝ²)` is a core for the Landau Hamiltonian.** For all `m, e, B`, the `L²` classes
of smooth compactly supported functions form a submodule `S` contained in the Schwartz domain of
the Landau-gauge Hamiltonian `landauSchwartzHamiltonian m e B`; the restriction of that operator to
`S` has the same closure as the operator on `𝓢(ℝ²)`, and `S` is a core of the closure. -/
theorem landauSchwartzHamiltonian_compactSupport_core (m e B : ℝ) :
    ∃ S : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), f ∈ S ↔ ∃ g : ℝ × ℝ → ℂ,
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (f : ℝ × ℝ → ℂ) =ᵐ[volume] g) ∧
      S ≤ (landauSchwartzHamiltonian m e B).domain ∧
      ((landauSchwartzHamiltonian m e B).domRestrict S).closure =
        (landauSchwartzHamiltonian m e B).closure ∧
      (landauSchwartzHamiltonian m e B).closure.HasCore S := by
  sorry

/-- **Essential self-adjointness on `C_c^∞(ℝ²)`.** For `m, e, B > 0` the Landau-gauge
Hamiltonian restricted to the `L²` classes of smooth compactly supported functions is essentially
self-adjoint, with the same closure as on `𝓢(ℝ²)`. -/
theorem landauSchwartzHamiltonian_compactSupport_essentiallySelfAdjoint (m e B : ℝ)
    (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) :
    ∃ S : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), f ∈ S ↔ ∃ g : ℝ × ℝ → ℂ,
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (f : ℝ × ℝ → ℂ) =ᵐ[volume] g) ∧
      ((landauSchwartzHamiltonian m e B).domRestrict S).IsEssentiallySelfAdjoint ∧
      ((landauSchwartzHamiltonian m e B).domRestrict S).closure =
        (landauSchwartzHamiltonian m e B).closure := by
  sorry

end Coelestis.AdvancedQuantum
