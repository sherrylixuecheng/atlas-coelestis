import CoelestisStatements.AdvancedQuantum.LandauSchwartzCore

/-!
# QA-19 · Magnetic translations as unitaries on `L²(ℝ²)` commuting with the Landau Hamiltonian (statement)

**Theory.** For a charged particle in a uniform magnetic field in the plane, the magnetic
translations `(T_{(a,b)} ψ)(x, y) = e^{iφ(x,y)} ψ(x − a, y − b)`,
`φ(x, y) = (eB/ħ)((1 − α) a y − α b x)` (gauge `A = (−α B y, (1 − α) B x)`, QA-46's
`magneticTranslation`), act as unitaries on `L²(ℝ²)`, map `𝓢(ℝ², ℂ)` continuously into itself,
commute with the Landau-gauge Hamiltonian on Schwartz space and with its closure `H̄` (they map
the domain of `H̄` onto itself), and satisfy the Weyl relation `U_u U_v = e^{iθ(u,v)} U_v U_u`,
`θ(u, v) = (eB/ħ)(u₁v₂ − u₂v₁)`.

**Setting.** QA-37/QA-46 conventions: spinless particle, charge `e`, mass `m`, field `B` (no sign
conditions needed), Lebesgue measure on `ℝ × ℝ`. The Hamiltonian is `landauSchwartzHamiltonian m e B`
of `LandauSchwartzCore` (Landau gauge `α = 0`, domain the classes of Schwartz functions) and its
`LinearPMap.closure`. Unitaries are linear isometric equivalences of `L²`, characterised by acting
as `T_{(a,b)}` almost everywhere (which determines them).

**Assumptions.** All explicit in each statement: the gauge `α` (arbitrary for the unitary,
Schwartz invariance and Weyl relation; `α = 0` for the commutation with the Hamiltonian) and the
almost-everywhere characterisation of `U`, `V`.

**Not covered.** Strong continuity of `(a, b) ↦ U_{(a,b)}` and the projective representation as a
group homomorphism; the symmetric-gauge Hamiltonian on Schwartz space; commutation with `H̄` in
gauges `α ≠ 0`.

Catalogue: toward QA-19 (proposed QA-19.61–QA-19.65).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants

namespace Coelestis.AdvancedQuantum

/-- **Magnetic translations are unitary on `L²(ℝ²)`.** For every gauge `α`, all `e, B` and every
translation vector `(a, b)`, there is a linear isometric equivalence `U` of `L²(ℝ²)` acting as the
magnetic translation `T_{(a,b)}` almost everywhere. -/
theorem magneticTranslation_L2_unitary (α e B a b : ℝ) :
    ∃ U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2 := by
  sorry

/-- **Magnetic translations preserve Schwartz space.** For every gauge `α` the magnetic
translation `T_{(a,b)}` is a continuous linear map of `𝓢(ℝ², ℂ)` into itself. -/
theorem magneticTranslation_schwartz (α e B a b : ℝ) :
    ∃ T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ), ∀ s : 𝓢(ℝ × ℝ, ℂ), ∀ p : ℝ × ℝ,
      T s p = magneticTranslation α e B a b (fun x y => s (x, y)) p.1 p.2 := by
  sorry

/-- **Landau gauge: commutation on Schwartz space.** In the Landau gauge `α = 0`, for all
`m, e, B`, the magnetic translation on `𝓢(ℝ², ℂ)` commutes with the Schwartz-space Landau
Hamiltonian `schwartzLandauOp m e B`. -/
theorem magneticTranslation_schwartz_commute (m e B a b : ℝ) :
    ∃ T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ),
      (∀ s : 𝓢(ℝ × ℝ, ℂ), ∀ p : ℝ × ℝ,
        T s p = magneticTranslation 0 e B a b (fun x y => s (x, y)) p.1 p.2) ∧
      ∀ s : 𝓢(ℝ × ℝ, ℂ), schwartzLandauOp m e B (T s) = T (schwartzLandauOp m e B s) := by
  sorry

/-- **Magnetic translations commute with the closed Landau Hamiltonian.** In the Landau gauge,
for all `m, e, B` and every translation vector `(a, b)`: every unitary `U` of `L²(ℝ²)` acting as
the magnetic translation `T_{(a,b)}` almost everywhere maps the Schwartz core and the domain of
the closure `H̄` of the Schwartz-core Landau Hamiltonian onto themselves, and commutes with the
operator on each: `H̄ U f = U H̄ f`. -/
theorem magneticTranslation_L2_commute_closure (m e B a b : ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation 0 e B a b (fun x y => f (x, y)) p.1 p.2) :
    (∀ f, U f ∈ (landauSchwartzHamiltonian m e B).domain ↔
        f ∈ (landauSchwartzHamiltonian m e B).domain) ∧
    (∀ f (hf : f ∈ (landauSchwartzHamiltonian m e B).domain)
        (hUf : U f ∈ (landauSchwartzHamiltonian m e B).domain),
      landauSchwartzHamiltonian m e B ⟨U f, hUf⟩ = U (landauSchwartzHamiltonian m e B ⟨f, hf⟩)) ∧
    (∀ f, U f ∈ (landauSchwartzHamiltonian m e B).closure.domain ↔
        f ∈ (landauSchwartzHamiltonian m e B).closure.domain) ∧
    ∀ f (hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
        (hUf : U f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      (landauSchwartzHamiltonian m e B).closure ⟨U f, hUf⟩ =
        U ((landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩) := by
  sorry

/-- **Weyl relation on `L²(ℝ²)`.** For every gauge `α` and all `e, B`, unitaries `U`, `V` acting
almost everywhere as the magnetic translations by `u = (a, b)` and `v = (a', b')` satisfy
`U V = e^{iθ(u,v)} V U` with `θ(u, v) = (eB/ħ)(a b' − a' b)`. -/
theorem magneticTranslation_L2_weyl (α e B a b a' b' : ℝ)
    (U V : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2)
    (hV : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (V f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a' b' (fun x y => f (x, y)) p.1 p.2)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    U (V f) = cexp (I * ((e * B / (ℏ : ℝ) * (a * b' - a' * b) : ℝ) : ℂ)) • V (U f) := by
  sorry

end Coelestis.AdvancedQuantum
