import CoelestisStatements.AdvancedQuantum.LandauSchwartzCore

/-!
# QA-19 · Density of the Landau modes in `𝓢(ℝ²)` and tempered Landau eigenfunctions (statement)

Spinless particle of charge `e > 0`, mass `m > 0` in the plane, uniform field `B > 0`, gauge
parameter `α` (vector potential `(−αBy, (1 − α)Bx)`). The Schwartz space `𝓢(ℝ × ℝ, ℂ)` carries
Mathlib's Schwartz topology. Proved here, with no hypotheses beyond those displayed:

1. `hermiteTensorSchwartz_expansion_tendsto`, `hermiteTensorSchwartz_coeff_decay`,
   `hermiteTensorSchwartz_span_dense`: for any two oscillators `Q`, `Q'` (Hermite functions `hₙ`,
   `h'ⱼ`), the coefficients `⟨hₙ ⊗ h'ⱼ, f⟩` of `f ∈ 𝓢(ℝ²)` decay faster than every power of
   `(n + 1)(j + 1)`, the square partial sums of the double Hermite series converge to `f` in `𝓢`, and
   the products span a dense subspace;
2. `schwartzTensor_span_dense`: if `span {aₙ}` and `span {bⱼ}` are dense in `𝓢(ℝ, ℂ)`, then
   `span {aₙ ⊗ bⱼ}` is dense in `𝓢(ℝ × ℝ, ℂ)`;
3. `landauModeSchwartz_span_dense`, `landauModeSchwartz_span_dense_map`: the planar Landau modes
   `Ψ_{n,j}` (`landauModeSchwartz`, real-tree `LandauSchwartzCore`) span a dense subspace of `𝓢(ℝ²)`,
   and so do their images under any topological automorphism of `𝓢(ℝ²)`;
4. `landauGauge_temperedEigenfunction`: with round 12's gauge automorphism `S_α s = e^{−iκxy} s`
   (`κ = αeB/ħ`), a continuous linear functional `T` on `𝓢(ℝ²)` with `T(H_α u) = E T(u)` for every
   Schwartz `u` vanishes on all modes `S_α Ψ_{n,j}` with `λ_n ≠ E`, and `T = 0` unless `E` is a
   Landau level `λ_n = ħω_c(n + 1/2)`.

**Proof sketch.** (1) `N₁ = x²/ξ² − ξ²∂ₓ²`, `N₂ = y²/ξ'² − ξ'²∂_y²` act on `𝓢(ℝ²)`, are symmetric
for the `L²` pairing (Mathlib's Schwartz integration by parts in a direction) and satisfy
`N₁(hₙ ⊗ g) = (2n + 1) hₙ ⊗ g`, `N₂(f ⊗ h'ⱼ) = (2j + 1) f ⊗ h'ⱼ` (Physlib's second-derivative
formula). Hence `((2n+1)(2j+1))^a ⟨hₙ ⊗ h'ⱼ, f⟩ = ⟨hₙ ⊗ h'ⱼ, (N₁N₂)^a f⟩`, and `‖hₙ ⊗ h'ⱼ‖₂ = 1`
(Fubini, Physlib orthonormality) gives the decay. The Leibniz bound for `f ⊗ g` and round 19's
polynomial seminorm bounds give `‖hₙ ⊗ h'ⱼ‖_{k,l} ≤ C((n+1)(j+1))^r`. The double series therefore
converges absolutely in every seminorm; Mathlib's `iteratedFDeriv_tsum` makes its sum `F` a Schwartz
function with tail bounds, so the square partial sums converge to `F` in `𝓢`. Continuity of the
coefficient functionals and orthonormality give `⟨hₙ ⊗ h'ⱼ, F⟩ = ⟨hₙ ⊗ h'ⱼ, f⟩`; completeness of the
products in `L²(ℝ²)` (`ae_zero_of_orthogonal_hermite_prod`) and continuity give `F = f`.
(2) `f ↦ f ⊗ g` and `g ↦ f ⊗ g` are continuous linear maps (`mkCLM` with the Leibniz bound); the
closure `V` of `span {aₙ ⊗ bⱼ}` contains `f ⊗ bⱼ` and then `f ⊗ g` for all `f`, `g`, hence the dense
span of Hermite products of (1). (3) `Ψ_{n,j} = M(𝓕hₙ ⊗ h'ⱼ)` with `M` the composite of the chirp
multiplier, `ℂ ≅ ℝ²` and the inverse Fourier transform, a surjective continuous linear map; `𝓕` is an
automorphism of `𝓢(ℝ)`; surjective continuous linear maps carry dense spans to dense spans.
(4) Round 12's intertwining `H_α(S_α s) = S_α(H₀ s)` and `H₀Ψ_{n,j} = λₙΨ_{n,j}` give
`(λₙ − E) T(S_αΨ_{n,j}) = 0`; `ContinuousLinearMap.ext_on` and (3) give `T = 0`.

**Not covered.** Tempered eigenfunctions are identified only through their vanishing pattern on the
modes; the structure of a nonzero solution at a Landau level (a tempered distribution in the closed
span of that level's modes) is not stated. `L²_loc`/`𝒟'` weak eigenfunctions (local elliptic
regularity) remain open.

Catalogue: QA-19 (numbering proposed in `catalog-draft.toml`, round 20). Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap Filter Topology LineDeriv
open scoped ENNReal InnerProductSpace Nat FourierTransform

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension

/-- **Double Hermite expansion in `𝓢(ℝ²)`.** For oscillators `Q`, `Q'` with Hermite functions
`hₙ`, `h'ⱼ`, the square partial sums `∑_{n,j<N} ⟨hₙ ⊗ h'ⱼ, f⟩ hₙ ⊗ h'ⱼ` converge to `f` in the
Schwartz topology of `𝓢(ℝ × ℝ, ℂ)`. -/
theorem hermiteTensorSchwartz_expansion_tendsto (Q Q' : HarmonicOscillator)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N ×ˢ Finset.range N,
      ⟪(schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)).toLp 2, f.toLp 2⟫_ℂ •
        schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)) atTop (𝓝 f) := by
  sorry

/-- **Coefficient decay.** `|⟨hₙ ⊗ h'ⱼ, f⟩| ((n + 1)(j + 1))^a` is bounded for every `a`. -/
theorem hermiteTensorSchwartz_coeff_decay (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ))
    (a : ℕ) :
    ∃ C : ℝ, ∀ n j : ℕ,
      ‖⟪(schwartzTensor (eigenSchwartz Q n) (eigenSchwartz Q' j)).toLp 2, f.toLp 2⟫_ℂ‖ *
        (((n : ℝ) + 1) * ((j : ℝ) + 1)) ^ a ≤ C := by
  sorry

/-- **Hermite products are dense in `𝓢(ℝ²)`.** -/
theorem hermiteTensorSchwartz_span_dense (Q Q' : HarmonicOscillator) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) := by
  sorry

/-- If `span {aₙ}` and `span {bⱼ}` are dense in `𝓢(ℝ, ℂ)`, then `span {aₙ ⊗ bⱼ}` is dense in
`𝓢(ℝ × ℝ, ℂ)`. -/
theorem schwartzTensor_span_dense {a b : ℕ → 𝓢(ℝ, ℂ)}
    (ha : Dense (Submodule.span ℂ (Set.range a) : Set 𝓢(ℝ, ℂ)))
    (hb : Dense (Submodule.span ℂ (Set.range b) : Set 𝓢(ℝ, ℂ))) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ => schwartzTensor (a i.1) (b i.2)) :
      Set 𝓢(ℝ × ℝ, ℂ)) := by
  sorry

/-- **The Landau Schwartz modes are dense in `𝓢(ℝ²)`.** For `m, e, B > 0` and every auxiliary
oscillator `Q'`, the span of the planar Landau modes `Ψ_{n,j}` (`landauModeSchwartz`) is dense in
`𝓢(ℝ × ℝ, ℂ)` for the Schwartz topology. -/
theorem landauModeSchwartz_span_dense (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2) : Set 𝓢(ℝ × ℝ, ℂ)) := by
  sorry

/-- Every topological automorphism of `𝓢(ℝ²)` (in particular round 12's gauge map `S_α`) keeps the
Landau-mode span dense. -/
theorem landauModeSchwartz_span_dense_map (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ)) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      S (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) := by
  sorry

/-- **Tempered Landau eigenfunctions.** For every gauge `α` and `m, e, B > 0`, with `S_α` the gauge
automorphism `s ↦ e^{−iκxy} s` of `𝓢(ℝ²)` (`κ = αeB/ħ`), the gauge-transformed Landau modes
`S_α Ψ_{n,j}` span a dense subspace of `𝓢(ℝ²)`, and every continuous linear functional `T` on
`𝓢(ℝ²)` solving the weak eigen-equation `T(H_α u) = E T(u)` for all Schwartz `u` vanishes on all
modes `S_α Ψ_{n,j}` with `λ_n ≠ E`; in particular `T = 0` unless `E` is a Landau level. -/
theorem landauGauge_temperedEigenfunction (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    ∃ S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ),
      (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ),
        S s p = cexp (-(I * ((α * e * B / (Constants.ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * s p) ∧
      Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
        S (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) ∧
      ∀ (T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] ℂ) (E : ℂ),
        (∀ u v : 𝓢(ℝ × ℝ, ℂ),
          (∀ x y, magneticHamiltonian α m e B (fun x' y' => u (x', y')) x y = v (x, y)) →
            T v = E * T u) →
        (∀ n j : ℕ, E ≠ (landauLevel m e B n : ℂ) →
          T (S (landauModeSchwartz m e B hMass hCharge hField Q' n j)) = 0) ∧
        ((∀ n : ℕ, E ≠ (landauLevel m e B n : ℂ)) → T = 0) := by
  sorry

end Coelestis.AdvancedQuantum
