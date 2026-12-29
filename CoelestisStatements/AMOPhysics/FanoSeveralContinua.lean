import CoelestisStatements.AMOPhysics.FanoBandBoundary

/-!
# AM-28 · Fano line shape with several continua

Theory: Fano (1961), discrete state interacting with several continua. One discrete state of
energy `E` is coupled to `n` continuum channels `j` on the finite band `[a, b]` by continuous
real couplings `c j`. An optical drive reaches the discrete state with amplitude `d` and the
state of energy `u` in channel `j` with amplitude `τ j u`. The absorption at energy `x` is

  `σ_a (q + ε)² / (1 + ε²) + σ_b`,

with total width `Γ = π Σ_j c_j(x)²`, the principal-value shift `Δ` of `Σ_j c_j²`, reduced
energy `ε = (x − E − Δ)/Γ`, asymmetry parameter `q = (d + Δ_{cτ}) / (π K)` with
`K = Σ_j c_j(x) τ_j(x)` and `Δ_{cτ}` the principal-value shift of `Σ_j c_j τ_j`, modulated part
`σ_a = π K² / Σ_j c_j(x)²` and non-interfering background `σ_b = π (Σ_j τ_j(x)² − K²/Σ_j c_j(x)²)`.
Only the projection of the drive vector `τ(x)` on the coupling vector `c(x)` interferes with
the discrete state; `σ_b ≥ 0` by Cauchy–Schwarz (`fano_several_continua_background_nonneg`),
so `ρ² = σ_a/(σ_a + σ_b) ≤ 1`. One channel (`n = 1`) gives `σ_b = 0` and AM-28's general-drive
profile (FanoGeneralDrive).

Setting: for a regulator `r > 0` at `z = x + i r`, amplitudes `A` (discrete) and `ψ j`
(continuum channel `j`) solve the driven equations
`(z − E) A − Σ_j ∫ c_j ψ_j = d` and `(z − u) ψ_j(u) = c_j(u) A + τ_j(u)`; the absorption is
`−Im (d A + Σ_j ∫ τ_j ψ_j)`, and the line shape is its limit as `r → 0⁺`.

Assumptions (explicit hypotheses): every `c j`, `τ j` continuous; `a < x < b`;
`K = Σ_j c_j(x) τ_j(x) ≠ 0` (it implies `Γ > 0`); bounded secant slopes at `x` of the three
summed spectral functions `Σ c_j²`, `Σ c_j τ_j`, `Σ τ_j²`, which give their boundary values
(`fano_band_boundary`, AM-52).

Proof sketch: `ψ_j = (c_j A + τ_j)/(z − u)`, so the channel sums collapse to Cauchy integrals of
the summed spectral functions, and `d A + Σ ∫ τ ψ = (d + G_cτ)²/(z − E − G_cc) + G_ττ`. Pass to
the boundary values and take the imaginary part; the identity
`(κ X + Γ P)²/(Γ (X² + Γ²)) = (κ²/Γ)(q + ε)²/(1 + ε²)` splits off `σ_a`.

Not covered: complex couplings, several discrete states, spectral functions without a bounded
secant slope, the case `K = 0` (a pure Lorentzian on top of the background).

Catalogue: AM-28 (proposed AM-28.4–AM-28.7). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

/-- **Non-interfering background is nonnegative.** By Cauchy–Schwarz,
`σ_b = π (Σ τ_j² − (Σ c_j τ_j)² / Σ c_j²) ≥ 0` for any coupling and drive vectors. -/
theorem fano_several_continua_background_nonneg {n : ℕ} (cx τx : Fin n → ℝ) :
    0 ≤ Real.pi * (∑ j, τx j ^ 2 - (∑ j, cx j * τx j) ^ 2 / ∑ j, cx j ^ 2) := by
  sorry

/-- Existence of the driven discrete–continuum amplitudes with several continuum channels. -/
theorem fano_several_continua_exists {n : ℕ} (a b E d : ℝ) (c τ : Fin n → ℝ → ℝ)
    (hab : a ≤ b) (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (z : ℂ) (hz : 0 < z.im) :
    ∃ (A : ℂ) (ψ : Fin n → ℝ → ℂ), (∀ j, Continuous (ψ j)) ∧
      (z - E) * A - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ j u) = d ∧
      ∀ j (u : ℝ), (z - (u : ℂ)) * ψ j u = (c j u : ℂ) * A + τ j u := by
  sorry

/-- **Fano profile with several continua.** For any solutions of the driven equations at
`x + i r`, the absorption tends as `r → 0⁺` to `σ_a (q + ε)² / (1 + ε²) + σ_b`. -/
theorem fano_several_continua_profile {n : ℕ} (a b E d x L : ℝ) (c τ : Fin n → ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u|)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ j (u : ℝ),
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
      (𝓝[>] 0) (𝓝 (σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb)) := by
  sorry

/-- Existence of the driven solutions together with their several-continua Fano limit. -/
theorem fano_several_continua_band_profile {n : ℕ} (a b E d x L : ℝ) (c τ : Fin n → ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u|) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb)) := by
  sorry

end Coelestis.AMOPhysics
