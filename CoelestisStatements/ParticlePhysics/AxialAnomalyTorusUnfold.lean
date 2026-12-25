import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2
import CoelestisStatements.AdvancedQuantum.LandauTorusUnfoldedBasis

/-!
# Unfolding the magnetic torus onto `N` copies of the line (PP-10)

Theory: a function on the magnetic torus with `N` flux quanta is, after a Fourier transform in
the periodic direction `y`, the same thing as `N` square-integrable functions on the whole line.
Concretely, the `L²` norm over a fundamental cell equals `1/L_y` times the sum over the residues
`r = 0, …, N − 1` of the full-line `L²` norms of the Fourier coefficients `c_r(x)`. This is the
norm identity behind the identification `L²(T²) ≅ L²(ℝ)^N` used for the Landau-level basis on
the torus.

Setting and assumptions. Units `ħ = c = 1`, `K = eB`, Landau gauge. Torus periods `Lₓ, L_y > 0`,
flux quantization `K Lₓ L_y = 2πN` with `N > 0`. Wave functions lie in `torusSpace K Lₓ L_y`
(`C¹`, `ψ(x, y + L_y) = ψ(x, y)`, `ψ(x + Lₓ, y) = e^{iKLₓy} ψ(x, y)`). The Fourier coefficients
are the unnormalized `c_n(x) = ∫₀^{L_y} e^{−ik_n t} ψ(x, t) dt` with `k_n = 2πn/L_y`
(`modeCoeff`). The cell is `[0, Lₓ] × [0, L_y]` (`torusCell`).

Results.
* `continuous_modeCoeff`: `c_n` is continuous for jointly continuous `ψ`.
* `periodic_parseval`: Parseval in `y`, `Σₙ |c_n|² = L_y ∫₀^{L_y} |g|²`, in `ℝ≥0∞`
  (periodicity of `g` is not needed for this: it is Parseval on the interval).
* `cell_lintegral_unfold`: `∫_{cell} |ψ|² = L_y⁻¹ Σ_{r < N} ∫_ℝ |c_r|²`.
* `memLp_modeCoeff`: every `c_r` is in `L²(ℝ)`.
* `cell_integral_norm_sq_unfold`: the same identity for Bochner integrals.

Proof sketch: Tonelli on the cell and Parseval in `y` give
`∫_{cell} |ψ|² = L_y⁻¹ Σ_{n∈ℤ} ∫₀^{Lₓ} |c_n|²`. Write `n = r − mN` with `0 ≤ r < N`; the
magnetic boundary condition `c_n(x + Lₓ) = c_{n−N}(x)` makes the pieces
`∫₀^{Lₓ} |c_{r−mN}|²`, `m ∈ ℤ`, tile `∫_ℝ |c_r|²` (`landau_torus_matched_residue_norm`).

Not covered: the unitary map `L²(T²) → L²(ℝ)^N` itself (surjectivity needs density of the
`C¹` quasi-periodic functions); only the norm identity on `torusSpace` is proved.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open MeasureTheory Set Complex
open scoped ENNReal

noncomputable section

variable {K Lx Ly : ℝ}

/-- Fourier coefficients of a jointly continuous function are continuous in `x`. -/
theorem continuous_modeCoeff {Ly : ℝ} {ψ : ℝ → ℝ → ℂ}
    (hψ : Continuous (Function.uncurry ψ)) (n : ℤ) : Continuous (modeCoeff Ly ψ n) := by
  sorry

/-- Parseval in `y`: for a continuous `Ly`-periodic `g`,
`∑ₙ |∫₀^{Ly} e^{−ik_n t} g(t) dt|² = Ly ∫₀^{Ly} |g|²` (as `ℝ≥0∞`). -/
theorem periodic_parseval {Ly : ℝ} (hLy : 0 < Ly) {g : ℝ → ℂ} (hg : Continuous g)
    (hper : ∀ t, g (t + Ly) = g t) :
    ∑' n : ℤ, ‖∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t‖ₑ ^ 2 =
      ENNReal.ofReal Ly * ∫⁻ t in Ioc (0 : ℝ) Ly, ‖g t‖ₑ ^ 2 := by
  sorry

/-- **Unfolding.** The cell `L²` norm of a magnetic-torus function equals `1/Ly` times the sum,
over the `N` residues, of the full-line `L²` norms of its Fourier coefficients. -/
theorem cell_lintegral_unfold (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) :
    ∫⁻ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ₑ ^ 2 =
      ENNReal.ofReal Ly⁻¹ * ∑ r : Fin N, ∫⁻ x, ‖modeCoeff Ly ψ (r : ℤ) x‖ₑ ^ 2 := by
  sorry

/-- The residue coefficients are square integrable on the line. -/
theorem memLp_modeCoeff (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly)
    (r : ℤ) : MemLp (modeCoeff Ly ψ r) 2 volume := by
  sorry

/-- Bochner form of the unfolding identity. -/
theorem cell_integral_norm_sq_unfold (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ ^ 2 =
      Ly⁻¹ * ∑ r : Fin N, ∫ x, ‖modeCoeff Ly ψ (r : ℤ) x‖ ^ 2 := by
  sorry

end

end Coelestis.ParticlePhysics
