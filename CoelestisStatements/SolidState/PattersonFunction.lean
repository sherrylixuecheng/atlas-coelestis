import CoelestisStatements.SolidState.StructureFactor
import OMAIMDCorrelations

/-!
# Patterson function: autocorrelation of the scattering density and Friedel's law (SS-13 extension)

**Theory.** The Patterson function is the autocorrelation of the scattering density,
P(u) = Σ_j conj(ρ_j) ρ_{j+u}. Its Fourier transform is the measured intensity |F|², so it can be
computed from intensities alone, without phases, and its peaks sit at interatomic vectors.

**Setting and assumptions.**
* (a) One-dimensional periodic density sampled on the grid `ZMod n` (`n ≠ 0`), complex values
  allowed. Fourier convention is Mathlib's `ZMod.dft`: `𝓕 ρ k = Σ_j exp(−2πi jk/n) ρ_j`, with
  inverse `𝓕⁻ Ψ u = n⁻¹ Σ_k exp(2πi ku/n) Ψ_k`. Crystallography writes F with the opposite sign
  of the exponent; |F|² is the same under either sign for a real density, and the statements
  below hold as written for the Mathlib convention. No 1/V normalization of P is used.
* (b) Point scatterers at fractional positions `pos j ∈ ℝ × ℝ × ℝ` with real scattering factors
  `f j`, integer Miller indices (h, k, l), and SS-13's sign convention
  F(hkl) = Σ_j f_j exp(+2πi (h x_j + k y_j + l z_j)). The values `f j` are the atomic form
  factors at the scattering vector of the reflection; since they depend on |q| only, the same
  values serve for (hkl) and (h̄k̄l̄). Real `f` means no anomalous dispersion. With `f = 1` this is
  SS-13's `structureFactor`.

**Results.**
* `patterson_eq_invDFT`: P = 𝓕⁻ |𝓕 ρ|² (the Wiener–Khinchin form on `ZMod n`);
  `dft_patterson`: 𝓕 P = |𝓕 ρ|².
* `patterson_neg`: P(−u) = conj P(u); `patterson_neg_of_real`: P(−u) = P(u) for a real density
  (the Patterson function is centrosymmetric).
* `normSq_weightedStructureFactor`: |F(hkl)|² = Σ_{i,j} f_i f_j exp(2πi h·(r_i − r_j)), a sum over
  interatomic vectors weighted by f_i f_j; `normSq_structureFactor_eq_sum_diff` for unit f.
* `weightedStructureFactor_neg`: F(h̄k̄l̄) = conj F(hkl); `normSq_weightedStructureFactor_neg`:
  |F(h̄k̄l̄)|² = |F(hkl)|² (Friedel's law), and the same for SS-13's `structureFactor`.

**Proof sketch.** (a) is the vendored correlation theorem
`OMAI.PhyslibBridge.MDCorrelations.sum_conj_mul_shift_eq_invDFT` with x = y = ρ, plus
conj z · z = |z|²; the forward form applies 𝓕 ∘ 𝓕⁻ = id; symmetry is the substitution j ↦ j + u.
(b) expands F · conj F as a double sum and combines the two exponentials; conj of a phase
exp(2πiθ) with real θ is exp(−2πiθ).

**Not covered.** The three-dimensional grid DFT on (ZMod N)³ and continuum densities (Fourier
series or integrals over the unit cell), Patterson peak positions and heights for a sampled
point-atom density, the origin-peak bound |P(u)| ≤ P(0), Patterson maps with anomalous
scattering, and every phase-problem statement (homometric structures, direct methods,
uniqueness of a structure given its Patterson function).

Sources to be checked: Patterson's original papers on the |F|² Fourier series; standard
crystallography texts for Friedel's law.

Catalogue id: SS-43 (extension of SS-13). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open Complex Real ZMod

/-! ## (a) One-dimensional periodic density on `ZMod n` -/

/-- Patterson function of a density on the periodic grid `ZMod n`:
`P(u) = Σ_j conj(ρ_j) ρ_{j+u}`. -/
noncomputable def patterson {n : ℕ} [NeZero n] (ρ : ZMod n → ℂ) (u : ZMod n) : ℂ :=
  ∑ j, (starRingEnd ℂ) (ρ j) * ρ (j + u)

/-- The Patterson function is the inverse discrete Fourier transform of the intensities
`|𝓕 ρ k|²`. -/
theorem patterson_eq_invDFT {n : ℕ} [NeZero n] (ρ : ZMod n → ℂ) :
    patterson ρ = 𝓕⁻ (fun k => ((Complex.normSq (𝓕 ρ k) : ℝ) : ℂ)) := by
  sorry

/-- The discrete Fourier transform of the Patterson function is the intensity `|𝓕 ρ|²`. -/
theorem dft_patterson {n : ℕ} [NeZero n] (ρ : ZMod n → ℂ) :
    𝓕 (patterson ρ) = fun k => ((Complex.normSq (𝓕 ρ k) : ℝ) : ℂ) := by
  sorry

/-- Hermitian symmetry of the Patterson function: `P(−u) = conj P(u)`. -/
theorem patterson_neg {n : ℕ} [NeZero n] (ρ : ZMod n → ℂ) (u : ZMod n) :
    patterson ρ (-u) = (starRingEnd ℂ) (patterson ρ u) := by
  sorry

/-- For a real density the Patterson function is centrosymmetric: `P(−u) = P(u)`. -/
theorem patterson_neg_of_real {n : ℕ} [NeZero n] (r : ZMod n → ℝ) (u : ZMod n) :
    patterson (fun j => (r j : ℂ)) (-u) = patterson (fun j => (r j : ℂ)) u := by
  sorry

/-! ## (b) Point scatterers in three dimensions -/

/-- Structure factor of point scatterers with real scattering factors `f j` at fractional
positions `pos j`, in SS-13's sign convention:
`F(hkl) = Σ_j f_j exp(2πi (h x_j + k y_j + l z_j))`. -/
noncomputable def weightedStructureFactor {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) : ℂ :=
  ∑ j, (f j : ℂ) *
    Complex.exp (2 * π * I * ((h : ℂ) * (pos j).1 + (k : ℂ) * (pos j).2.1 + (l : ℂ) * (pos j).2.2))

/-- With unit scattering factors the weighted structure factor is SS-13's `structureFactor`. -/
theorem weightedStructureFactor_one {ι : Type*} [Fintype ι] (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) :
    weightedStructureFactor (fun _ => 1) pos h k l = structureFactor pos h k l := by
  sorry

/-- Patterson expansion of the intensity: `|F(hkl)|²` is a sum over interatomic vectors
`r_i − r_j` weighted by `f_i f_j`. -/
theorem normSq_weightedStructureFactor {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) :
    ((Complex.normSq (weightedStructureFactor f pos h k l) : ℝ) : ℂ) =
      ∑ i, ∑ j, ((f i * f j : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ((h : ℂ) * (((pos i).1 - (pos j).1 : ℝ) : ℂ)
          + (k : ℂ) * (((pos i).2.1 - (pos j).2.1 : ℝ) : ℂ)
          + (l : ℂ) * (((pos i).2.2 - (pos j).2.2 : ℝ) : ℂ))) := by
  sorry

/-- Friedel pair: for real scattering factors `F(h̄k̄l̄) = conj F(hkl)`. -/
theorem weightedStructureFactor_neg {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) :
    weightedStructureFactor f pos (-h) (-k) (-l) =
      (starRingEnd ℂ) (weightedStructureFactor f pos h k l) := by
  sorry

/-- Friedel's law: for real scattering factors `|F(h̄k̄l̄)|² = |F(hkl)|²`. -/
theorem normSq_weightedStructureFactor_neg {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) :
    Complex.normSq (weightedStructureFactor f pos (-h) (-k) (-l)) =
      Complex.normSq (weightedStructureFactor f pos h k l) := by
  sorry

/-- Patterson expansion for SS-13's identical unit scatterers:
`|F(hkl)|² = Σ_{i,j} exp(2πi h·(r_i − r_j))`. -/
theorem normSq_structureFactor_eq_sum_diff {ι : Type*} [Fintype ι] (pos : ι → ℝ × ℝ × ℝ)
    (h k l : ℤ) :
    ((Complex.normSq (structureFactor pos h k l) : ℝ) : ℂ) =
      ∑ i, ∑ j,
        Complex.exp (2 * π * I * ((h : ℂ) * (((pos i).1 - (pos j).1 : ℝ) : ℂ)
          + (k : ℂ) * (((pos i).2.1 - (pos j).2.1 : ℝ) : ℂ)
          + (l : ℂ) * (((pos i).2.2 - (pos j).2.2 : ℝ) : ℂ))) := by
  sorry

/-- Friedel pair for SS-13's structure factor: `F(h̄k̄l̄) = conj F(hkl)`. -/
theorem structureFactor_neg {ι : Type*} [Fintype ι] (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) :
    structureFactor pos (-h) (-k) (-l) = (starRingEnd ℂ) (structureFactor pos h k l) := by
  sorry

/-- Friedel's law for SS-13's structure factor: `|F(h̄k̄l̄)|² = |F(hkl)|²`. -/
theorem normSq_structureFactor_neg {ι : Type*} [Fintype ι] (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) :
    Complex.normSq (structureFactor pos (-h) (-k) (-l)) =
      Complex.normSq (structureFactor pos h k l) := by
  sorry

end Coelestis.SolidState

