import CoelestisStatements.ParticlePhysics.AxialAnomalyFourDimKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Algebra.Order.ToIntervalMod
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space

/-!
# The `L²` inner product on magnetic-torus spinors and all four-dimensional zero modes (PP-10)

Theory: on the magnetic torus, the planar Dirac operator `D̸ = [[0, i a†], [−i a, 0]]` is
symmetric for the `L²` inner product over a fundamental cell. As a consequence:
* every zero mode of the four-dimensional operator `D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` on
  `T² × T²` is a sum of products of planar zero modes;
* `ker D̸₄` has dimension `N₁N₂`, and all its elements have chirality `+`.

Setting (units `ħ = c = 1`, charge absorbed in `K = eB > 0`).
* Spinors: pairs of smooth functions `ψ : ℝ² → ℂ` with `ψ(x, y + L_y) = ψ(x, y)` and
  `ψ(x + Lₓ, y) = e^{iKLₓy}ψ(x, y)` (`TorusSpinor`, from `AxialAnomalyTorusDirac`).
* Inner product: `⟪ψ, φ⟫ = ∫_{[0,Lₓ]×[0,L_y]} (ψ̄₊φ₊ + ψ̄₋φ₋)`. Under the magnetic boundary
  conditions the integrand `ψ̄φ` is doubly periodic, so the cell integral is the integral over
  the torus.
* `TorusL2` is the space of smooth spinors with this inner product: an inner-product space,
  not complete.
Assumptions: `Lₓ, L_y > 0`, entered as `Fact` instances, because the inner product is definite
only then.

Results.
* `spinorInner` is an inner product. Positivity is by continuity: a continuous nonnegative
  integrand with zero integral vanishes on the open cell, hence on its closure. The vanishing
  spreads to the plane through the boundary conditions.
* `cell_lower_adjoint`: `∫ \overline{a u}·v = ∫ ū·a†v`, so `a†` is the `L²` adjoint of `a` on the
  torus. This is integration by parts in `x` and in `y`; the boundary terms cancel because the
  twist phase has modulus one.
* `l2Dirac_isSymmetric`: `D̸` is symmetric. `l2Chirality_isSymmetric`: `γ⁵ = σ₃` is symmetric.
* `l2Dirac_ker_sq`: `ker D̸² = ker D̸`; and `l2Dirac_sq_nonneg`: `⟪ψ, D̸²ψ⟫ ≥ 0`.
* `torus_four_dim_all_zero_modes`: on the algebraic tensor product
  `TorusL2 K₁ L₀ L₁ ⊗ TorusL2 K₂ L₂ L₃`, `ker D̸₄` is exactly the image of
  `ker D̸₁ ⊗ ker D̸₂`, has dimension `N₁N₂`, and has chirality `+`.

Not covered.
* The Hilbert-space completion `L²(T²)` and essential self-adjointness of `D̸`, so that the
  zero modes of the closure are identified with the smooth ones. This needs completeness of the
  Landau-level basis or elliptic regularity.
* The realization of the algebraic tensor product as functions on `T⁴`: a smooth function on
  `T⁴` is in general an infinite sum of products, not a finite one.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `torusCell`,
`isCompact_torusCell`, `integrableOn_cell`, `cell_eq_zero_of_integral`, `norm_shift`,
`eq_zero_of_cell`, `continuous_torusSmooth`, `spinorDensity`, `continuous_spinorDensity`,
`spinorInner`, `spinorInner_self`, `spinorInner_re_nonneg`, `spinorInner_conj`,
`spinorInner_add_left`, `spinorInner_smul_left`, `spinorInner_definite`, `TorusL2`, `torusL2Core`,
`torusL2_inner_def`, the four `TorusL2` instances.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate

noncomputable section

/-! ## Integrals over the fundamental cell -/

section Cell

variable {Lx Ly : ℝ}

/-- Fubini on the cell, `x` outside. -/
theorem cell_integral_eq_xy (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∫ p in torusCell Lx Ly, F p = ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, F (x, y) := by
  sorry

/-- Fubini on the cell, `y` outside. -/
theorem cell_integral_eq_yx (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∫ p in torusCell Lx Ly, F p = ∫ y in (0 : ℝ)..Ly, ∫ x in (0 : ℝ)..Lx, F (x, y) := by
  sorry

end Cell

/-! ## Reduction to the cell by the magnetic boundary conditions -/

section Reduce

variable {K Lx Ly : ℝ}

end Reduce

/-! ## The inner product on smooth spinors -/

section Inner

variable {K Lx Ly : ℝ}

end Inner

/-! ## Integration by parts on the cell: `a†` is the adjoint of `a` -/

section Adjoint

variable {K Lx Ly : ℝ}

/-- Integration by parts in `x` over the cell; the boundary terms at `x = 0, Lₓ` cancel because
the twist phase has modulus one. -/
theorem cell_ibp_x (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (partialX u p.1 p.2) * v p.1 p.2 =
      -∫ p in torusCell Lx Ly, conj (u p.1 p.2) * partialX v p.1 p.2 := by
  sorry

/-- Integration by parts in `y` over the cell; the boundary terms cancel by periodicity. -/
theorem cell_ibp_y (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (partialY u p.1 p.2) * v p.1 p.2 =
      -∫ p in torusCell Lx Ly, conj (u p.1 p.2) * partialY v p.1 p.2 := by
  sorry

/-- Linearity of the cell integral for continuous integrands. -/
theorem cell_integral_lin (c₁ c₂ : ℂ) {F G : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hG : Continuous G) :
    ∫ p in torusCell Lx Ly, (c₁ * F p + c₂ * G p) =
      c₁ * (∫ p in torusCell Lx Ly, F p) + c₂ * ∫ p in torusCell Lx Ly, G p := by
  sorry

/-- **`a†` is the `L²` adjoint of `a` on the magnetic torus:**
`∫_{cell} \overline{a u}·v = ∫_{cell} ū·a†v` for `C¹` magnetic-torus functions. -/
theorem cell_lower_adjoint (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (landauLower K u p.1 p.2) * v p.1 p.2 =
      ∫ p in torusCell Lx Ly, conj (u p.1 p.2) * landauRaise K v p.1 p.2 := by
  sorry

/-- `a` is the `L²` adjoint of `a†`: `∫ \overline{a† u}·v = ∫ ū·a v`. -/
theorem cell_raise_adjoint (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {u v : ℝ → ℝ → ℂ}
    (hu : u ∈ torusSpace K Lx Ly) (hv : v ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, conj (landauRaise K u p.1 p.2) * v p.1 p.2 =
      ∫ p in torusCell Lx Ly, conj (u p.1 p.2) * landauLower K v p.1 p.2 := by
  sorry

end Adjoint

/-! ## The pre-Hilbert space of smooth torus spinors -/

/-! ## `D̸` and `γ⁵` are symmetric -/

section Operators

variable {K Lx Ly : ℝ}

theorem continuous_landauLower_smooth (ψ : torusSmooth K Lx Ly) :
    Continuous fun p : ℝ × ℝ => landauLower K (ψ : ℝ → ℝ → ℂ) p.1 p.2 := by
  sorry

theorem continuous_landauRaise_smooth (ψ : torusSmooth K Lx Ly) :
    Continuous fun p : ℝ × ℝ => landauRaise K (ψ : ℝ → ℝ → ℂ) p.1 p.2 := by
  sorry

/-- `⟪D̸ψ, φ⟫ = ⟪ψ, D̸φ⟫` for smooth magnetic-torus spinors. -/
theorem spinorInner_dirac (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (ψ φ : TorusSpinor K Lx Ly) :
    spinorInner (smoothDirac K Lx Ly ψ) φ = spinorInner ψ (smoothDirac K Lx Ly φ) := by
  sorry

/-- `⟪γ⁵ψ, φ⟫ = ⟪ψ, γ⁵φ⟫`. -/
theorem spinorInner_chirality (ψ φ : TorusSpinor K Lx Ly) :
    spinorInner (smoothChirality K Lx Ly ψ) φ = spinorInner ψ (smoothChirality K Lx Ly φ) := by
  sorry

/-- `D̸` on `TorusL2`. -/
def l2Dirac (K Lx Ly : ℝ) : Module.End ℂ (TorusL2 K Lx Ly) := smoothDirac K Lx Ly

/-- `γ⁵ = σ₃` on `TorusL2`. -/
def l2Chirality (K Lx Ly : ℝ) : Module.End ℂ (TorusL2 K Lx Ly) := smoothChirality K Lx Ly

/-- **`D̸` is symmetric** for the `L²` inner product on the magnetic torus. -/
theorem l2Dirac_isSymmetric [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (l2Dirac K Lx Ly).IsSymmetric := by
  sorry

/-- `γ⁵` is symmetric. -/
theorem l2Chirality_isSymmetric [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (l2Chirality K Lx Ly).IsSymmetric := by
  sorry

/-- `D̸²` is nonnegative: `re ⟪ψ, D̸²ψ⟫ = ‖D̸ψ‖² ≥ 0`. -/
theorem l2Dirac_sq_nonneg [Fact (0 < Lx)] [Fact (0 < Ly)] (ψ : TorusL2 K Lx Ly) :
    RCLike.re (inner ℂ ψ ((l2Dirac K Lx Ly * l2Dirac K Lx Ly) ψ)) =
      ‖l2Dirac K Lx Ly ψ‖ ^ 2 := by
  sorry

/-- `ker D̸² = ker D̸` on smooth magnetic-torus spinors. -/
theorem l2Dirac_ker_sq [Fact (0 < Lx)] [Fact (0 < Ly)] :
    LinearMap.ker (l2Dirac K Lx Ly * l2Dirac K Lx Ly) = LinearMap.ker (l2Dirac K Lx Ly) := by
  sorry

end Operators

/-! ## All zero modes on `T² × T²` -/

section FourDim

set_option synthInstance.maxHeartbeats 400000

/-- **All four-dimensional zero modes on `T² × T²`.** Fields `F₀₁ = b`, `F₂₃ = c`
(`K₁ = eb`, `K₂ = ec`) with flux quanta `N₁`, `N₂`. On the algebraic tensor product of the two
pre-Hilbert spaces of smooth magnetic-torus spinors, the kernel of
`D̸₄ = D̸₁ ⊗ 1 + γ⁵₁ ⊗ D̸₂` is exactly the span of products of planar zero modes; it has
dimension `N₁N₂`; every zero mode has chirality `γ⁵₁ ⊗ γ⁵₂ = +1`; and
`N₁N₂ = (1/32π²)(8K₁K₂)L₀L₁L₂L₃`, the integral of `(e²/32π²)ε^{μνρσ}F_{μν}F_{ρσ}`. -/
theorem torus_four_dim_all_zero_modes {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)]
    [Fact (0 < L₂)] [Fact (0 < L₃)] (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    LinearMap.ker (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)) =
        productZeroModes (l2Dirac K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) ∧
      Module.finrank ℂ (LinearMap.ker
        (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))) = N₁ * N₂ ∧
      (∀ w ∈ LinearMap.ker
          (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)),
        chirality4 (l2Chirality K₁ L₀ L₁) (l2Chirality K₂ L₂ L₃) w = w) ∧
      ((N₁ * N₂ : ℕ) : ℝ) =
        1 / (32 * Real.pi ^ 2) * (8 * K₁ * K₂) * (L₀ * L₁ * L₂ * L₃) := by
  sorry

end FourDim

end

end Coelestis.ParticlePhysics
