import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusLLL
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth

/-!
# Planar Dirac operator on the magnetic torus: ladder form, zero modes and index (PP-10)

Theory: the two-dimensional Dirac operator in a constant magnetic field on a torus with `N`
flux quanta. Its square is the Landau ladder Hamiltonian, its zero modes are the lowest Landau
level with chirality `+`, and its index is `N = (e/2π)∫F`. This replaces the "ladder form"
input of `AxialAnomalyAssembly` by a computation with the differential operators of
`AxialAnomalyTorusLLL`.

Setting. `K = eB > 0`, Landau gauge `A_y = Bx`, torus periods `Lₓ`, `L_y > 0`, flux
`KLₓL_y = 2πN`, `N > 0`. `a = ∂ₓ + i∂_y + Kx` (`landauLower`) and `a† = −∂ₓ + i∂_y + Kx`
(`landauRaise`, its formal adjoint). `D̸ = σ₁πₓ + σ₂π_y` with `πₓ = −i∂ₓ`, `π_y = −i∂_y − Kx`
acting on two-component functions; component `0` has chirality `+` (`γ⁵ = σ₃`).

Results.
* `D̸ = [[0, i a†], [−i a, 0]]` and `D̸² = diag(a†a, aa†)` as identities of differential
  operators; `[a, a†] = 2K` on `C²` functions (symmetry of mixed partials). Hence
  `D̸² = 2K diag(b†b, bb†)` with `b = a/√(2K)`, `[b, b†] = 1`: the ladder form, `λ = 2eB`.
* `ker a† = 0` on `C¹` wave functions with the magnetic boundary conditions: each Fourier mode
  of a solution grows like `e^{Kx²/2}`, which the boundary condition (`c_n(x + Lₓ) = c_{n−N}(x)`)
  and the bound `|c_n| ≤ ∫|ψ|` exclude.
* Zero modes: `D̸ψ = 0` iff `ψ₊ ∈ ker a` and `ψ₋ = 0`; `dim ker D̸₊ = N`, `dim ker D̸₋ = 0`, and
  `ind D̸₊ = N = eBLₓL_y/2π`.
* `a`, `a†` preserve smooth wave functions with the magnetic boundary conditions (gauge
  covariance of `∂ₓ`, `∂_y` under magnetic translations), so `D̸` and `γ⁵` are endomorphisms of
  smooth two-component spinors (`smoothDirac`, `smoothChirality`), with `γ⁵² = 1`,
  `γ⁵D̸ = −D̸γ⁵`; the smooth zero modes form an `N`-dimensional space of chirality `+`.

Not covered: the `L²` closure (here the spaces are `C¹` and `C^∞` quasi-periodic functions, and
the operators are not shown to be essentially self-adjoint); the abstract inner-product ladder
of `AxialAnomalyIndex` is not identified with these operators, so its heat-sum theorem is linked
only through `torus_index_eq_flux_concrete`.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `landauRaise`,
`contDiff_partialX`, `contDiff_partialY`, `contDiff_landauLower`, `contDiff_landauRaise`,
`torusSmooth`, `torusSmooth_le`, `partial_shift`, `landauLower_mem_smooth`,
`landauRaise_mem_smooth`, `smoothLower`, `smoothKerToLLL`, `smoothKerToLLL_injective`,
`lllSmoothVec`, `smoothLower_ker_finrank`, `TorusSpinor`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory intervalIntegral

noncomputable section

/-- `a†` as a linear map on the torus space. -/
def torusRaise (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) where
  toFun ψ := landauRaise K ψ.1
  map_add' ψ φ := by
    have hψ := ψ.2.1.differentiable one_ne_zero
    have hφ := φ.2.1.differentiable one_ne_zero
    have hu : Function.uncurry (ψ.1 + φ.1) = Function.uncurry ψ.1 + Function.uncurry φ.1 := rfl
    funext x y
    show landauRaise K (ψ.1 + φ.1) x y = landauRaise K ψ.1 x y + landauRaise K φ.1 x y
    simp only [landauRaise, partialX, partialY, hu, fderiv_add (hψ (x, y)) (hφ (x, y)),
      FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    have hψ := ψ.2.1.differentiable one_ne_zero
    have hu : Function.uncurry (c • ψ.1) = c • Function.uncurry ψ.1 := rfl
    funext x y
    show landauRaise K (c • ψ.1) x y = c * landauRaise K ψ.1 x y
    simp only [landauRaise, partialX, partialY, hu, fderiv_const_smul (hψ (x, y)) c,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

section RaiseKernel

variable {K Lx Ly : ℝ}

/-- Leibniz rule for a Fourier coefficient: `c_n'(x) = ∫₀^{L_y} e^{−ik_n t} ∂ₓψ(x, t) dt`. -/
theorem modeCoeff_hasDerivAt_partialX (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 1 (Function.uncurry ψ)) (n : ℤ) (x : ℝ) :
    HasDerivAt (modeCoeff Ly ψ n)
      (∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * partialX ψ x t) x := by
  sorry

/-- Mode equation for `a†ψ = 0`: `c_n'(x) = (Kx − k_n) c_n(x)`. -/
theorem modeCoeff_raise_hasDerivAt (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ torusSpace K Lx Ly) (hker : ∀ x y, landauRaise K ψ x y = 0) (n : ℤ) (x : ℝ) :
    HasDerivAt (modeCoeff Ly ψ n) ((↑(K * x) - ↑(kMode Ly n)) * modeCoeff Ly ψ n x) x := by
  sorry

/-- For `a†ψ = 0` each mode is an inverted Gaussian: `c_n(x) e^{k_n x − Kx²/2} = c_n(0)`. -/
theorem modeCoeff_raise_mul_gauss (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ torusSpace K Lx Ly) (hker : ∀ x y, landauRaise K ψ x y = 0) (n : ℤ) (x : ℝ) :
    modeCoeff Ly ψ n x * cexp (gaussExponent (kMode Ly n) K x : ℂ) = modeCoeff Ly ψ n 0 := by
  sorry

/-- Every Fourier coefficient is bounded by the `L¹` norm of the slice. -/
theorem norm_modeCoeff_le (hLy : 0 < Ly) (ψ : ℝ → ℝ → ℂ) (n : ℤ) (x : ℝ) :
    ‖modeCoeff Ly ψ n x‖ ≤ ∫ t in (0 : ℝ)..Ly, ‖ψ x t‖ := by
  sorry

/-- The raising operator has no kernel on the torus: `a†ψ = 0` forces every Fourier mode to
grow like `e^{Kx²/2}`, which the magnetic boundary condition and boundedness of the
coefficients exclude. -/
theorem torusRaise_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (torusRaise K Lx Ly) = ⊥ := by
  sorry

end RaiseKernel

/-! ## Second-order identities: the commutator and the square of the Dirac operator -/

section Ladder

variable {K : ℝ}

/-- Symmetry of mixed partial derivatives for `C²` functions. -/
theorem partialX_partialY {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    partialX (partialY f) x y = partialY (partialX f) x y := by
  sorry

/-- The canonical commutator `[a, a†] = 2K` (with `K = eB`) on `C²` functions. -/
theorem landau_commutator {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (x y : ℝ) :
    landauLower K (landauRaise K f) x y - landauRaise K (landauLower K f) x y =
      2 * K * f x y := by
  sorry

/-- Pauli matrix `σ₁`. -/
def pauliOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ₂`. -/
def pauliTwo : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Kinetic momentum `πₓ = −i∂ₓ`. -/
def momentumX (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -I * partialX ψ x y

/-- Kinetic momentum `π_y = −i∂_y − Kx` (charge absorbed in `K = eB`, `A_y = Bx`). -/
def momentumY (K : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -I * partialY ψ x y - ↑(K * x) * ψ x y

/-- The planar Dirac operator `D̸ = σ₁πₓ + σ₂π_y` on two-component functions; component `0` is
chirality `+` (`γ⁵ = σ₃`). -/
def torusDirac (K : ℝ) (ψ : Fin 2 → ℝ → ℝ → ℂ) : Fin 2 → ℝ → ℝ → ℂ :=
  fun α x y => ∑ β, (pauliOne α β * momentumX (ψ β) x y + pauliTwo α β * momentumY K (ψ β) x y)

/-- Upper component: `(D̸ψ)₊ = i a† ψ₋`. -/
theorem torusDirac_zero (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K ψ 0 = fun x y => I * landauRaise K (ψ 1) x y := by
  sorry

/-- Lower component: `(D̸ψ)₋ = −i a ψ₊`. -/
theorem torusDirac_one (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K ψ 1 = fun x y => -I * landauLower K (ψ 0) x y := by
  sorry

/-- Ladder form of the squared Dirac operator: `D̸² = diag(a†a, aa†)` as differential
operators (for any two-component function; no smoothness needed for this identity). With
`[a, a†] = 2K` this is `D̸² = 2K diag(b†b, bb†)` for `b = a/√(2K)`. -/
theorem torusDirac_sq (ψ : Fin 2 → ℝ → ℝ → ℂ) :
    torusDirac K (torusDirac K ψ) 0 = landauRaise K (landauLower K (ψ 0)) ∧
      torusDirac K (torusDirac K ψ) 1 = landauLower K (landauRaise K (ψ 1)) := by
  sorry

end Ladder

/-! ## Chirality blocks and the index on the torus -/

section Index

variable {K Lx Ly : ℝ}

/-- `D̸₊ = −i a`, the chirality-`+` block of `D̸`. -/
def torusDiracPlus (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) :=
  (-I) • torusLower K Lx Ly

/-- `D̸₋ = i a†`, the chirality-`−` block of `D̸`. -/
def torusDiracMinus (K Lx Ly : ℝ) : torusSpace K Lx Ly →ₗ[ℂ] (ℝ → ℝ → ℂ) :=
  I • torusRaise K Lx Ly

/-- `D̸` in chiral blocks: `(D̸ψ)₊ = D̸₋ψ₋` and `(D̸ψ)₋ = D̸₊ψ₊`. -/
theorem torusDirac_blocks (ψ₀ ψ₁ : torusSpace K Lx Ly) :
    torusDirac K ![ψ₀.1, ψ₁.1] 0 = torusDiracMinus K Lx Ly ψ₁ ∧
      torusDirac K ![ψ₀.1, ψ₁.1] 1 = torusDiracPlus K Lx Ly ψ₀ := by
  sorry

/-- `ker D̸₊` is the lowest Landau level. -/
theorem torusDiracPlus_ker : LinearMap.ker (torusDiracPlus K Lx Ly) = torusLLL K Lx Ly := by
  sorry

/-- `ker D̸₋ = 0` on the torus. -/
theorem torusDiracMinus_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (torusDiracMinus K Lx Ly) = ⊥ := by
  sorry

/-- Zero modes of the torus Dirac operator: `D̸ψ = 0` iff `ψ₊` is in the lowest Landau level and
`ψ₋ = 0`. -/
theorem torusDirac_eq_zero_iff (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (ψ₀ ψ₁ : torusSpace K Lx Ly) :
    torusDirac K ![ψ₀.1, ψ₁.1] = 0 ↔ ψ₀ ∈ torusLLL K Lx Ly ∧ ψ₁ = 0 := by
  sorry

/-- Two-dimensional index theorem on the torus, derived for the differential operator:
`dim ker D̸₊ = N`, `dim ker D̸₋ = 0`, so `ind D̸₊ = N = eBLₓL_y/2π`. -/
theorem torus_dirac_index (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) = N ∧
      Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly)) = 0 ∧
      ((Module.finrank ℂ (LinearMap.ker (torusDiracPlus K Lx Ly)) : ℝ) -
        Module.finrank ℂ (LinearMap.ker (torusDiracMinus K Lx Ly))) = K * Lx * Ly / (2 * Real.pi) := by
  sorry

end Index

/-! ## Smooth spinors: `D̸` as an endomorphism -/

section Smooth

variable {K Lx Ly : ℝ}

end Smooth

/-! ## `a`, `a†` and `D̸` as endomorphisms of smooth torus wave functions -/

section SmoothOps

variable {K Lx Ly : ℝ}

/-- `a†` as an endomorphism of smooth torus wave functions. -/
def smoothRaise (K Lx Ly : ℝ) : Module.End ℂ (torusSmooth K Lx Ly) :=
  LinearMap.codRestrict (torusSmooth K Lx Ly)
    ((torusRaise K Lx Ly).comp (Submodule.inclusion torusSmooth_le))
    fun ψ => landauRaise_mem_smooth ψ.2

/-- `a†` has no smooth kernel. -/
theorem smoothRaise_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : LinearMap.ker (smoothRaise K Lx Ly) = ⊥ := by
  sorry

/-- `D̸ = [[0, i a†], [−i a, 0]]` on smooth spinors. -/
def smoothDirac (K Lx Ly : ℝ) : Module.End ℂ (TorusSpinor K Lx Ly) :=
  LinearMap.prod (I • (smoothRaise K Lx Ly).comp (LinearMap.snd ℂ _ _))
    ((-I) • (smoothLower K Lx Ly).comp (LinearMap.fst ℂ _ _))

/-- The chirality `γ⁵ = σ₃ = diag(1, −1)`. -/
def smoothChirality (K Lx Ly : ℝ) : Module.End ℂ (TorusSpinor K Lx Ly) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- `smoothDirac` is the differential operator `σ₁πₓ + σ₂π_y`. -/
theorem smoothDirac_eq_torusDirac (ψ : TorusSpinor K Lx Ly) :
    ![(smoothDirac K Lx Ly ψ).1.1, (smoothDirac K Lx Ly ψ).2.1] =
      torusDirac K ![ψ.1.1, ψ.2.1] := by
  sorry

theorem smoothChirality_sq : smoothChirality K Lx Ly * smoothChirality K Lx Ly = 1 := by
  sorry

theorem smoothChirality_anticomm :
    smoothChirality K Lx Ly * smoothDirac K Lx Ly =
      -(smoothDirac K Lx Ly * smoothChirality K Lx Ly) := by
  sorry

/-- Smooth zero modes of `D̸`: `ψ₊ ∈ ker a`, `ψ₋ = 0`. -/
theorem smoothDirac_mem_ker (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (ψ : TorusSpinor K Lx Ly) :
    ψ ∈ LinearMap.ker (smoothDirac K Lx Ly) ↔
      ψ.1 ∈ LinearMap.ker (smoothLower K Lx Ly) ∧ ψ.2 = 0 := by
  sorry

/-- Smooth index on the torus: the zero modes of `D̸` form an `N`-dimensional space, all of
chirality `+`. -/
theorem smoothDirac_ker_finrank (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (LinearMap.ker (smoothDirac K Lx Ly)) ∧
      Module.finrank ℂ (LinearMap.ker (smoothDirac K Lx Ly)) = N ∧
      ∀ ψ ∈ LinearMap.ker (smoothDirac K Lx Ly), smoothChirality K Lx Ly ψ = ψ := by
  sorry

end SmoothOps

end

end Coelestis.ParticlePhysics
