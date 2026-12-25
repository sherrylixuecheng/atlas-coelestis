import Coelestis.ParticlePhysics.AxialAnomalyIndex
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth

/-!
# Lowest Landau level on the torus: dimension equals the flux (PP-10)

Theory: the lowest Landau level of a charged particle on a torus pierced by `N` flux quanta has
exactly `N` states. This is the input `dim ker a = N` of the two-dimensional index form of the
Adler–Bell–Jackiw anomaly (`AxialAnomalyAssembly.torus_index_eq_flux`), here derived for a
concrete differential operator rather than assumed. A second section shows that the
mode-truncated regularized Jacobian is independent of the truncation, so its limit exists.

Setting and assumptions. `K = eB > 0`, Landau gauge `A = (0, Bx)`, torus periods `Lₓ`,
`L_y > 0`, flux quantization `K Lₓ L_y = 2πN` with `N > 0`. The space `torusSpace K Lₓ L_y` is
the complex vector space of `C¹` functions `ψ : ℝ² → ℂ` with the magnetic boundary conditions
`ψ(x, y + L_y) = ψ(x, y)` and `ψ(x + Lₓ, y) = e^{iKLₓy} ψ(x, y)`. The lowering operator is the
first-order differential operator `a ψ = ∂ₓψ + i∂_yψ + Kxψ` (partial derivatives through the
Fréchet derivative), and `torusLLL = ker a` on that space.

Results.
* Fourier reduction: the coefficients `c_n(x) = ∫₀^{L_y} e^{−ik_n t} ψ(x, t) dt`, `k_n = 2πn/L_y`,
  of `ψ ∈ ker a` satisfy `c_n' = (k_n − Kx)c_n`, hence `c_n(x) = c_n(0) e^{k_n x − Kx²/2}`, and
  the magnetic boundary condition gives `c_n(x + Lₓ) = c_{n−N}(x)`.
* Upper bound: `ψ ↦ (c_0(0), …, c_{N−1}(0))` is injective on `ker a` (Fourier uniqueness on the
  circle), so `ker a` is finite-dimensional with `dim ≤ N`.
* Theta states: `φ_j(x, y) = e^{−Kx²/2} Σ_{m∈ℤ} exp(k_n (x + iy) − k_n²/2K)`, `n = j + mN`, a
  Jacobi theta function times a Gaussian, are smooth, lie in `torusSpace`, are annihilated by
  `a`, and are eigenvectors of the shift `y ↦ y + L_y/N` with the distinct eigenvalues
  `e^{2πij/N}`; hence `φ_0, …, φ_{N−1}` are linearly independent.
* `dim ker a = N` exactly, and every element of `ker a` is a combination of the `φ_j`.
* Truncation limit: for abstract ladder operators (`[a, a†] = 1`, adjoint, finite `ker a`),
  the Jacobian `exp(−2iα Σ_{m ≤ ⌊Λ/λ⌋} e^{−sλm}(dim E₊(m) − dim E₋(m)))` truncated at energy
  `Λ` is constant in `Λ` (cutoff independence), so its `Λ → ∞` limit is trivially
  `exp(−2iα dim ker a)` for every `s`; and the Berezin Jacobian of the chiral rotation on any finite mode space whose
  chirality imbalance is that of the levels `0, …, M` equals the same number.

Proof sketch: differentiate the Fourier coefficient under the integral and integrate by parts
in `y` (periodicity kills the boundary term); solve the scalar linear ODE; Fourier coefficients
of the shifted function are shifted, so all `c_n(0)` are fixed by `n mod N`. The theta states
come from `jacobiTheta₂` (holomorphic for `Im τ > 0`), so `a φ_j = 0` is the Cauchy–Riemann
equation. The truncated Jacobian is constant by `landau_heat_supertrace`.

Not covered: identifying the abstract `L²` ladder operator of `AxialAnomalyIndex` with this
differential operator (the Hilbert-space closure; here the space is `C¹` quasi-periodic
functions); the continuum Grassmann measure itself (only its truncations; their limit is
that of a constant sequence and is not a construction of the measure);
non-constant fields, whose local density needs the Seeley–DeWitt heat-kernel expansion.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusSmooth` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `partialX`, `partialY`,
`hasDerivAt_partialX`, `hasDerivAt_partialY`, `continuous_partialX`, `continuous_partialY`,
`torusSpace`, `landauLower`, `torusLower`, `kMode`, `phase`, `modeCoeff`, `continuous_phase`,
`periodic_eq_zero_of_coeff`, `continuous_slice`, `mode_ibp`, `modeCoeff_hasDerivAt`,
`gaussExponent`, `gaussExponent_hasDerivAt`, `modeCoeff_gaussian`, `modeCoeff_shift`, `torusLLL`,
`mem_torusLLL_iff`, `lllCoeffMap`, `lllCoeffMap_injective`, `thetaTerm`, `lllTheta`, `lllState`,
`lllTau`, `lllZ`, `lllTheta_differentiable`, `lllState_contDiff`, `lllState_mem`,
`lllState_lower`, `yShift`, `lllState_yShift`, `lllState_ne_zero`, `lllBasisVec`,
`lllBasisVec_linearIndependent`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory intervalIntegral

noncomputable section

/-! ## Partial derivatives -/

/-! ## The torus space and the lowering operator -/

/-! ## Fourier modes in `y` -/

/-! ## Each Fourier mode of a lowest-Landau-level state is a Gaussian -/

section ModeAnalysis

variable {K Lx Ly : ℝ}

end ModeAnalysis

/-! ## Upper bound: `dim ker a ≤ N` -/

section Kernel

variable {K Lx Ly : ℝ}

/-- Upper bound: the lowest Landau level is finite-dimensional, of dimension at most `N`. -/
theorem torusLLL_finrank_le (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (torusLLL K Lx Ly) ∧ Module.finrank ℂ (torusLLL K Lx Ly) ≤ N := by
  have hinj := lllCoeffMap_injective hLy N hN hFlux
  have hfin : FiniteDimensional ℂ (torusLLL K Lx Ly) := Module.Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end Kernel

/-! ## Lower bound: the theta-function guiding-centre states -/

section Theta

variable {K Lx Ly : ℝ}

end Theta

/-! ## Independence and the dimension count -/

section Dimension

variable {K Lx Ly : ℝ}

/-- **Lowest-Landau-level degeneracy on the torus.** For flux `KLₓL_y = 2πN`, the kernel of
`a = ∂ₓ + i∂_y + Kx` on continuously differentiable wave functions with the magnetic boundary
conditions has dimension exactly `N`. -/
theorem torusLLL_finrank (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    FiniteDimensional ℂ (torusLLL K Lx Ly) ∧ Module.finrank ℂ (torusLLL K Lx Ly) = N := by
  obtain ⟨hfin, hle⟩ := torusLLL_finrank_le hLy N hN hFlux
  refine ⟨hfin, le_antisymm hle ?_⟩
  have := (lllBasisVec_linearIndependent hK hLy N hN hFlux).fintype_card_le_finrank
  simpa using this

/-- The guiding-centre states span the lowest Landau level: every continuously differentiable
quasi-periodic solution of `aψ = 0` is a combination of the `N` theta-function states. (The
coefficient map is injective, so the images of the `N` states are independent in `ℂ^N` and
span it.) -/
theorem lllBasisVec_spans (hK : 0 < K) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (ψ : torusLLL K Lx Ly) :
    ∃ c : Fin N → ℂ, ∑ j, c j • lllBasisVec hK hLy N hN hFlux j = ψ := by
  have hli := lllBasisVec_linearIndependent hK hLy N hN hFlux
  have hinj := lllCoeffMap_injective hLy N hN hFlux
  have hli' : LinearIndependent ℂ (lllCoeffMap K Lx Ly N ∘ lllBasisVec hK hLy N hN hFlux) :=
    hli.map_injOn (lllCoeffMap K Lx Ly N) hinj.injOn
  have hspan := hli'.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : lllCoeffMap K Lx Ly N ψ ∈
      Submodule.span ℂ (Set.range (lllCoeffMap K Lx Ly N ∘ lllBasisVec hK hLy N hN hFlux)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨c, hinj ?_⟩
  rw [map_sum]
  simpa only [map_smul, Function.comp_apply] using hc

end Dimension


/-! ## The regularized Jacobian as a limit of mode truncations -/

section TruncationLimit

open Filter Topology Module.End
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Cutoff independence of the truncated chiral Jacobian. With the modes truncated at energy `Λ`
(Landau levels `m ≤ ⌊Λ/λ⌋`), the regularized Jacobian
`exp(−2iα Σ_m e^{−sλm}(dim E₊(m) − dim E₋(m)))` does not depend on `Λ`, by
`landau_heat_supertrace`; the `Λ → ∞` limit of this constant sequence is
`exp(−2iα · dim ker a)` for every `s`. No continuum Grassmann measure is constructed: the limit is
taken of the truncated Jacobians, not derived from a measure. -/
theorem regularized_jacobian_tendsto (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    [FiniteDimensional ℂ (LinearMap.ker a)] (s lam α : ℝ) :
    Tendsto (fun Λ : ℝ => cexp (-2 * ((α : ℂ) * I) *
        ((∑ m ∈ Finset.range (⌊Λ / lam⌋₊ + 1), Real.exp (-(s * lam * m)) *
          ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
            Module.finrank ℂ (eigenspace (a * ad) (m : ℂ))) : ℝ) : ℂ)))
      atTop (𝓝 (cexp (-2 * ((α : ℂ) * I) * (Module.finrank ℂ (LinearMap.ker a) : ℂ)))) := by
  have hconst : (fun Λ : ℝ => cexp (-2 * ((α : ℂ) * I) *
      ((∑ m ∈ Finset.range (⌊Λ / lam⌋₊ + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (ad * a) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (a * ad) (m : ℂ))) : ℝ) : ℂ))) =
      fun _ => cexp (-2 * ((α : ℂ) * I) * (Module.finrank ℂ (LinearMap.ker a) : ℂ)) := by
    funext Λ
    rw [landau_heat_supertrace a ad hAdj hComm]
    push_cast
    rfl
  rw [hconst]
  exact tendsto_const_nhds

/-- Berezin Jacobian on a Landau-level truncation. If the chirality-`+` modes `n` and `−` modes
`m` of a finite mode space are the levels `0, …, M` (so `#n − #m = Σ_{l ≤ M}(dim E₊(l) −
dim E₋(l))`), the Berezin Jacobian of the chiral rotation is `exp(−2iα · dim ker a)`, for every
mode operator `A`, every heat-kernel cutoff and every truncation level `M`. -/
theorem truncated_berezin_jacobian (a ad : V →ₗ[ℂ] V)
    (hAdj : ∀ x y : V, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ) (hComm : ∀ v : V, a (ad v) - ad (a v) = v)
    [FiniteDimensional ℂ (LinearMap.ker a)] {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (M : ℕ)
    (hModes : (Fintype.card n : ℝ) - Fintype.card m =
      ∑ l ∈ Finset.range (M + 1), ((Module.finrank ℂ (eigenspace (ad * a) (l : ℂ)) : ℝ) -
        Module.finrank ℂ (eigenspace (a * ad) (l : ℂ))))
    (A : Matrix m n ℂ) (α : ℝ) (s : ℂ) (v w : n ⊕ m → (n ⊕ m → ℂ)) :
    ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det v *
        ((Pi.basisFun ℂ (n ⊕ m)).map (chiralRotationEquiv n m α)).det w =
      cexp (-2 * ((α : ℂ) * I) * (Module.finrank ℂ (LinearMap.ker a) : ℂ)) *
        ((Pi.basisFun ℂ (n ⊕ m)).det v * (Pi.basisFun ℂ (n ⊕ m)).det w) := by
  rw [chiral_berezin_jacobian A α s v w, chiral_supertrace_heat]
  have h := landau_heat_supertrace a ad hAdj hComm 0 1 M
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at h
  rw [← hModes] at h
  have hc : ((Fintype.card n : ℂ) - Fintype.card m) = (Module.finrank ℂ (LinearMap.ker a) : ℂ) := by
    exact_mod_cast h
  rw [hc]

end TruncationLimit

end

end Coelestis.ParticlePhysics
