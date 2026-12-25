import Coelestis.AdvancedQuantum.LandauPlanarCompleteness
import Physlib.Mathematics.InnerProductSpace.Gaussian
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.RealAnalytic

/-!
# QA-19 · Landau levels on the plane: Hilbert basis of `L²(ℝ_x × ℝ_y)` and the operator diagonal in it

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge `A = (0, B x)` (QA-37 conventions, `α = 0`). This file carries the mixed-representation basis
of `LandauPlanarCompleteness` back to the position representation `L²(ℝ_x × ℝ_y)`.

Proved here, without hypotheses beyond positivity of `m`, `e`, `B`:

* Fourier analysis on `ℝ` for `L¹ ∩ L²` functions: the inverse transform preserves `L²`, the
  inner-product (Parseval) and multiplication formulas, and the `L²`-norm identity.
* **Planar Hilbert basis.** For a sheared Hermite product `Φ_{n,j}(x, k) = φₙ(x − c k) χⱼ(k)` the
  wave packets `Ψ_{n,j}(x, y) = ∫ e^{2πiky} Φ_{n,j}(x, k) dk` (inverse Fourier transform in the
  second variable) form a Hilbert basis of `L²(ℝ²)`. Orthonormality comes from Plancherel on each
  slice `x = const`; completeness from Parseval for the partial Fourier transform on simple
  functions, Bessel's inequality and density of simple functions in `L²`.
* **Planar Landau equation.** With the cyclotron oscillator for `φₙ` and slope `c = 2πħ/(eB)`, each
  `Ψ_{n,j}` is smooth enough to differentiate under the integral sign (Schwartz bounds and dominated
  differentiation) and solves the Landau-gauge magnetic Schrödinger equation pointwise on the plane
  at the Landau energy `ħω_c(n + 1/2)`, for every auxiliary oscillator `Q'` labelling `j`.
* **Operator form.** For any Hilbert basis `b` and real numbers `λᵢ`, the operator acting as
  `b i ↦ λᵢ b i` on the algebraic span of the basis is essentially self-adjoint (PhyslibAlpha's
  eigenbasis criterion) and is diagonalised by the isometric equivalence `b.repr : H ≃ₗᵢ ℓ²`.
  `landauPlanarHamiltonian` is this operator for the planar basis with `λ_{n,j} = ħω_c(n+1/2)`:
  an operator defined diagonal in the planar Landau basis, so its self-adjointness and diagonal
  form hold by construction. The non-definitional content is that each basis vector is almost
  everywhere a pointwise solution of the magnetic Schrödinger equation.

Not covered here: identification of the diagonal operator with the differential operator. That is
`LandauSchwartzCore` (`landauSchwartzHamiltonian_spectral`, the QA-19 headline), which proves that
the closure of the differential operator on the Schwartz space equals the closure of
`landauPlanarHamiltonian`. Also not covered: the core `C_c^∞(ℝ²)` and the spectral measure of the
closure.

Proof sketch: slice-wise Plancherel plus Fubini for orthonormality; Parseval via simple functions
for completeness; `hasDerivAt_integral_of_dominated_loc_of_deriv_le` twice in `x`, twice in `y`,
then the oscillator eigen-equation inside the integral;
`isEssentiallySelfAdjoint_of_hilbertBasis_eigenvectors` for the operator.

The Fourier lemmas, `eigenSchwartz`, `planarMode`, `partialFourier` and the planar-mode square
integrability, orthonormality and completeness are in
`CoelestisShared.AdvancedQuantum.LandauPlanarModes`, one copy for both trees.

Catalogue: QA-19 (proposed propositions in the round report).
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

/-- **Planar Hilbert basis.** The planar modes form a Hilbert basis of `L²(ℝ_x × ℝ_y)`. -/
theorem planarMode_hilbertBasis (Q Q' : HarmonicOscillator) (c : ℝ) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ∀ i : ℕ × ℕ, (b i : ℝ × ℝ → ℂ) =ᵐ[volume] planarMode Q Q' c i.1 i.2 := by
  refine ⟨HilbertBasis.mk (planarMode_orthonormal Q Q' c) (planarMode_complete Q Q' c).ge,
    fun i => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact MemLp.coeFn_toLp _

/-! ### The planar equation, by differentiation under the integral -/

/-- Momentum integrals `∫ e^{2πiky} u(x − c k) w(k) (2πik)^p dk` of Schwartz profiles. -/
noncomputable def kInt (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) : ℂ :=
  ∫ k : ℝ, cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ p

private lemma norm_phase (k y : ℝ) : ‖cexp (2 * Real.pi * I * k * y)‖ = 1 := by
  have h : (2 * Real.pi * I * k * y : ℂ) = ((2 * Real.pi * k * y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_twoPiIk (k : ℝ) : ‖(2 * Real.pi * I * k : ℂ)‖ = 2 * Real.pi * ‖k‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  simp

private lemma norm_kIntegrand_le (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y k : ℝ) :
    ‖cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ p‖ ≤
      SchwartzMap.seminorm ℂ 0 0 u * (2 * Real.pi) ^ p * (‖k‖ ^ p * ‖w k‖) := by
  rw [norm_mul, norm_mul, norm_mul, norm_phase, norm_pow, norm_twoPiIk]
  have hu := norm_le_seminorm ℂ u (x - c * k)
  calc 1 * (‖u (x - c * k)‖ * ‖w k‖) * (2 * Real.pi * ‖k‖) ^ p
      = ‖u (x - c * k)‖ * ((2 * Real.pi) ^ p * (‖k‖ ^ p * ‖w k‖)) := by ring
    _ ≤ SchwartzMap.seminorm ℂ 0 0 u * ((2 * Real.pi) ^ p * (‖k‖ ^ p * ‖w k‖)) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

private lemma continuous_kIntegrand (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    Continuous (fun k : ℝ =>
      cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ p) := by
  have hu : Continuous (fun k : ℝ => u (x - c * k)) :=
    u.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))
  exact ((Complex.continuous_exp.comp (by fun_prop)).mul (hu.mul w.continuous)).mul (by fun_prop)

private lemma integrable_kIntegrand (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    Integrable (fun k : ℝ =>
      cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ p) :=
  Integrable.mono' ((w.integrable_pow_mul volume p).const_mul _)
    (continuous_kIntegrand c u w p x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => norm_kIntegrand_le c u w p x y k)

theorem hasDerivAt_kInt_y (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun y' => kInt c u w p x y') (kInt c u w (p + 1) x y) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := y)
    (F := fun (y' : ℝ) (k : ℝ) => cexp (2 * Real.pi * I * k * y') * (u (x - c * k) * w k) *
      (2 * Real.pi * I * k) ^ p)
    (F' := fun (y' : ℝ) (k : ℝ) => cexp (2 * Real.pi * I * k * y') * (u (x - c * k) * w k) *
      (2 * Real.pi * I * k) ^ (p + 1))
    (bound := fun k => SchwartzMap.seminorm ℂ 0 0 u * (2 * Real.pi) ^ (p + 1) *
      (‖k‖ ^ (p + 1) * ‖w k‖))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun y' =>
      (continuous_kIntegrand c u w p x y').aestronglyMeasurable)
    (integrable_kIntegrand c u w p x y)
    (continuous_kIntegrand c u w (p + 1) x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k y' _ => norm_kIntegrand_le c u w (p + 1) x y' k)
    ((w.integrable_pow_mul volume (p + 1)).const_mul _)
    (Filter.Eventually.of_forall fun k y' _ => by
      have hlin : HasDerivAt (fun t : ℝ => (2 * Real.pi * I * k : ℂ) * (t : ℂ))
          ((2 * Real.pi * I * k : ℂ) * 1) y' :=
        Complex.ofRealCLM.hasDerivAt.const_mul _
      have hexp := (hlin.cexp.mul_const (u (x - c * k) * w k)).mul_const
        ((2 * Real.pi * I * k) ^ p)
      convert hexp using 1
      ring)
  exact h.2

theorem hasDerivAt_kInt_x (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun x' => kInt c u w p x' y) (kInt c (derivCLM ℂ ℂ u) w p x y) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x)
    (F := fun (x' : ℝ) (k : ℝ) => cexp (2 * Real.pi * I * k * y) * (u (x' - c * k) * w k) *
      (2 * Real.pi * I * k) ^ p)
    (F' := fun (x' : ℝ) (k : ℝ) =>
      cexp (2 * Real.pi * I * k * y) * (derivCLM ℂ ℂ u (x' - c * k) * w k) *
      (2 * Real.pi * I * k) ^ p)
    (bound := fun k => SchwartzMap.seminorm ℂ 0 0 (derivCLM ℂ ℂ u) * (2 * Real.pi) ^ p *
      (‖k‖ ^ p * ‖w k‖))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x' =>
      (continuous_kIntegrand c u w p x' y).aestronglyMeasurable)
    (integrable_kIntegrand c u w p x y)
    (continuous_kIntegrand c (derivCLM ℂ ℂ u) w p x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k x' _ =>
      norm_kIntegrand_le c (derivCLM ℂ ℂ u) w p x' y k)
    ((w.integrable_pow_mul volume p).const_mul _)
    (Filter.Eventually.of_forall fun k x' _ => by
      have hu : HasDerivAt (fun t => u (t - c * k)) (deriv u (x' - c * k)) x' :=
        (u.hasDerivAt (x' - c * k)).comp_sub_const x' (c * k)
      have h2 := ((hu.mul_const (w k)).const_mul (cexp (2 * Real.pi * I * k * y))).mul_const
        ((2 * Real.pi * I * k) ^ p)
      simpa only [derivCLM_apply] using h2)
  exact h.2

private lemma integral_lin4 {F1 F2 F3 F4 : ℝ → ℂ} (h1 : Integrable F1) (h2 : Integrable F2)
    (h3 : Integrable F3) (h4 : Integrable F4) (a1 a2 a3 a4 : ℂ) :
    ∫ k, (a1 * F1 k + a2 * F2 k + a3 * F3 k + a4 * F4 k) =
      a1 * (∫ k, F1 k) + a2 * (∫ k, F2 k) + a3 * (∫ k, F3 k) + a4 * (∫ k, F4 k) := by
  have i12 : Integrable (fun k => a1 * F1 k + a2 * F2 k) := (h1.const_mul a1).add (h2.const_mul a2)
  have i123 : Integrable (fun k => a1 * F1 k + a2 * F2 k + a3 * F3 k) :=
    i12.add (h3.const_mul a3)
  rw [integral_add i123 (h4.const_mul a4), integral_add i12 (h3.const_mul a3),
    integral_add (h1.const_mul a1) (h2.const_mul a2)]
  simp only [integral_const_mul]

private lemma partialY_kInt (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) :
    partialY (fun x y => kInt c u w p x y) = fun x y => kInt c u w (p + 1) x y := by
  funext x y
  exact (hasDerivAt_kInt_y c u w p x y).deriv

private lemma partialX_kInt (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) :
    partialX (fun x y => kInt c u w p x y) = fun x y => kInt c (derivCLM ℂ ℂ u) w p x y := by
  funext x y
  exact (hasDerivAt_kInt_x c u w p x y).deriv

theorem planarMode_eq_kInt (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (x y : ℝ) :
    planarMode Q Q' c n j (x, y) = kInt c (eigenSchwartz Q n) (eigenSchwartz Q' j) 0 x y := by
  rw [planarMode_apply, Real.fourierInv_eq', kInt]
  congr 1
  funext k
  simp only [shearedHermite, eigenSchwartz_apply, Real.inner_apply, smul_eq_mul, pow_zero,
    mul_one]
  congr 2
  push_cast
  ring

/-- Guiding-centre slope `2πħ/(eB)` matching the Fourier convention `e^{2πiky}`. -/
noncomputable def planarSlope (e B : ℝ) : ℝ := 2 * Real.pi * (ℏ : ℝ) / (e * B)

/-- Planar Landau mode `Ψ_{n,j}(x, y) = ∫ e^{2πiky} φₙ(x − 2πħk/(eB)) χⱼ(k) dk`, a superposition of
the Landau-gauge states of level `n` with momentum `2πħk` along `y` and Hermite weight `χⱼ`. -/
noncomputable def landauPlanarMode (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) : ℝ × ℝ → ℂ :=
  planarMode (cyclotronOscillator m e B hMass hCharge hField) Q' (planarSlope e B) n j

/-- **Planar Landau equation.** Every planar Landau mode solves the magnetic Schrödinger equation
in the Landau gauge pointwise on the plane, at the Landau energy `ħω_c(n + 1/2)`. -/
theorem landauPlanarMode_equation (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (x y : ℝ) :
    magneticHamiltonian 0 m e B
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) x y =
      landauLevel m e B n * landauPlanarMode m e B hMass hCharge hField Q' n j (x, y) := by
  set Q := cyclotronOscillator m e B hMass hCharge hField
  set c := planarSlope e B
  set u := eigenSchwartz Q n
  set w := eigenSchwartz Q' j
  set u' := derivCLM ℂ ℂ u
  set u'' := derivCLM ℂ ℂ u'
  have hψ : (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) =
      fun x' y' => kInt c u w 0 x' y' := by
    funext x' y'; exact planarMode_eq_kInt Q Q' c n j x' y'
  have hKX : kineticX 0 e B (fun x' y' => kInt c u w 0 x' y') =
      fun x' y' => -(I * (ℏ : ℝ)) * kInt c u' w 0 x' y' := by
    funext x' y'; simp only [kineticX, partialX_kInt]; push_cast; ring
  have hKXX : kineticX 0 e B (fun x' y' => -(I * (ℏ : ℝ)) * kInt c u' w 0 x' y') =
      fun x' y' => -(I * (ℏ : ℝ)) * (-(I * (ℏ : ℝ)) * kInt c u'' w 0 x' y') := by
    funext x' y'
    simp only [kineticX, partialX, deriv_const_mul_field']
    rw [show (fun x'' => kInt c u' w 0 x'' y') = fun x'' => kInt c u' w 0 x'' y' from rfl,
      (hasDerivAt_kInt_x c u' w 0 x' y').deriv]
    push_cast; ring
  have hKY : kineticY 0 e B (fun x' y' => kInt c u w 0 x' y') =
      fun x' y' => -(I * (ℏ : ℝ)) * kInt c u w 1 x' y' -
        ((e * B * x' : ℝ) : ℂ) * kInt c u w 0 x' y' := by
    funext x' y'; simp only [kineticY, partialY_kInt]; push_cast; ring
  have hDY : partialY (fun x' y' => -(I * (ℏ : ℝ)) * kInt c u w 1 x' y' -
        ((e * B * x' : ℝ) : ℂ) * kInt c u w 0 x' y') x y =
      -(I * (ℏ : ℝ)) * kInt c u w 2 x y - ((e * B * x : ℝ) : ℂ) * kInt c u w 1 x y := by
    simp only [partialY]
    exact (((hasDerivAt_kInt_y c u w 1 x y).const_mul _).sub
      ((hasDerivAt_kInt_y c u w 0 x y).const_mul _)).deriv
  -- assemble the left side
  have hL : magneticHamiltonian 0 m e B (fun x' y' => kInt c u w 0 x' y') x y =
      ((-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ)) * kInt c u'' w 0 x y) +
        ((-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ)) * kInt c u w 2 x y -
            ((e * B * x : ℝ) : ℂ) * kInt c u w 1 x y) -
          (((1 - 0) * e * B * x : ℝ) : ℂ) * (-(I * (ℏ : ℝ)) * kInt c u w 1 x y -
            ((e * B * x : ℝ) : ℂ) * kInt c u w 0 x y))) / (2 * m) := by
    simp only [magneticHamiltonian, hKX, hKXX, hKY]
    congr 2
    simp only [kineticY]
    rw [hDY]
  rw [hψ, hL, show landauPlanarMode m e B hMass hCharge hField Q' n j (x, y) = kInt c u w 0 x y
    from planarMode_eq_kInt Q Q' c n j x y]
  have hm2 : (2 * (m : ℂ)) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hMass.ne'
    exact mul_ne_zero two_ne_zero this
  rw [div_eq_iff hm2]
  have hLin := integral_lin4 (integrable_kIntegrand c u'' w 0 x y)
    (integrable_kIntegrand c u w 2 x y)
    (integrable_kIntegrand c u w 1 x y) (integrable_kIntegrand c u w 0 x y)
    ((-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ)))) ((-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ))))
    ((-(I * (ℏ : ℝ))) * (-((e * B * x : ℝ) : ℂ)) + (-(((1 - 0) * e * B * x : ℝ) : ℂ)) *
      (-(I * (ℏ : ℝ)))) ((((1 - 0) * e * B * x : ℝ) : ℂ) * ((e * B * x : ℝ) : ℂ))
  have hR : (landauLevel m e B n : ℂ) * kInt c u w 0 x y * (2 * m) =
      ∫ k : ℝ, ((landauLevel m e B n : ℂ) * (2 * m)) *
        (cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ 0) := by
    rw [integral_const_mul, kInt]; ring
  have hLhs : (-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ)) * kInt c u'' w 0 x y) +
        ((-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ)) * kInt c u w 2 x y -
            ((e * B * x : ℝ) : ℂ) * kInt c u w 1 x y) -
          (((1 - 0) * e * B * x : ℝ) : ℂ) * (-(I * (ℏ : ℝ)) * kInt c u w 1 x y -
            ((e * B * x : ℝ) : ℂ) * kInt c u w 0 x y)) =
      ∫ k : ℝ, ((-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ))) *
          (cexp (2 * Real.pi * I * k * y) * (u'' (x - c * k) * w k) * (2 * Real.pi * I * k) ^ 0) +
        (-(I * (ℏ : ℝ))) * (-(I * (ℏ : ℝ))) *
          (cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ 2) +
        ((-(I * (ℏ : ℝ))) * (-((e * B * x : ℝ) : ℂ)) + (-(((1 - 0) * e * B * x : ℝ) : ℂ)) *
          (-(I * (ℏ : ℝ)))) *
          (cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ 1) +
        ((((1 - 0) * e * B * x : ℝ) : ℂ) * ((e * B * x : ℝ) : ℂ)) *
          (cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) *
            (2 * Real.pi * I * k) ^ 0)) := by
    rw [hLin]; simp only [kInt]; ring
  rw [hLhs, hR]
  congr 1
  funext k
  have hφ : ⇑u = Q.eigenfunction n := funext (eigenSchwartz_apply Q n)
  have hu' : ⇑u' = deriv (Q.eigenfunction n) := by
    funext t; simp only [u', derivCLM_apply, hφ]
  have hu'' : ⇑u'' = deriv (deriv (Q.eigenfunction n)) := by
    funext t; simp only [u'', derivCLM_apply, hu']
  rw [hu'', hφ]
  have hT := Q.schrodingerOperator_eigenfunction n (x - c * k)
  simp only [HarmonicOscillator.schrodingerOperator, HarmonicOscillator.eigenValue] at hT
  have hQm : Q.m = m := rfl
  have hQω : Q.ω = e * B / m := rfl
  rw [hQm, hQω] at hT
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hMass.ne'
  have heC : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr hCharge.ne'
  have hBC : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hField.ne'
  generalize Q.eigenfunction n (x - c * k) = A at hT ⊢
  generalize deriv (deriv (Q.eigenfunction n)) (x - c * k) = A2 at hT ⊢
  generalize cexp (2 * Real.pi * I * k * y) = E0
  generalize w k = W
  simp only [c, planarSlope, landauLevel, cyclotronFrequency] at hT ⊢
  push_cast at hT ⊢
  linear_combination (norm := skip) (2 * (m : ℂ) * E0 * W) * hT
  field_simp
  ring_nf
  simp only [I_sq, Complex.I_pow_four]
  ring_nf


/-! ### Operator form -/

section Operator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `b i ↦ λᵢ b i`, extended linearly to the algebraic span of the Hilbert
basis `b`. -/
noncomputable def diagonalOperator (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) : H →ₗ.[ℂ] H where
  domain := Submodule.span ℂ (Set.range b)
  toFun := (Module.Basis.span b.orthonormal.linearIndependent).constr ℂ (fun i => (lam i : ℂ) • b i)

theorem diagonalOperator_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).domain = Submodule.span ℂ (Set.range b) := rfl

theorem diagonalOperator_apply_basis (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (i : ι) :
    diagonalOperator b lam ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ = (lam i : ℂ) • b i := by
  have h2 := Module.Basis.constr_basis (Module.Basis.span b.orthonormal.linearIndependent) ℂ
    (fun i => (lam i : ℂ) • b i) i
  rw [Module.Basis.span_apply] at h2
  exact h2

/-- A diagonal operator with real eigenvalues on the span of a Hilbert basis is essentially
self-adjoint. -/
theorem diagonalOperator_isEssentiallySelfAdjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_of_hilbertBasis_eigenvectors b _ lam rfl
    (fun i => diagonalOperator_apply_basis b lam i)

/-- The isometric equivalence `b.repr : H ≃ₗᵢ ℓ²` diagonalises the operator: it becomes
multiplication by `λᵢ` on the `i`-th coordinate. -/
theorem diagonalOperator_unitary (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).domain) (i : ι) :
    b.repr (diagonalOperator b lam x) i = (lam i : ℂ) * b.repr x i := by
  classical
  let L₁ : Submodule.span ℂ (Set.range b) →ₗ[ℂ] ℂ :=
    (innerₛₗ ℂ (b i)) ∘ₗ (diagonalOperator b lam).toFun
  let L₂ : Submodule.span ℂ (Set.range b) →ₗ[ℂ] ℂ :=
    (lam i : ℂ) • ((innerₛₗ ℂ (b i)) ∘ₗ (Submodule.span ℂ (Set.range b)).subtype)
  have hL : L₁ = L₂ := by
    refine (Module.Basis.span b.orthonormal.linearIndependent).ext fun j => ?_
    have hj := diagonalOperator_apply_basis b lam j
    simp only [Module.Basis.span_apply] at hj ⊢
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.smul_apply, innerₛₗ_apply_apply,
      Submodule.subtype_apply, smul_eq_mul]
    change ⟪b i, diagonalOperator b lam ⟨b j, _⟩⟫_ℂ = _
    rw [hj, inner_smul_right, (orthonormal_iff_ite.mp (HilbertBasis.orthonormal b)) i j]
    split_ifs with h
    · subst h; ring
    · ring
  have h := LinearMap.congr_fun hL x
  simp only [L₁, L₂] at h
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact h

end Operator

/-- The planar Landau Hilbert basis of `L²(ℝ²)`: the classes of the planar Landau modes. -/
noncomputable def landauPlanarBasis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
  HilbertBasis.mk
    (planarMode_orthonormal (cyclotronOscillator m e B hMass hCharge hField) Q' (planarSlope e B))
    (planarMode_complete (cyclotronOscillator m e B hMass hCharge hField) Q' (planarSlope e B)).ge

theorem landauPlanarBasis_ae_eq (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    (landauPlanarBasis m e B hMass hCharge hField Q' i : ℝ × ℝ → ℂ) =ᵐ[volume]
      landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 := by
  rw [landauPlanarBasis, HilbertBasis.coe_mk]
  exact MemLp.coeFn_toLp _

/-- The operator defined diagonal in the planar Landau basis: eigenvalue `ħω_c(n + 1/2)` on
`Ψ_{n,j}`, on the algebraic span of the basis. It is not built from the differential operator;
`landauSchwartzHamiltonian_closure_eq` (`LandauSchwartzCore`) identifies its closure with the closure
of the differential Landau Hamiltonian on Schwartz space. -/
noncomputable def landauPlanarHamiltonian (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  diagonalOperator (landauPlanarBasis m e B hMass hCharge hField Q')
    (fun i => landauLevel m e B i.1)

/-- **Operator defined diagonal in the planar Landau basis.** It is essentially self-adjoint, is
diagonalised by the isometric equivalence of `L²(ℝ²)` with `ℓ²(ℕ × ℕ)` given by the planar basis,
with `ħω_c(n + 1/2)` on the coordinates `(n, j)`, and every basis vector is almost everywhere a
pointwise solution of the magnetic Schrödinger equation at that energy. -/
theorem landauPlanarHamiltonian_spectral (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauPlanarHamiltonian m e B hMass hCharge hField Q').IsEssentiallySelfAdjoint ∧
    (∀ (x : (landauPlanarHamiltonian m e B hMass hCharge hField Q').domain) (i : ℕ × ℕ),
      (landauPlanarBasis m e B hMass hCharge hField Q').repr
          (landauPlanarHamiltonian m e B hMass hCharge hField Q' x) i =
        (landauLevel m e B i.1 : ℂ) * (landauPlanarBasis m e B hMass hCharge hField Q').repr x i) ∧
    (∀ i : ℕ × ℕ,
      (landauPlanarBasis m e B hMass hCharge hField Q' i : ℝ × ℝ → ℂ) =ᵐ[volume]
        landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 ∧
      ∀ x y, magneticHamiltonian 0 m e B
          (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 (x', y')) x y =
        landauLevel m e B i.1 * landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 (x, y)) :=
  ⟨diagonalOperator_isEssentiallySelfAdjoint _ _, diagonalOperator_unitary _ _,
    fun i => ⟨landauPlanarBasis_ae_eq m e B hMass hCharge hField Q' i,
      landauPlanarMode_equation m e B hMass hCharge hField Q' i.1 i.2⟩⟩

end Coelestis.AdvancedQuantum
