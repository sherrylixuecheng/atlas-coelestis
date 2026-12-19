import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.TISE
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# QA-37 · Landau levels: Landau-gauge generalized eigenfunctions, ladder structure and the `L²` lowest Landau level

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, vector
potential `A = (−α B y, (1 − α) B x)` (`α = 0` Landau gauge, `α = 1/2` symmetric gauge), so
`Πₓ = −iħ∂ₓ + αeBy`, `Π_y = −iħ∂_y − (1 − α)eBx` and `H = (Πₓ² + Π_y²)/(2m)`, acting pointwise
on `ψ : ℝ → ℝ → ℂ`. Ladder operators `a = (Πₓ + iΠ_y)/√(2ħeB)`, `a† = (Πₓ − iΠ_y)/√(2ħeB)`.
`ħ` and the oscillator eigenfunctions `φₙ` are Physlib's (VR-03). Statements, assumptions and
what is not covered are in `CoelestisStatements/AdvancedQuantum/LandauLevels.lean`.

**Proof sketch.**
* Landau gauge: on `e^{iky} f(x)`, `Πₓ` acts as `−iħ f'` and `Π_y` as multiplication by
  `ħk − eBx = −eB(x − x_k)`, so `H ψ_{n,k}` is Physlib's one-dimensional oscillator equation
  (`schrodingerOperator_eigenfunction`) at `x − x_k`. Independence of `k ↦ ψ_{n,k}`: evaluate at a
  point where `φₙ ≠ 0` (Hermite polynomials are nonzero) and use Dedekind's independence of the
  characters `y ↦ e^{iky}` (`linearIndependent_monoidHom`).
* Ladder structure: slice derivatives of `C²` functions are values of `fderiv`, and the mixed
  second derivatives agree (`ContDiffAt.isSymmSndFDerivAt`), which gives `[Πₓ, Π_y] = iħeB`; then
  `a†a = (Π² − ħeB)/(2ħeB)` and `a a† = (Π² + ħeB)/(2ħeB)` by direct expansion.
* Lowest level: `(Πₓ + iΠ_y)(z^j G) = 0` for `G = e^{−eB|z|²/(4ħ)}` by explicit derivatives, so
  `H ψ_j = ħω_c(a†aψ_j + ψ_j/2) = (ħω_c/2)ψ_j`. `‖ψ_j‖² = (x² + y²)^j e^{−eB(x²+y²)/(2ħ)}` expands
  binomially into products of one-dimensional Gaussian moments (`integrable_rpow_mul_exp_neg_mul_sq`,
  `Integrable.mul_prod`). Independence: a vanishing combination gives a polynomial in `z` vanishing
  on `ℂ`.
-/

open Complex QuantumMechanics.OneDimension Constants

namespace Coelestis.AdvancedQuantum

/-- Partial derivative in `x` of a wave function `ψ x y` on the plane. -/
noncomputable def partialX (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => deriv (fun x' => ψ x' y) x

/-- Partial derivative in `y` of a wave function `ψ x y` on the plane. -/
noncomputable def partialY (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => deriv (fun y' => ψ x y') y

/-- Kinetic momentum `Πₓ = pₓ − e Aₓ = −iħ ∂ₓ + α e B y` for the vector potential
`A = (−α B y, (1 − α) B x)` (curl `B` for every `α`; `α = 0` is the Landau gauge, `α = 1/2` the
symmetric gauge), for a particle of charge `e` in the field `B`. -/
noncomputable def kineticX (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => -(I * (ℏ : ℝ)) * partialX ψ x y + ((α * e * B * y : ℝ) : ℂ) * ψ x y

/-- Kinetic momentum `Π_y = p_y − e A_y = −iħ ∂_y − (1 − α) e B x` for the vector potential
`A = (−α B y, (1 − α) B x)`. -/
noncomputable def kineticY (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => -(I * (ℏ : ℝ)) * partialY ψ x y - (((1 - α) * e * B * x : ℝ) : ℂ) * ψ x y

/-- The magnetic Schrödinger operator `H = (Πₓ² + Π_y²) / (2m)` in the gauge
`A = (−α B y, (1 − α) B x)`, acting pointwise on wave functions on the plane. -/
noncomputable def magneticHamiltonian (α m e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (kineticX α e B (kineticX α e B ψ) x y + kineticY α e B (kineticY α e B ψ) x y) /
    (2 * m)

/-- Cyclotron frequency `ω_c = e B / m`. -/
noncomputable def cyclotronFrequency (m e B : ℝ) : ℝ := e * B / m

/-- The `n`-th Landau level `ħ ω_c (n + 1/2)`. -/
noncomputable def landauLevel (m e B : ℝ) (n : ℕ) : ℝ :=
  (ℏ : ℝ) * cyclotronFrequency m e B * (n + 1 / 2)

/-- Guiding-centre position `x_k = ħ k / (e B)` of the Landau-gauge state with `p_y = ħ k`. -/
noncomputable def guidingCentre (e B k : ℝ) : ℝ := (ℏ : ℝ) * k / (e * B)

/-- The one-dimensional oscillator of mass `m` and frequency `ω_c` (Physlib). -/
noncomputable def cyclotronOscillator (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) : HarmonicOscillator where
  m := m
  ω := cyclotronFrequency m e B
  hω := div_pos (mul_pos hCharge hField) hMass
  hm := hMass

/-- The Landau-gauge state `ψ_{n,k}(x, y) = e^{iky} φₙ(x − x_k)`, a plane wave along `y` times
the `n`-th oscillator eigenfunction of frequency `ω_c` centred at the guiding centre `x_k`. -/
noncomputable def landauState (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) (k : ℝ) : ℝ → ℝ → ℂ :=
  fun x (y : ℝ) => exp (I * k * y) *
    (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n (x - guidingCentre e B k)

private lemma hasDerivAt_planeWave (k y : ℝ) :
    HasDerivAt (fun y' : ℝ => exp (I * k * y')) (I * k * exp (I * k * y)) y := by
  have h : HasDerivAt (fun y' : ℝ => I * k * (y' : ℂ)) (I * k * 1) y :=
    (Complex.ofRealCLM.hasDerivAt.const_mul (I * k))
  have := h.cexp
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

lemma partialX_planeWave (k : ℝ) (f : ℝ → ℂ) :
    partialX (fun x (y : ℝ) => exp (I * k * y) * f x) = fun x (y : ℝ) => exp (I * k * y) * deriv f x := by
  funext x y
  simp [partialX, deriv_const_mul_field']

lemma partialY_planeWave (k : ℝ) (f : ℝ → ℂ) :
    partialY (fun x (y : ℝ) => exp (I * k * y) * f x) =
      fun x (y : ℝ) => I * k * (exp (I * k * y) * f x) := by
  funext x y
  simp only [partialY]
  rw [((hasDerivAt_planeWave k y).mul_const (f x)).deriv]
  ring

lemma kineticX_planeWave (e B k : ℝ) (f : ℝ → ℂ) :
    kineticX 0 e B (fun x (y : ℝ) => exp (I * k * y) * f x) =
      fun x (y : ℝ) => exp (I * k * y) * (-(I * (ℏ : ℝ)) * deriv f x) := by
  funext x y
  simp only [kineticX, partialX_planeWave]
  push_cast
  ring

lemma kineticY_planeWave (e B k : ℝ) (f : ℝ → ℂ) :
    kineticY 0 e B (fun x (y : ℝ) => exp (I * k * y) * f x) =
      fun x (y : ℝ) => exp (I * k * y) * (((ℏ : ℝ) * k - e * B * x : ℝ) * f x) := by
  funext x y
  simp only [kineticY, partialY_planeWave]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **Landau levels (Landau gauge).** Each `ψ_{n,k}` satisfies the magnetic Schrödinger equation
`H ψ_{n,k} = ħ ω_c (n + 1/2) ψ_{n,k}` pointwise on the plane, for every `n` and every `k`. -/
theorem magneticHamiltonian_landauState (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) (k x y : ℝ) :
    magneticHamiltonian 0 m e B (landauState m e B hMass hCharge hField n k) x y =
      landauLevel m e B n * landauState m e B hMass hCharge hField n k x y := by
  set Q := cyclotronOscillator m e B hMass hCharge hField
  set c := guidingCentre e B k
  have hState : landauState m e B hMass hCharge hField n k =
      fun x (y : ℝ) => exp (I * k * y) * (fun x' => Q.eigenfunction n (x' - c)) x := rfl
  have hShift : ∀ g : ℝ → ℂ, deriv (fun x' => g (x' - c)) = fun x' => deriv g (x' - c) := by
    intro g; funext x'; exact deriv_comp_sub_const (f := g) (a := c) x'
  have hTISE := Q.schrodingerOperator_eigenfunction n (x - c)
  simp only [HarmonicOscillator.schrodingerOperator, HarmonicOscillator.eigenValue] at hTISE
  have hQm : Q.m = m := rfl
  have hQω : Q.ω = e * B / m := rfl
  rw [hQm, hQω] at hTISE
  rw [hState]
  have hφ := kineticX_planeWave e B k (fun x' => Q.eigenfunction n (x' - c))
  rw [hShift] at hφ
  have hφ2 := kineticX_planeWave e B k (fun x' => -(I * (ℏ : ℝ)) * deriv (Q.eigenfunction n) (x' - c))
  rw [deriv_const_mul_field', hShift] at hφ2
  have hψ := kineticY_planeWave e B k (fun x' => Q.eigenfunction n (x' - c))
  have hψ2 := kineticY_planeWave e B k
    (fun x' => (((ℏ : ℝ) * k - e * B * x' : ℝ) : ℂ) * Q.eigenfunction n (x' - c))
  simp only [magneticHamiltonian]
  rw [hφ, hφ2, hψ, hψ2]
  dsimp only
  have hc : (ℏ : ℝ) * k - e * B * x = -(e * B) * (x - c) := by
    simp only [c, guidingCentre]
    field_simp
    ring
  rw [hc]
  simp only [landauLevel, cyclotronFrequency]
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast hMass.ne'
  push_cast at hTISE ⊢
  field_simp at hTISE ⊢
  rw [I_sq]
  linear_combination hTISE

/-- The plane wave `y ↦ e^{iky}` as a character of the additive group of `ℝ`. -/
noncomputable def planeWaveChar (k : ℝ) : Multiplicative ℝ →* ℂ where
  toFun y := exp (I * k * (Multiplicative.toAdd y : ℝ))
  map_one' := by simp
  map_mul' a b := by simp [mul_add, Complex.exp_add]

lemma planeWaveChar_injective : Function.Injective planeWaveChar := by
  intro k k' hkk'
  have hFun : (fun y : ℝ => exp (I * k * y)) = fun y : ℝ => exp (I * k' * y) := by
    funext y
    have := congrArg (fun χ : Multiplicative ℝ →* ℂ => χ (Multiplicative.ofAdd y)) hkk'
    simpa [planeWaveChar] using this
  have hDeriv := hasDerivAt_planeWave k 0
  rw [hFun] at hDeriv
  have := hDeriv.unique (hasDerivAt_planeWave k' 0)
  simpa [I_ne_zero] using this

lemma exists_physHermite_ne_zero (n : ℕ) : ∃ t : ℝ, Polynomial.physHermite n t ≠ 0 := by
  by_contra hAll
  push Not at hAll
  apply Polynomial.physHermite_ne_zero n
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  apply Polynomial.funext
  intro t
  simpa [Polynomial.eval_map, Polynomial.aeval_def] using hAll t

lemma exists_eigenfunction_ne_zero (Q : HarmonicOscillator) (n : ℕ) :
    ∃ u : ℝ, Q.eigenfunction n u ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_physHermite_ne_zero n
  refine ⟨Q.ξ * t, ?_⟩
  have hξ := Q.ξ_ne_zero
  have hξpos := Q.ξ_pos
  have hpi := Real.pi_pos
  simp only [HarmonicOscillator.eigenfunction, mul_div_cancel_left₀ t hξ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (by exact_mod_cast ht))
    (by exact_mod_cast (Real.exp_pos _).ne')
  · have : (0 : ℝ) < √(2 ^ n * (n.factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
    exact one_div_ne_zero (by exact_mod_cast this.ne')
  · have : (0 : ℝ) < √(√Real.pi * Q.ξ) := Real.sqrt_pos.2 (by positivity)
    exact one_div_ne_zero (by exact_mod_cast this.ne')

/-- **Infinite degeneracy (Landau gauge).** For each level `n`, the states `ψ_{n,k}`, `k ∈ ℝ`,
are linearly independent over `ℂ` as functions on the plane. -/
theorem landauState_linearIndependent (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) :
    LinearIndependent ℂ (fun k : ℝ => landauState m e B hMass hCharge hField n k) := by
  set Q := cyclotronOscillator m e B hMass hCharge hField
  rw [linearIndependent_iff']
  intro s g hSum i hi
  obtain ⟨u, hu⟩ := exists_eigenfunction_ne_zero Q n
  set x0 := u + guidingCentre e B i
  have hChar := linearIndependent_iff'.1
    ((linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp planeWaveChar planeWaveChar_injective)
    s (fun k => g k * Q.eigenfunction n (x0 - guidingCentre e B k)) ?_ i hi
  · have hx0 : x0 - guidingCentre e B i = u := by simp [x0]
    simp only [hx0] at hChar
    exact (mul_eq_zero.1 hChar).resolve_right hu
  · funext y
    have := congrFun (congrFun hSum x0) (Multiplicative.toAdd y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [landauState, planeWaveChar, MonoidHom.coe_mk, OneHom.coe_mk]
    ring

/-! ## Commutator and ladder structure for `C²` wave functions -/

section Ladder

lemma hasDerivAt_sliceX {G : ℝ × ℝ → ℂ} {G' : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (hG : HasFDerivAt G G' (x, y)) : HasDerivAt (fun x' => G (x', y)) (G' (1, 0)) x := by
  have hLine : HasDerivAt (fun x' : ℝ => ((x', y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hG.comp_hasDerivAt x hLine

lemma hasDerivAt_sliceY {G : ℝ × ℝ → ℂ} {G' : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (hG : HasFDerivAt G G' (x, y)) : HasDerivAt (fun y' => G (x, y')) (G' (0, 1)) y := by
  have hLine : HasDerivAt (fun y' : ℝ => ((x, y') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hG.comp_hasDerivAt y hLine

lemma hasDerivAt_ofReal_affine (a c t : ℝ) :
    HasDerivAt (fun t' : ℝ => ((a * t' + c : ℝ) : ℂ)) (a : ℂ) t := by
  have h : HasDerivAt (fun t' : ℝ => a * t' + c) (a * 1) t :=
    ((hasDerivAt_id t).const_mul a).add_const c
  simpa using h.ofReal_comp

lemma kineticX_apply_of_hasDerivAt {α e B : ℝ} {g : ℝ → ℝ → ℂ} {x y : ℝ} {g' : ℂ}
    (hg : HasDerivAt (fun x' => g x' y) g' x) :
    kineticX α e B g x y = -(I * (ℏ : ℝ)) * g' + ((α * e * B * y : ℝ) : ℂ) * g x y := by
  simp [kineticX, partialX, hg.deriv]

lemma kineticY_apply_of_hasDerivAt {α e B : ℝ} {g : ℝ → ℝ → ℂ} {x y : ℝ} {g' : ℂ}
    (hg : HasDerivAt (fun y' => g x y') g' y) :
    kineticY α e B g x y = -(I * (ℏ : ℝ)) * g' - (((1 - α) * e * B * x : ℝ) : ℂ) * g x y := by
  simp [kineticY, partialY, hg.deriv]

variable {ψ : ℝ → ℝ → ℂ}

lemma hasFDerivAt_uncurry (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (p : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) p) p :=
  ((hψ.differentiable (by norm_num)) p).hasFDerivAt

private lemma hasFDerivAt_fderiv_apply (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (p w : ℝ × ℝ) :
    HasFDerivAt (fun q => fderiv ℝ (Function.uncurry ψ) q w)
      ((fderiv ℝ (Function.uncurry ψ) p).comp (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) + (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) p).flip w) p := by
  have hDiff : Differentiable ℝ (fderiv ℝ (Function.uncurry ψ)) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (hDiff p).hasFDerivAt.clm_apply (hasFDerivAt_const w p)

/-- Pointwise form of `Πₓψ` in terms of the first derivative of `(Function.uncurry ψ)`. -/
lemma kineticX_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticX α e B ψ x y =
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0) + ((α * e * B * y : ℝ) : ℂ) * ψ x y :=
  kineticX_apply_of_hasDerivAt (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y)))

lemma kineticY_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticY α e B ψ x y =
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1) - (((1 - α) * e * B * x : ℝ) : ℂ) * ψ x y :=
  kineticY_apply_of_hasDerivAt (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y)))

lemma hasDerivAt_kineticX_x (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x y : ℝ) :
    HasDerivAt (fun x' => kineticX α e B ψ x' y)
      (-(I * (ℏ : ℝ)) * fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (1, 0) (1, 0) +
        ((α * e * B * y : ℝ) : ℂ) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0)) x := by
  simp only [kineticX_apply α e B hψ]
  have h1 := hasDerivAt_sliceX (hasFDerivAt_fderiv_apply hψ (x, y) (1, 0))
  have h2 := hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add] at h1
  exact (h1.const_mul _).add (h2.const_mul _)

lemma hasDerivAt_kineticX_y (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x y : ℝ) :
    HasDerivAt (fun y' => kineticX α e B ψ x y')
      (-(I * (ℏ : ℝ)) * fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (0, 1) (1, 0) +
        ((α * e * B : ℝ) : ℂ) * ψ x y + ((α * e * B * y : ℝ) : ℂ) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1)) y := by
  simp only [kineticX_apply α e B hψ]
  have h1 := hasDerivAt_sliceY (hasFDerivAt_fderiv_apply hψ (x, y) (1, 0))
  have h2 := hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add] at h1
  have h3 := (hasDerivAt_ofReal_affine (α * e * B) 0 y).mul h2
  have h4 := (h1.const_mul (-(I * (ℏ : ℝ)))).add h3
  convert h4 using 1
  · funext y'
    simp only [Pi.add_apply, Pi.mul_apply, Function.uncurry_apply_pair]
    push_cast
    ring
  · simp only [Function.uncurry_apply_pair]
    push_cast
    ring

lemma hasDerivAt_kineticY_x (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x y : ℝ) :
    HasDerivAt (fun x' => kineticY α e B ψ x' y)
      (-(I * (ℏ : ℝ)) * fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (1, 0) (0, 1) -
        (((1 - α) * e * B : ℝ) : ℂ) * ψ x y -
          (((1 - α) * e * B * x : ℝ) : ℂ) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0)) x := by
  simp only [kineticY_apply α e B hψ]
  have h1 := hasDerivAt_sliceX (hasFDerivAt_fderiv_apply hψ (x, y) (0, 1))
  have h2 := hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add] at h1
  have h3 := (hasDerivAt_ofReal_affine ((1 - α) * e * B) 0 x).mul h2
  have h4 := (h1.const_mul (-(I * (ℏ : ℝ)))).sub h3
  convert h4 using 1
  · funext x'
    simp only [Pi.mul_apply, Pi.sub_apply, Function.uncurry_apply_pair]
    push_cast
    ring
  · simp only [Function.uncurry_apply_pair]
    push_cast
    ring

lemma hasDerivAt_kineticY_y (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x y : ℝ) :
    HasDerivAt (fun y' => kineticY α e B ψ x y')
      (-(I * (ℏ : ℝ)) * fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (0, 1) (0, 1) -
        (((1 - α) * e * B * x : ℝ) : ℂ) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1)) y := by
  simp only [kineticY_apply α e B hψ]
  have h1 := hasDerivAt_sliceY (hasFDerivAt_fderiv_apply hψ (x, y) (0, 1))
  have h2 := hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add] at h1
  exact (h1.const_mul _).sub (h2.const_mul _)

private lemma secondDeriv_symm (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) p v w = fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) p w v :=
  (ContDiffAt.isSymmSndFDerivAt (hψ.contDiffAt (x := p)) (by simp)) v w

/-- **Canonical commutator of the kinetic momenta.** For every gauge `A = (−α B y, (1 − α) B x)`
and every `C²` wave function, `[Πₓ, Π_y] ψ = iħ e B ψ` pointwise. -/
theorem kinetic_commutator (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x y : ℝ) :
    kineticX α e B (kineticY α e B ψ) x y - kineticY α e B (kineticX α e B ψ) x y =
      I * (ℏ : ℝ) * e * B * ψ x y := by
  rw [kineticX_apply_of_hasDerivAt (hasDerivAt_kineticY_x α e B hψ x y),
    kineticY_apply_of_hasDerivAt (hasDerivAt_kineticX_y α e B hψ x y),
    kineticX_apply α e B hψ, kineticY_apply α e B hψ,
    secondDeriv_symm hψ (x, y) (1, 0) (0, 1)]
  push_cast
  ring

end Ladder

section LadderOperators

variable {ψ : ℝ → ℝ → ℂ}

/-- Normalization `1 / √(2ħeB)` of the ladder operators. -/
noncomputable def ladderScale (e B : ℝ) : ℝ := (√(2 * (ℏ : ℝ) * e * B))⁻¹

/-- Lowering operator `a = (Πₓ + iΠ_y) / √(2ħeB)`. -/
noncomputable def ladderLower (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (ladderScale e B : ℂ) * (kineticX α e B ψ x y + I * kineticY α e B ψ x y)

/-- Raising operator `a† = (Πₓ − iΠ_y) / √(2ħeB)`. -/
noncomputable def ladderRaise (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (ladderScale e B : ℂ) * (kineticX α e B ψ x y - I * kineticY α e B ψ x y)

lemma ladderScale_sq (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) :
    (ladderScale e B : ℂ) ^ 2 * (2 * (ℏ : ℝ) * e * B) = 1 := by
  have hPos : 0 < 2 * (ℏ : ℝ) * e * B := by
    have := ℏ_pos; positivity
  have hReal : ladderScale e B ^ 2 * (2 * (ℏ : ℝ) * e * B) = 1 := by
    rw [ladderScale, inv_pow, Real.sq_sqrt hPos.le, inv_mul_cancel₀ hPos.ne']
  exact_mod_cast hReal

lemma kineticSq_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticX α e B (kineticX α e B ψ) x y + kineticY α e B (kineticY α e B ψ) x y =
      (-(I * (ℏ : ℝ)) * fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (1, 0) (1, 0) +
        ((α * e * B * y : ℝ) : ℂ) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0)) * (-(I * (ℏ : ℝ))) +
      ((α * e * B * y : ℝ) : ℂ) * (-(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0) +
        ((α * e * B * y : ℝ) : ℂ) * ψ x y) +
      ((-(I * (ℏ : ℝ)) * fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (0, 1) (0, 1) -
        (((1 - α) * e * B * x : ℝ) : ℂ) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1)) *
          (-(I * (ℏ : ℝ))) -
      (((1 - α) * e * B * x : ℝ) : ℂ) * (-(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1) -
        (((1 - α) * e * B * x : ℝ) : ℂ) * ψ x y)) := by
  rw [kineticX_apply_of_hasDerivAt (hasDerivAt_kineticX_x α e B hψ x y),
    kineticY_apply_of_hasDerivAt (hasDerivAt_kineticY_y α e B hψ x y),
    kineticX_apply α e B hψ, kineticY_apply α e B hψ]
  ring

/-- `a†a ψ = (Πₓ² + Π_y² − ħeB) ψ / (2ħeB)`, written with the normalization `ladderScale`. -/
lemma ladderRaise_ladderLower (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    ladderRaise α e B (ladderLower α e B ψ) x y =
      (ladderScale e B : ℂ) ^ 2 * (kineticX α e B (kineticX α e B ψ) x y +
        kineticY α e B (kineticY α e B ψ) x y - (ℏ : ℝ) * e * B * ψ x y) := by
  rw [kineticSq_apply α e B hψ]
  simp only [ladderRaise]
  have hx := ((hasDerivAt_kineticX_x α e B hψ x y).add
    ((hasDerivAt_kineticY_x α e B hψ x y).const_mul I)).const_mul (ladderScale e B : ℂ)
  have hy := ((hasDerivAt_kineticX_y α e B hψ x y).add
    ((hasDerivAt_kineticY_y α e B hψ x y).const_mul I)).const_mul (ladderScale e B : ℂ)
  rw [kineticX_apply_of_hasDerivAt (g := ladderLower α e B ψ) hx,
    kineticY_apply_of_hasDerivAt (g := ladderLower α e B ψ) hy]
  simp only [ladderLower]
  rw [kineticX_apply α e B hψ, kineticY_apply α e B hψ,
    secondDeriv_symm hψ (x, y) (1, 0) (0, 1)]
  push_cast
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring

/-- `a a† ψ = (Πₓ² + Π_y² + ħeB) ψ / (2ħeB)`. -/
lemma ladderLower_ladderRaise (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    ladderLower α e B (ladderRaise α e B ψ) x y =
      (ladderScale e B : ℂ) ^ 2 * (kineticX α e B (kineticX α e B ψ) x y +
        kineticY α e B (kineticY α e B ψ) x y + (ℏ : ℝ) * e * B * ψ x y) := by
  rw [kineticSq_apply α e B hψ]
  simp only [ladderLower]
  have hx := ((hasDerivAt_kineticX_x α e B hψ x y).sub
    ((hasDerivAt_kineticY_x α e B hψ x y).const_mul I)).const_mul (ladderScale e B : ℂ)
  have hy := ((hasDerivAt_kineticX_y α e B hψ x y).sub
    ((hasDerivAt_kineticY_y α e B hψ x y).const_mul I)).const_mul (ladderScale e B : ℂ)
  rw [kineticX_apply_of_hasDerivAt (g := ladderRaise α e B ψ) hx,
    kineticY_apply_of_hasDerivAt (g := ladderRaise α e B ψ) hy]
  simp only [ladderRaise]
  rw [kineticX_apply α e B hψ, kineticY_apply α e B hψ,
    secondDeriv_symm hψ (x, y) (1, 0) (0, 1)]
  push_cast
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring

/-- **Ladder form of the Hamiltonian.** For every gauge `A = (−α B y, (1 − α) B x)`, charge
`e > 0`, field `B > 0` and `C²` wave function, `H ψ = ħ ω_c (a†a + 1/2) ψ` pointwise, with
`a = (Πₓ + iΠ_y)/√(2ħeB)` and `a† = (Πₓ − iΠ_y)/√(2ħeB)`. -/
theorem magneticHamiltonian_eq_ladder (α m e B : ℝ) (hCharge : 0 < e) (hField : 0 < B)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    magneticHamiltonian α m e B ψ x y =
      ((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) *
        (ladderRaise α e B (ladderLower α e B ψ) x y + 1 / 2 * ψ x y) := by
  rw [ladderRaise_ladderLower α e B hψ]
  have hScale := ladderScale_sq e B hCharge hField
  simp only [magneticHamiltonian, cyclotronFrequency]
  generalize kineticX α e B (kineticX α e B ψ) x y +
    kineticY α e B (kineticY α e B ψ) x y = P
  push_cast at hScale ⊢
  linear_combination (-(P - (ℏ : ℂ) * e * B * ψ x y) / (2 * m)) * hScale

/-- **Ladder commutator.** `[a, a†] ψ = ψ` pointwise for every `C²` wave function. -/
theorem ladder_commutator (α e B : ℝ) (hCharge : 0 < e) (hField : 0 < B)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    ladderLower α e B (ladderRaise α e B ψ) x y - ladderRaise α e B (ladderLower α e B ψ) x y =
      ψ x y := by
  rw [ladderLower_ladderRaise α e B hψ, ladderRaise_ladderLower α e B hψ]
  have hScale := ladderScale_sq e B hCharge hField
  linear_combination ψ x y * hScale

end LadderOperators

/-! ## Symmetric gauge: the lowest Landau level in `L²(ℝ²)` -/

section LowestLevel

/-- Symmetric-gauge lowest-Landau-level state
`ψ_j(x, y) = (x + iy)^j exp(−e B (x² + y²) / (4ħ)) = z^j e^{−|z|²/(4ℓ²)}`, `ℓ² = ħ/(eB)`. -/
noncomputable def lowestLevelState (e B : ℝ) (j : ℕ) : ℝ → ℝ → ℂ :=
  fun x y => ((x : ℂ) + I * y) ^ j *
    (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) : ℂ)

lemma contDiff_lowestLevelState (e B : ℝ) (j : ℕ) :
    ContDiff ℝ 2 (Function.uncurry (lowestLevelState e B j)) := by
  have hX : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hY : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hG : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  exact ((hX.add (contDiff_const.mul hY)).pow j).mul hG

/-- The lowering operator annihilates every symmetric-gauge lowest-level state. -/
theorem ladderLower_lowestLevelState (e B : ℝ) (j : ℕ) (x y : ℝ) :
    ladderLower (1 / 2) e B (lowestLevelState e B j) x y = 0 := by
  have hGx : HasDerivAt (fun x' => ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x' ^ 2 + y ^ 2)) : ℝ) : ℂ))
      ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) *
        (-(e * B / (4 * (ℏ : ℝ))) * (2 * x)) : ℝ) : ℂ) x := by
    have h : HasDerivAt (fun x' : ℝ => -(e * B / (4 * (ℏ : ℝ))) * (x' ^ 2 + y ^ 2))
        (-(e * B / (4 * (ℏ : ℝ))) * (2 * x)) x := by
      have := ((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul (-(e * B / (4 * (ℏ : ℝ))))
      simpa using this
    exact h.exp.ofReal_comp
  have hGy : HasDerivAt (fun y' => ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y' ^ 2)) : ℝ) : ℂ))
      ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) *
        (-(e * B / (4 * (ℏ : ℝ))) * (2 * y)) : ℝ) : ℂ) y := by
    have h : HasDerivAt (fun y' : ℝ => -(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y' ^ 2))
        (-(e * B / (4 * (ℏ : ℝ))) * (2 * y)) y := by
      have := ((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_mul (-(e * B / (4 * (ℏ : ℝ))))
      simpa using this
    exact h.exp.ofReal_comp
  have hZx : HasDerivAt (fun x' : ℝ => ((x' : ℂ) + I * y) ^ j)
      (j * ((x : ℂ) + I * y) ^ (j - 1) * 1) x :=
    (Complex.ofRealCLM.hasDerivAt.add_const (I * y)).pow j
  have hZy : HasDerivAt (fun y' : ℝ => ((x : ℂ) + I * y') ^ j)
      (j * ((x : ℂ) + I * y) ^ (j - 1) * (I * 1)) y :=
    ((Complex.ofRealCLM.hasDerivAt.const_mul I).const_add (x : ℂ)).pow j
  have hx := kineticX_apply_of_hasDerivAt (α := 1 / 2) (e := e) (B := B)
    (g := lowestLevelState e B j) (hZx.mul hGx)
  have hy := kineticY_apply_of_hasDerivAt (α := 1 / 2) (e := e) (B := B)
    (g := lowestLevelState e B j) (hZy.mul hGy)
  simp only [ladderLower, hx, hy, lowestLevelState]
  generalize Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) = E
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

/-- **Lowest Landau level.** In the symmetric gauge `A = (−B y/2, B x/2)`, every
`ψ_j = z^j e^{−|z|²/(4ℓ²)}` satisfies `H ψ_j = (ħ ω_c / 2) ψ_j` pointwise. -/
theorem magneticHamiltonian_lowestLevelState (m e B : ℝ) (hCharge : 0 < e) (hField : 0 < B)
    (j : ℕ) (x y : ℝ) :
    magneticHamiltonian (1 / 2) m e B (lowestLevelState e B j) x y =
      landauLevel m e B 0 * lowestLevelState e B j x y := by
  rw [magneticHamiltonian_eq_ladder (1 / 2) m e B hCharge hField
    (contDiff_lowestLevelState e B j)]
  have hZero : ladderLower (1 / 2) e B (lowestLevelState e B j) = fun _ _ => 0 := by
    funext x' y'
    exact ladderLower_lowestLevelState e B j x' y'
  have hRaise : ladderRaise (1 / 2) e B (fun _ _ => 0) x y = 0 := by
    simp [ladderRaise, kineticX, kineticY, partialX, partialY]
  rw [hZero, hRaise, landauLevel]
  push_cast
  ring

private lemma integrable_sq_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (i : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ => (x ^ 2) ^ i * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := ((2 * i : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((2 * i : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast, pow_mul]

private lemma norm_lowestLevelState_sq (e B : ℝ) (j : ℕ) (x y : ℝ) :
    ‖lowestLevelState e B j x y‖ ^ 2 =
      ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℕ) : ℝ) *
        (((x ^ 2) ^ i * Real.exp (-(e * B / (2 * (ℏ : ℝ))) * x ^ 2)) *
          ((y ^ 2) ^ (j - i) * Real.exp (-(e * B / (2 * (ℏ : ℝ))) * y ^ 2))) := by
  have hZ : ‖(x : ℂ) + I * y‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hE : ‖((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)‖ ^ 2 =
      Real.exp (-(e * B / (2 * (ℏ : ℝ))) * x ^ 2) * Real.exp (-(e * B / (2 * (ℏ : ℝ))) * y ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [lowestLevelState, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm j 2, pow_mul, hZ,
    hE, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Square integrability.** Every symmetric-gauge lowest-level state lies in `L²(ℝ²)`. -/
theorem lowestLevelState_memLp (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) (j : ℕ) :
    MeasureTheory.MemLp (Function.uncurry (lowestLevelState e B j)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
  have hb : 0 < e * B / (2 * (ℏ : ℝ)) := by
    have := ℏ_pos; positivity
  have hCont : Continuous (Function.uncurry (lowestLevelState e B j)) :=
    (contDiff_lowestLevelState e B j).continuous
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable]
  have hEq : (fun p : ℝ × ℝ => ‖Function.uncurry (lowestLevelState e B j) p‖ ^ 2) =
      fun p => ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℕ) : ℝ) *
        (((p.1 ^ 2) ^ i * Real.exp (-(e * B / (2 * (ℏ : ℝ))) * p.1 ^ 2)) *
          ((p.2 ^ 2) ^ (j - i) * Real.exp (-(e * B / (2 * (ℏ : ℝ))) * p.2 ^ 2))) := by
    funext p
    exact norm_lowestLevelState_sq e B j p.1 p.2
  rw [hEq]
  refine MeasureTheory.integrable_finsetSum _ fun i _ => ?_
  exact ((integrable_sq_pow_mul_gaussian hb i).mul_prod
    (integrable_sq_pow_mul_gaussian hb (j - i))).const_mul _

/-- **Linear independence of the lowest-level functions.** The symmetric-gauge functions
`ψ_j`, `j ∈ ℕ`, are linearly independent over `ℂ`. This statement uses functions on the plane,
while `lowestLevelState_memLp` separately establishes square integrability for positive `e` and `B`. -/
theorem lowestLevelState_linearIndependent (e B : ℝ) :
    LinearIndependent ℂ (fun j : ℕ => lowestLevelState e B j) := by
  rw [linearIndependent_iff']
  intro s g hSum i hi
  set P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ j
  have hEval : ∀ z : ℂ, P.eval z = 0 := by
    intro z
    have h := congrFun (congrFun hSum z.re) z.im
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      lowestLevelState] at h
    have hz : (z.re : ℂ) + I * z.im = z := by
      rw [mul_comm]; exact Complex.re_add_im z
    rw [hz] at h
    have hG : ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (z.re ^ 2 + z.im ^ 2)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    have h' : (∑ j ∈ s, g j * z ^ j) *
        ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (z.re ^ 2 + z.im ^ 2)) : ℝ) : ℂ) = 0 := by
      rw [Finset.sum_mul, ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hSumZero := (mul_eq_zero.1 h').resolve_right hG
    simpa [P, Polynomial.eval_finsetSum] using hSumZero
  have hP : P = 0 := Polynomial.funext (by simpa using hEval)
  have hCoeff := congrArg (fun q : Polynomial ℂ => q.coeff i) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using hCoeff

/-- Adjacent levels in the formal Landau spectrum differ by one cyclotron quantum. -/
theorem landauLevel_spacing (m e B : ℝ) (n : ℕ) :
    landauLevel m e B (n + 1) - landauLevel m e B n = (ℏ : ℝ) * cyclotronFrequency m e B := by
  simp only [landauLevel]
  push_cast
  ring

end LowestLevel
