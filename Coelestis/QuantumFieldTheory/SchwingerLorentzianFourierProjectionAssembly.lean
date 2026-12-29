import Coelestis.QuantumFieldTheory.SchwingerLorentzianBoundaryAssembly
import Coelestis.QuantumFieldTheory.SchwingerDiracFourScattering
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier projection of the temporal-gauge Dirac differential operator

Use dimensionless torus coordinates with side lengths `ell i`.
The temporal gauge has zero scalar potential, and the third kinetic
momentum is shifted by `b * t`. The differential expression is
multiplied by the constant inverse coefficient of the time derivative.

A finite Fourier polynomial is an actual periodic spacetime field.
Differentiating its pullback to the coordinate cover gives the chiral
four-spinor Hamiltonian at each retained frequency. The finite
spectral projection uses the orthonormal torus characters.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Matrix MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

open Fermion Fermion.Dirac

abbrev SchwingerTorusFrequency := Fin 3 → ℤ

/-- Physical momentum in a rectangular periodic box, with normalized
Haar measure on the dimensionless torus. -/
noncomputable def schwingerTorusMomentum (ell : Fin 3 → ℝ)
    (n : SchwingerTorusFrequency) (i : Fin 3) : ℝ :=
  2 * Real.pi * (n i : ℝ) / ell i

/-- Each velocity matrix is the chiral representation of
`γ⁰ γⁱ`. -/
noncomputable def schwingerDiracVelocityMatrix (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0) * gamma (Sum.inr i))

/-- The temporal-gauge spacetime differential expression evaluated on
the coordinate cover of the torus. It takes the time derivative,
the three spatial derivatives, and the mass and gauge multipliers
of the underlying field. -/
noncomputable def schwingerDiracTorusResidual (ell : Fin 3 → ℝ) (b m : ℝ)
    (ψ : ℝ → (Fin 3 → ℝ) → Fin 4 → ℂ)
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  (fun j => deriv (fun s => ψ s x j) t) +
    I • ((schwingerDiracFourHamiltonian m 0 0 (b * t) *ᵥ ψ t x) +
      ∑ i : Fin 3, schwingerDiracVelocityMatrix i *ᵥ
        ((-I / (ell i : ℂ)) • (fun j => deriv (fun y => ψ t (Function.update x i y) j) (x i))))

/-- Actual Fourier synthesis on the spatial torus. Time is continuous
and the summation is over the retained spatial frequencies. -/
noncomputable def schwingerDiracTorusSynthesis (S : Finset SchwingerTorusFrequency)
    (a : SchwingerTorusFrequency → ℝ → Fin 4 → ℂ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : Fin 4 → ℂ :=
  ∑ n ∈ S, UnitAddTorus.mFourier n x • a n t

/-- The coefficients used in the switched assembly are precisely the
momenta of a box of transverse side `2π(n+1)` and longitudinal
side `L`. -/
theorem schwinger_switched_mesh_torus_momenta (L : ℝ) (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :
    let ell : Fin 3 → ℝ := ![2 * Real.pi * ((n : ℝ) + 1), 2 * Real.pi * ((n : ℝ) + 1), L]
    let ν : SchwingerTorusFrequency := ![j.1, j.2, k]
    (schwingerTorusMomentum ell ν 0, schwingerTorusMomentum ell ν 1) =
      schwingerTransverseCellPoint n j ∧
    schwingerTorusMomentum ell ν 2 = (2 * Real.pi / L) * (k : ℝ) := by
  dsimp only
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · apply Prod.ext <;>
      simp only [schwingerTorusMomentum, schwingerTransverseCellPoint, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] <;>
      field_simp [Real.pi_ne_zero, hn] <;> ring
  · simp [schwingerTorusMomentum, Matrix.cons_val_two, div_mul_eq_mul_div, mul_assoc]

private noncomputable def schwingerTorusWaveSlope (n : SchwingerTorusFrequency) (i : Fin 3) : ℂ :=
  2 * (Real.pi : ℂ) * I * (n i : ℂ)

/-- Differentiating a torus character along the lifted coordinate
gives its integer momentum multiplier. -/
theorem schwinger_torus_character_derivative (n : SchwingerTorusFrequency)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun y : ℝ => UnitAddTorus.mFourier n
      (fun i => (Function.update x j y i : UnitAddCircle)))
      ((2 * (Real.pi : ℂ) * I * (n j : ℂ)) * UnitAddTorus.mFourier n
        (fun i => (x i : UnitAddCircle))) (x j) := by
  let c := schwingerTorusWaveSlope n
  let phase (z : Fin 3 → ℝ) := ∑ i, c i * (z i : ℂ)
  have hExp (z : Fin 3 → ℝ) :
      UnitAddTorus.mFourier n (fun i => (z i : UnitAddCircle)) = Complex.exp (phase z) := by
    simp [UnitAddTorus.mFourier, AddCircle.fourier_coe_apply, Complex.exp_sum,
      phase, c, schwingerTorusWaveSlope]
  have hCoord (i : Fin 3) :
      HasDerivAt (fun y : ℝ => c i * (Function.update x j y i : ℂ))
        (if i = j then c i else 0) (x j) := by
    by_cases hij : i = j
    · subst i
      have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 (x j) := Complex.ofRealCLM.hasDerivAt
      simpa [Function.update_self] using h.const_mul (c j)
    · simpa [Function.update_of_ne hij, hij] using
        hasDerivAt_const (x j) (c i * (x i : ℂ))
  have hd : HasDerivAt (fun y : ℝ => phase (Function.update x j y)) (c j) (x j) := by
    simpa [phase] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hCoord i)
  simpa [hExp, Function.update_eq_self, c, schwingerTorusWaveSlope, mul_comm] using hd.cexp

private theorem schwinger_dirac_four_velocity_expansion (m a c d q : ℝ) :
    schwingerDiracFourHamiltonian m a c (d + q) =
      schwingerDiracFourHamiltonian m 0 0 q +
        ∑ i : Fin 3, (![a, c, d] i : ℂ) • schwingerDiracVelocityMatrix i := by
  unfold schwingerDiracFourHamiltonian schwingerDiracVelocityMatrix
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_add,
    Complex.ofReal_zero, zero_smul, add_zero, add_smul, mul_add, mul_smul_comm, map_add, map_smul]
  abel

private theorem schwinger_fourier_spatial_finite_sum {ι : Type*} (S : Finset ι)
    (W : ι → ℂ) (a : ι → Fin 4 → ℂ) (K : ι → Fin 3 → ℂ)
    (H₀ : Matrix (Fin 4) (Fin 4) ℂ) (V : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (H : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (hH : ∀ n, H n = H₀ + ∑ i : Fin 3, K n i • V i) :
    H₀ *ᵥ (∑ n ∈ S, W n • a n) +
      (∑ i : Fin 3, V i *ᵥ (∑ n ∈ S, W n • (K n i • a n))) =
      ∑ n ∈ S, W n • (H n *ᵥ a n) := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.smul_sum, ← smul_add, hH n, Matrix.add_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

set_option maxHeartbeats 400000 in
/-- On a finite Fourier polynomial the actual spacetime differential
expression preserves the spatial cutoff and acts on each coefficient
by the concrete chiral Dirac Hamiltonian. -/
theorem schwinger_dirac_torus_residual_fourier
    (ell : Fin 3 → ℝ) (hEll : ∀ i, 0 < ell i) (b m : ℝ)
    (S : Finset SchwingerTorusFrequency) (a : SchwingerTorusFrequency → ℝ → Fin 4 → ℂ)
    (ha : ∀ n ∈ S, ∀ t j, DifferentiableAt ℝ (fun s => a n s j) t)
    (t : ℝ) (x : Fin 3 → ℝ) :
    schwingerDiracTorusResidual ell b m
      (fun s y => schwingerDiracTorusSynthesis S a s (fun i => (y i : UnitAddCircle))) t x =
    schwingerDiracTorusSynthesis S (fun n s =>
      (fun j => deriv (fun q => a n q j) s) + I •
        (schwingerDiracFourHamiltonian m (schwingerTorusMomentum ell n 0)
          (schwingerTorusMomentum ell n 1) (schwingerTorusMomentum ell n 2 + b * s) *ᵥ a n s))
      t (fun i => (x i : UnitAddCircle)) := by
  let W (n : SchwingerTorusFrequency) :=
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle))
  let K (n : SchwingerTorusFrequency) := schwingerTorusMomentum ell n
  have hTime (j : Fin 4) :
      deriv (fun s => schwingerDiracTorusSynthesis S a s (fun i => (x i : UnitAddCircle)) j) t =
        ∑ n ∈ S, W n * deriv (fun s => a n s j) t := by
    have h := HasDerivAt.fun_sum (u := S)
      (fun n hn => ((ha n hn t j).hasDerivAt).const_mul (W n))
    simpa [schwingerDiracTorusSynthesis, W, Finset.sum_apply] using h.deriv
  have hSpace (i : Fin 3) (j : Fin 4) :
      deriv (fun y => schwingerDiracTorusSynthesis S a t
        (fun l => (Function.update x i y l : UnitAddCircle)) j) (x i) =
        ∑ n ∈ S, (schwingerTorusWaveSlope n i * W n) * a n t j := by
    have h := HasDerivAt.fun_sum (u := S)
      (fun n _ => (schwinger_torus_character_derivative n x i).mul_const (a n t j))
    simpa [schwingerDiracTorusSynthesis, W, Finset.sum_apply, schwingerTorusWaveSlope] using h.deriv
  have hMomentum (n : SchwingerTorusFrequency) (i : Fin 3) :
      (-I / (ell i : ℂ)) * schwingerTorusWaveSlope n i = (K n i : ℂ) := by
    have he : (ell i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hEll i).ne'
    simp only [K, schwingerTorusMomentum, schwingerTorusWaveSlope, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    calc
      _ = (-I * I) * (2 * (Real.pi : ℂ) * (n i : ℂ)) / (ell i : ℂ) := by ring
      _ = _ := by rw [neg_mul, I_mul_I, neg_neg, one_mul]
  have hPart (i : Fin 3) :
      (-I / (ell i : ℂ)) • (fun j => deriv (fun y => schwingerDiracTorusSynthesis S a t
        (fun l => (Function.update x i y l : UnitAddCircle)) j) (x i)) =
        ∑ n ∈ S, W n • ((K n i : ℂ) • a n t) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, hSpace, Finset.mul_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro n _
    rw [← mul_assoc, ← mul_assoc, hMomentum]
    ring
  have hMat (n : SchwingerTorusFrequency) :
      schwingerDiracFourHamiltonian m (K n 0) (K n 1) (K n 2 + b * t) =
        schwingerDiracFourHamiltonian m 0 0 (b * t) +
          ∑ i : Fin 3, (K n i : ℂ) • schwingerDiracVelocityMatrix i := by
    have he (i : Fin 3) : (![K n 0, K n 1, K n 2] : Fin 3 → ℝ) i = K n i := by
      fin_cases i <;> rfl
    simpa only [he] using schwinger_dirac_four_velocity_expansion m (K n 0) (K n 1) (K n 2) (b * t)
  have hDt :
      (fun j => deriv (fun s => schwingerDiracTorusSynthesis S a s
        (fun i => (x i : UnitAddCircle)) j) t) =
        ∑ n ∈ S, W n • (fun j => deriv (fun s => a n s j) t) := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hTime j
  let H₀ := schwingerDiracFourHamiltonian m 0 0 (b * t)
  let H (n : SchwingerTorusFrequency) := schwingerDiracFourHamiltonian m
    (K n 0) (K n 1) (K n 2 + b * t)
  have hSpatial :
      H₀ *ᵥ (∑ n ∈ S, W n • a n t) +
        (∑ i : Fin 3, schwingerDiracVelocityMatrix i *ᵥ
          (∑ n ∈ S, W n • ((K n i : ℂ) • a n t))) =
        ∑ n ∈ S, W n • (H n *ᵥ a n t) :=
    schwinger_fourier_spatial_finite_sum S W (fun n => a n t) (fun n i => (K n i : ℂ))
      H₀ schwingerDiracVelocityMatrix H hMat
  have hCols :
      (∑ i : Fin 3, schwingerDiracVelocityMatrix i *ᵥ ((-I / (ell i : ℂ)) •
        (fun j => deriv (fun y => schwingerDiracTorusSynthesis S a t
          (fun l => (Function.update x i y l : UnitAddCircle)) j) (x i)))) =
      ∑ i : Fin 3, schwingerDiracVelocityMatrix i *ᵥ
        (∑ n ∈ S, W n • ((K n i : ℂ) • a n t)) := by
    exact Finset.sum_congr rfl (fun i _ =>
      congrArg (fun v => schwingerDiracVelocityMatrix i *ᵥ v) (hPart i))
  have hSynthesis : schwingerDiracTorusSynthesis S a t
      (fun i => (x i : UnitAddCircle)) = ∑ n ∈ S, W n • a n t := rfl
  have hSpatialPhysical :
      H₀ *ᵥ schwingerDiracTorusSynthesis S a t (fun i => (x i : UnitAddCircle)) +
      (∑ i : Fin 3, schwingerDiracVelocityMatrix i *ᵥ ((-I / (ell i : ℂ)) •
        (fun j => deriv (fun y => schwingerDiracTorusSynthesis S a t
          (fun l => (Function.update x i y l : UnitAddCircle)) j) (x i)))) =
      ∑ n ∈ S, W n • (H n *ᵥ a n t) := by
    rw [hCols, hSynthesis, hSpatial]
  unfold schwingerDiracTorusResidual
  rw [hDt, hSpatialPhysical, Finset.smul_sum, ← Finset.sum_add_distrib]
  unfold schwingerDiracTorusSynthesis
  apply Finset.sum_congr rfl
  intro n _
  change _ = W n • ((fun j => deriv (fun q => a n q j) t) + I • (H n *ᵥ a n t))
  rw [smul_add, smul_comm I (W n)]

section NormalizedTorusFourier

-- The Fourier coefficients and L² basis use the normalized circle Haar measure.
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem schwinger_torus_character_inner (n m : SchwingerTorusFrequency) :
    (∫ x : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourier m x) =
      if n = m then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 3))) n m
  have hInner : ⟪UnitAddTorus.mFourierLp 2 n, UnitAddTorus.mFourierLp 2 m⟫_ℂ =
      ∫ x : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourier m x := by
    simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg, mul_comm]
  exact hInner.symm.trans h

private theorem schwinger_sum_selected_coefficient {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (n : ι) (a : ι → ℂ) :
    (∑ m ∈ s, if n = m then a m else 0) = if n ∈ s then a n else 0 := by
  exact Finset.sum_ite_eq s n a

private theorem schwinger_torus_coefficient_from_integrand
    (n : SchwingerTorusFrequency) (f g : UnitAddTorus (Fin 3) → ℂ)
    (h : (fun x => UnitAddTorus.mFourier (-n) x • f x) = g) :
    UnitAddTorus.mFourierCoeff f n = ∫ x, g x ∂(volume : Measure (UnitAddTorus (Fin 3))) := by
  rw [UnitAddTorus.mFourierCoeff, h]

set_option maxHeartbeats 400000 in
/-- Fourier projection of a finite periodic spacetime polynomial
recovers the retained amplitudes and vanishes off the cutoff. -/
theorem schwinger_dirac_torus_synthesis_coefficient
    (S : Finset SchwingerTorusFrequency) (a : SchwingerTorusFrequency → ℝ → Fin 4 → ℂ)
    (t : ℝ) (j : Fin 4) (n : SchwingerTorusFrequency) :
    UnitAddTorus.mFourierCoeff (fun x => schwingerDiracTorusSynthesis S a t x j) n =
      if n ∈ S then a n t j else 0 := by
  classical
  have hChar (m : SchwingerTorusFrequency) :
      (∫ x : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourier m x) =
        if n = m then (1 : ℂ) else 0 :=
    schwinger_torus_character_inner n m
  have hInt (m : SchwingerTorusFrequency) :
      Integrable (fun x : UnitAddTorus (Fin 3) =>
        (UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourier m x) * a m t j) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact HasCompactSupport.of_compactSpace _
  let g (m : SchwingerTorusFrequency) (x : UnitAddTorus (Fin 3)) :=
    (UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourier m x) * a m t j
  have hCoeff : UnitAddTorus.mFourierCoeff (fun x => schwingerDiracTorusSynthesis S a t x j) n =
      ∫ x, ∑ m ∈ S, g m x := by
    have hFunction : (fun x : UnitAddTorus (Fin 3) =>
        UnitAddTorus.mFourier (-n) x • schwingerDiracTorusSynthesis S a t x j) =
        fun x => ∑ m ∈ S, g m x := by
      funext x
      simp only [schwingerDiracTorusSynthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, g, mul_assoc]
    exact schwinger_torus_coefficient_from_integrand n
      (fun x => schwingerDiracTorusSynthesis S a t x j) (fun x => ∑ m ∈ S, g m x) hFunction
  have hSummand (m : SchwingerTorusFrequency) :
      (∫ x, g m x) = if n = m then a m t j else 0 := by
    unfold g
    rw [integral_mul_const, hChar, ite_mul, one_mul, zero_mul]
  calc
    _ = ∫ x, ∑ m ∈ S, g m x := hCoeff
    _ = ∑ m ∈ S, ∫ x, g m x :=
      integral_finsetSum (μ := (volume : Measure (UnitAddTorus (Fin 3)))) S (fun m _ => hInt m)
    _ = ∑ m ∈ S, if n = m then a m t j else 0 :=
      Finset.sum_congr rfl (fun m _ => hSummand m)
    _ = _ := schwinger_sum_selected_coefficient S n (fun m => a m t j)

end NormalizedTorusFourier

/-- Consecutive coordinates of the orthonormal spin basis contain
the two equivalent Dirac channels. -/
def schwingerDiracJoinSpin (x y : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![x 0, x 1, y 0, y 1]

/-- The chiral differential equation with a source is intertwined
by the same constant spin unitary as the Hamiltonian. -/
theorem schwinger_dirac_four_forced_spin_synthesis
    (b k m px py : ℝ) (U : Matrix (Fin 4) (Fin 4) ℂ)
    (hRight : U * Uᴴ = 1)
    (hConj : ∀ p : ℝ, Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)))
    (f g F G : C(ℝ, ℂ)) (x y X Y : ℝ → ℂ)
    (hx : IsSchwingerForcedDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) f g x y)
    (hX : IsSchwingerForcedDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) F G X Y)
    (t : ℝ) (j : Fin 4) :
    let ψ := fun s => U *ᵥ schwingerDiracJoinSpin ![x s, y s] ![X s, Y s]
    let source := U *ᵥ schwingerDiracJoinSpin ![f t, g t] ![F t, G t]
    HasDerivAt (fun s => ψ s j)
      (-I * (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t) j + source j) t := by
  dsimp only
  let p := k + b * t
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  let H := schwingerDiracFourHamiltonian m px py p
  let S := schwingerDiracSpinDirectSum p M
  let q := fun s => schwingerDiracJoinSpin ![x s, y s] ![X s, Y s]
  let e := schwingerDiracJoinSpin ![f t, g t] ![F t, G t]
  have hInt : H * U = U * S := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => U * A) (hConj p)
    simpa only [H, S, M, ← Matrix.mul_assoc, hRight, Matrix.one_mul] using h
  have hD (i : Fin 4) : HasDerivAt (fun s => q s i) (-I * (S *ᵥ q t) i + e i) t := by
    fin_cases i
    · simpa [q, e, S, p, M, schwingerDiracJoinSpin, schwingerDiracSpinDirectSum, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] using (hx t).1
    · refine (hx t).2.congr_deriv ?_
      simp [q, e, S, p, M, schwingerDiracJoinSpin, schwingerDiracSpinDirectSum, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
    · simpa [q, e, S, p, M, schwingerDiracJoinSpin, schwingerDiracSpinDirectSum, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] using (hX t).1
    · refine (hX t).2.congr_deriv ?_
      simp [q, e, S, p, M, schwingerDiracJoinSpin, schwingerDiracSpinDirectSum, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hD i).const_mul (U j i))
  refine h.congr_deriv ?_
  change (∑ i : Fin 4, U j i * (-I * (S *ᵥ q t) i + e i)) =
    -I * (H *ᵥ (U *ᵥ q t)) j + (U *ᵥ e) j
  rw [Matrix.mulVec_mulVec, hInt, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The physical boundary rows of the four-spinor are the two
incoming positive and outgoing negative spectral coordinates,
evaluated after the unitary spin-frame transform. This result lifts
the actual mixed Green differential inverse into the chiral frame. -/
theorem schwinger_dirac_four_mixed_green
    (b k m px py T : ℝ) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hM : 0 < Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2))
    (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hPrep : schwingerPositiveEnergyWeight k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2))
      (u 0) (v 0) = 0)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hRight : U * Uᴴ = 1) (hLeft : Uᴴ * U = 1)
    (hConj : ∀ p : ℝ, Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)))
    (f g F G : C(ℝ, ℂ)) :
    let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
    let p := k + b * T
    let x := schwingerDiracCauchyGreen u v
      (schwingerDiracBoundaryPullback p M T u v ((f, g), (0, 0)))
    let X := schwingerDiracCauchyGreen u v
      (schwingerDiracBoundaryPullback p M T u v ((F, G), (0, 0)))
    let ψ (t : ℝ) := U *ᵥ schwingerDiracJoinSpin ![(x t).1, (x t).2] ![(X t).1, (X t).2]
    (∀ t j, HasDerivAt (fun s => ψ s j)
      (-I * (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t) j +
        (U *ᵥ schwingerDiracJoinSpin ![f t, g t] ![F t, G t]) j) t) ∧
    let w (t : ℝ) := Uᴴ *ᵥ ψ t
    (schwingerDiracFrameCoordinates (u 0) (v 0) (w 0 0) (w 0 1)).2 = 0 ∧
    (schwingerDiracFrameCoordinates (u 0) (v 0) (w 0 2) (w 0 3)).2 = 0 ∧
    schwingerNegativeBandAmplitude p M (w T 0) (w T 1) = 0 ∧
    schwingerNegativeBandAmplitude p M (w T 2) (w T 3) = 0 := by
  dsimp only
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  let p := k + b * T
  have hInv := schwinger_fixed_upper_row_nonzero b k M T p hb hM hT le_rfl u v hMode hNorm hPrep
  obtain ⟨hx, hx₀, hxT, _⟩ :=
    schwinger_dirac_mixed_green b k M T u v hMode hNorm hInv ((f, g), (0, 0))
  obtain ⟨hX, hX₀, hXT, _⟩ :=
    schwinger_dirac_mixed_green b k M T u v hMode hNorm hInv ((F, G), (0, 0))
  refine ⟨fun t j => schwinger_dirac_four_forced_spin_synthesis b k m px py U hRight hConj
    f g F G _ _ _ _ hx hX t j, ?_⟩
  simp only [Matrix.mulVec_mulVec, hLeft, Matrix.one_mulVec, schwingerDiracJoinSpin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  exact ⟨hx₀, hX₀, hxT, hXT⟩

/-- Select one pair of coordinates after rotating back to the
two-channel spin frame. -/
def schwingerDiracPickSpin (s : Fin 2) (v : Fin 4 → ℂ) : Fin 2 → ℂ :=
  if s = 0 then ![v 0, v 1] else ![v 2, v 3]

/-- Inject one of the two spin channels into the four-spin frame. -/
def schwingerDiracInjectSpin (s : Fin 2) (v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  if s = 0 then schwingerDiracJoinSpin v 0 else schwingerDiracJoinSpin 0 v

/-- A Fourier character times the actual Cauchy response to one
negative-band spin input. The incoming amplitude is chosen as a
normalized prepared Dirac mode in that channel. -/
noncomputable def schwingerDiracProjectedCauchyResponse (n : SchwingerTorusFrequency)
    (c : Fin 2) (U : Matrix (Fin 4) (Fin 4) ℂ) (u v : ℝ → ℂ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : Fin 4 → ℂ :=
  UnitAddTorus.mFourier n x • (U *ᵥ schwingerDiracInjectSpin c ![u t, v t])

/-- Each column used in the projected boundary determinant solves
the homogeneous spacetime Dirac equation on the torus. -/
theorem schwinger_dirac_projected_cauchy_response_solves
    (ell : Fin 3 → ℝ) (hEll : ∀ i, 0 < ell i) (b m : ℝ)
    (n : SchwingerTorusFrequency) (c : Fin 2)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hRight : U * Uᴴ = 1)
    (hConj : ∀ p : ℝ,
      Uᴴ * schwingerDiracFourHamiltonian m (schwingerTorusMomentum ell n 0)
        (schwingerTorusMomentum ell n 1) p * U =
        schwingerDiracSpinDirectSum p
          (Real.sqrt (m ^ 2 + schwingerTorusMomentum ell n 0 ^ 2 +
            schwingerTorusMomentum ell n 1 ^ 2)))
    (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b (schwingerTorusMomentum ell n 2)
      (Real.sqrt (m ^ 2 + schwingerTorusMomentum ell n 0 ^ 2 +
        schwingerTorusMomentum ell n 1 ^ 2)) u v)
    (t : ℝ) (x : Fin 3 → ℝ) :
    schwingerDiracTorusResidual ell b m
      (fun s y => schwingerDiracProjectedCauchyResponse n c U u v s
        (fun i => (y i : UnitAddCircle))) t x = 0 := by
  let K := schwingerTorusMomentum ell n
  let M := Real.sqrt (m ^ 2 + K 0 ^ 2 + K 1 ^ 2)
  let a (s : ℝ) := U *ᵥ schwingerDiracInjectSpin c ![u s, v s]
  have hForced : IsSchwingerForcedDiracMode b (K 2) M 0 0 u v := by
    intro s
    simpa only [ContinuousMap.zero_apply, add_zero] using hMode s
  have hZero : IsSchwingerForcedDiracMode b (K 2) M 0 0 (fun _ => 0) (fun _ => 0) := by
    intro s
    simp only [mul_zero, add_zero, sub_zero, ContinuousMap.zero_apply]
    exact ⟨hasDerivAt_const s 0, hasDerivAt_const s 0⟩
  have hZeroVec : (![0, 0, 0, 0] : Fin 4 → ℂ) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hA : IsSchwingerDiracFourMode b (K 2) m (K 0) (K 1) a := by
    intro s j
    fin_cases c
    · simpa [a, schwingerDiracInjectSpin, schwingerDiracJoinSpin, hZeroVec] using
        schwinger_dirac_four_forced_spin_synthesis b (K 2) m (K 0) (K 1)
          U hRight hConj 0 0 0 0 u v (fun _ => 0) (fun _ => 0) hForced hZero s j
    · simpa [a, schwingerDiracInjectSpin, schwingerDiracJoinSpin, hZeroVec] using
        schwinger_dirac_four_forced_spin_synthesis b (K 2) m (K 0) (K 1)
          U hRight hConj 0 0 0 0 (fun _ => 0) (fun _ => 0) u v hZero hForced s j
  have h := schwinger_dirac_torus_residual_fourier ell hEll b m {n} (fun _ => a)
    (fun ν _ s j => (hA s j).differentiableAt) t x
  have hZeroResidual :
      (fun j => deriv (fun s => a s j) t) +
        I • (schwingerDiracFourHamiltonian m (K 0) (K 1) (K 2 + b * t) *ᵥ a t) = 0 := by
    funext j
    rw [Pi.add_apply, (hA t j).deriv, Pi.smul_apply, smul_eq_mul, neg_mul, neg_add_cancel] <;> rfl
  simp only [schwingerDiracTorusSynthesis, Finset.sum_singleton] at h
  change schwingerDiracTorusResidual ell b m
    (fun s y => schwingerDiracProjectedCauchyResponse n c U u v s
      (fun i => (y i : UnitAddCircle))) t x =
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) •
      ((fun j => deriv (fun s => a s j) t) +
        I • (schwingerDiracFourHamiltonian m (K 0) (K 1) (K 2 + b * t) *ᵥ a t)) at h
  simpa only [hZeroResidual, smul_zero] using h

/-- The negative outgoing boundary row is evaluated on the physical
Fourier projection of the Cauchy responses, in the chiral frame.
Its determinant is the finite-rank boundary determinant of the
projected mixed problem. -/
noncomputable def schwingerDiracProjectedBoundaryMatrix
    (S : Finset SchwingerTorusFrequency) (T : ℝ)
    (p M : ↥(S : Set SchwingerTorusFrequency) → ℝ)
    (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
    (u v : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℂ) :
    Matrix (↥(S : Set SchwingerTorusFrequency) × Fin 2)
      (↥(S : Set SchwingerTorusFrequency) × Fin 2) ℂ :=
  fun i j =>
    let ψ := schwingerDiracProjectedCauchyResponse j.1.val j.2 (U j.1) (u j.1) (v j.1)
    let a (s : Fin 4) := UnitAddTorus.mFourierCoeff (fun x => ψ T x s) i.1.val
    let x := schwingerDiracPickSpin i.2 ((U i.1)ᴴ *ᵥ a)
    schwingerNegativeBandAmplitude (p i.1) (M i.1) (x 0) (x 1)

/-- Fourier orthogonality and the unitary spin frame diagonalize the
negative outgoing row map of the projected Cauchy evolution. -/
theorem schwinger_dirac_projected_boundary_matrix_diagonal
    (S : Finset SchwingerTorusFrequency) (T : ℝ)
    (p M : ↥(S : Set SchwingerTorusFrequency) → ℝ)
    (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (u v : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℂ) :
    schwingerDiracProjectedBoundaryMatrix S T p M U u v =
      Matrix.diagonal (fun i : ↥(S : Set SchwingerTorusFrequency) × Fin 2 =>
        schwingerNegativeBandAmplitude (p i.1) (M i.1) (u i.1 T) (v i.1 T)) := by
  classical
  have hCoef (i j : ↥(S : Set SchwingerTorusFrequency) × Fin 2) (s : Fin 4) :
      UnitAddTorus.mFourierCoeff
        (fun x => schwingerDiracProjectedCauchyResponse j.1.val j.2 (U j.1) (u j.1) (v j.1) T x s)
        i.1.val =
        if i.1.val = j.1.val then
          (U j.1 *ᵥ schwingerDiracInjectSpin j.2 ![u j.1 T, v j.1 T]) s else 0 := by
    simpa [schwingerDiracTorusSynthesis, schwingerDiracProjectedCauchyResponse] using
      schwinger_dirac_torus_synthesis_coefficient {j.1.val}
        (fun _ t => U j.1 *ᵥ schwingerDiracInjectSpin j.2 ![u j.1 t, v j.1 t]) T s i.1.val
  ext i j
  unfold schwingerDiracProjectedBoundaryMatrix
  simp only [hCoef]
  rcases i with ⟨i, c⟩
  rcases j with ⟨j, d⟩
  by_cases hij : i = j
  · subst j
    have hApply (w : Fin 4 → ℂ) : (U i)ᴴ *ᵥ (U i *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, hU i, Matrix.one_mulVec]
    simp only [if_pos rfl, hApply]
    fin_cases c <;> fin_cases d <;>
      simp [Matrix.diagonal_apply, schwingerDiracPickSpin, schwingerDiracInjectSpin,
        schwingerDiracJoinSpin, Matrix.cons_val_two, Matrix.cons_val_three,
        schwingerNegativeBandAmplitude, hU i]
  · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hZero : (U i)ᴴ *ᵥ (fun _ : Fin 4 => (0 : ℂ)) = 0 := Matrix.mulVec_zero _
    simp only [if_neg hval, hZero]
    fin_cases c <;> simp [hij, Matrix.diagonal_apply, schwingerDiracPickSpin,
      schwingerNegativeBandAmplitude, Pi.zero_apply]

/-- Vacuum-relative determinant of the finite projected boundary map.
The reference is invertible when all its one-channel coefficients
are nonzero. The entire mode product is derived from the matrix
determinant after Fourier projection. -/
theorem schwinger_dirac_projected_boundary_relative_factorization
    (S : Finset SchwingerTorusFrequency) (T : ℝ)
    (p pVac M : ↥(S : Set SchwingerTorusFrequency) → ℝ)
    (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (u v uVac vVac : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℂ)
    (hVac : ∀ i, schwingerNegativeBandAmplitude (pVac i) (M i) (uVac i T) (vVac i T) ≠ 0) :
    (schwingerDiracProjectedBoundaryMatrix S T pVac M U uVac vVac).det ≠ 0 ∧
    (schwingerDiracProjectedBoundaryMatrix S T p M U u v).det /
      (schwingerDiracProjectedBoundaryMatrix S T pVac M U uVac vVac).det =
        ∏ i : ↥(S : Set SchwingerTorusFrequency) × Fin 2,
          schwingerDiracBoundaryRatioDet (p i.1) (pVac i.1) (M i.1) T
            (u i.1) (v i.1) (uVac i.1) (vVac i.1) := by
  classical
  rw [schwinger_dirac_projected_boundary_matrix_diagonal S T p M U hU u v,
    schwinger_dirac_projected_boundary_matrix_diagonal S T pVac M U hU uVac vVac]
  simp only [Matrix.det_diagonal]
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => hVac i.1), ?_⟩
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (schwinger_dirac_boundary_ratio_det _ _ _ _ _ _ _ _ (hVac i.1)).symm

/-- For a rectangular Fourier projection, choose the actual two-spin
blocks of the chiral Dirac operator. The normalized determinant of
the projected boundary problem then factors into the per-channel
bulk regularized determinants with the vacuum boundary correction.
Each time operator is a genuine Hilbert–Schmidt Green perturbation. -/
theorem schwinger_dirac_projected_bulk_factorization
    (ell : Fin 3 → ℝ) (b m T : ℝ) (hb : 0 < b) (hm : 0 < m) (hT : 0 < T)
    (S : Finset SchwingerTorusFrequency) :
    let K := schwingerTorusMomentum ell
    let p := fun i : ↥(S : Set SchwingerTorusFrequency) => K i.val 2
    let pOut := fun i : ↥(S : Set SchwingerTorusFrequency) => p i + b * T
    let M := fun i : ↥(S : Set SchwingerTorusFrequency) =>
      Real.sqrt (m ^ 2 + K i.val 0 ^ 2 + K i.val 1 ^ 2)
    ∃ (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
      (u v : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℝ → ℂ)
      (N : ↥(S : Set SchwingerTorusFrequency) → ℕ)
      (A : ↥(S : Set SchwingerTorusFrequency) → ℕ → SchwingerDiracTimeOperator T)
      (hSquare : ∀ i j, (A i j * A i j).IsTraceClass),
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1 ∧ ∀ q : ℝ,
        (U i)ᴴ * schwingerDiracFourHamiltonian m (K i.val 0) (K i.val 1) q * U i =
          schwingerDiracSpinDirectSum q (M i)) ∧
      (∀ i z, IsSchwingerDiracMode z (p i) (M i) (u i z) (v i z) ∧
        (∀ t, Complex.normSq (u i z t) + Complex.normSq (v i z t) = 1) ∧
        u i z 0 = u i 0 0 ∧ v i z 0 = v i 0 0 ∧
        schwingerPositiveEnergyWeight (p i) (M i) (u i z 0) (v i z 0) = 0) ∧
      (∀ i, let w := fun j : ℕ => (j : ℝ) * b / (N i)
        0 < N i ∧ ∀ j < N i, (A i j).IsHilbertSchmidt ∧
          IsSchwingerFixedRowBulkBase (pOut i) (M i) T (u i (w j)) (v i (w j)) (A i j) ∧
          0 < w (j + 1) - w j ∧ w (j + 1) - w j < 1 / (1 + ‖A i j‖)) ∧
      let Out := schwingerDiracProjectedBoundaryMatrix S T pOut M U (fun i => u i b) (fun i => v i b)
      let Vac := schwingerDiracProjectedBoundaryMatrix S T p M U (fun i => u i 0) (fun i => v i 0)
      Vac.det ≠ 0 ∧ Out.det / Vac.det =
        ∏ i : ↥(S : Set SchwingerTorusFrequency) × Fin 2,
          let w := fun j : ℕ => (j : ℝ) * b / (N i.1)
          schwingerFixedRowBulkProduct (pOut i.1) (M i.1) T
            (u i.1) (v i.1) (N i.1) w (A i.1) (hSquare i.1) *
          schwingerDiracBoundaryRatioDet (pOut i.1) (p i.1) (M i.1) T
            (u i.1 0) (v i.1 0) (u i.1 0) (v i.1 0) := by
  classical
  let K := schwingerTorusMomentum ell
  let p (i : ↥(S : Set SchwingerTorusFrequency)) := K i.val 2
  let pOut (i : ↥(S : Set SchwingerTorusFrequency)) := p i + b * T
  let M (i : ↥(S : Set SchwingerTorusFrequency)) :=
    Real.sqrt (m ^ 2 + K i.val 0 ^ 2 + K i.val 1 ^ 2)
  have hM (i : ↥(S : Set SchwingerTorusFrequency)) : 0 < M i := by dsimp only [M]; positivity
  have hSpin (i : ↥(S : Set SchwingerTorusFrequency)) :=
    schwinger_dirac_two_equivalent_spin_blocks m (K i.val 0) (K i.val 1)
  choose U hU using hSpin
  have hFamily (i : ↥(S : Set SchwingerTorusFrequency)) :=
    schwinger_prepared_dirac_parameter_family 0 (p i) (M i) (hM i)
  choose u v hMode hNorm hInit hPrep using hFamily
  have hMode' (i : ↥(S : Set SchwingerTorusFrequency)) (z : ℝ) :
      IsSchwingerDiracMode z (p i) (M i) (u i z) (v i z) := by
    simpa only [zero_add] using hMode i z
  have hProducts (i : ↥(S : Set SchwingerTorusFrequency)) :=
    schwinger_prepared_bulk_vacuum_product (p i) (M i) T b (hM i) hT hb
      (u i) (v i) (hMode' i) (hNorm i) (hInit i) (hPrep i)
  choose N A hSquare hProduct using hProducts
  have hVac (i : ↥(S : Set SchwingerTorusFrequency)) :
      schwingerNegativeBandAmplitude (p i) (M i) (u i 0 T) (v i 0 T) ≠ 0 :=
    schwinger_fixed_upper_row_nonzero 0 (p i) (M i) T (p i) le_rfl (hM i) hT.le
      (by simp) (u i 0) (v i 0) (hMode' i 0) (hNorm i 0) (hPrep i 0)
  obtain ⟨hInv, hRatio⟩ := schwinger_dirac_projected_boundary_relative_factorization S T
    pOut p M U (fun i => (hU i).1) (fun i => u i b) (fun i => v i b)
    (fun i => u i 0) (fun i => v i 0) hVac
  refine ⟨U, u, v, N, A, hSquare, hU, ?_, ?_, hInv, ?_⟩
  · exact fun i z => ⟨hMode' i z, hNorm i z, (hInit i z).1, (hInit i z).2, hPrep i z⟩
  · exact fun i => ⟨(hProduct i).1, (hProduct i).2.1⟩
  · rw [hRatio]
    apply Finset.prod_congr rfl
    intro i _
    exact (hProduct i.1).2.2.symm

/-- Explicit coordinate equivalence between switched mesh indices
and the characters of the three-dimensional torus. -/
def schwingerDiracMeshFrequency : ((ℤ × ℤ) × ℤ) ≃ SchwingerTorusFrequency where
  toFun i := ![i.1.1, i.1.2, i.2]
  invFun ν := ((ν 0, ν 1), ν 2)
  left_inv i := by rcases i with ⟨⟨a, b⟩, c⟩; rfl
  right_inv ν := by funext i; fin_cases i <;> rfl

/-- The vacuum-relative determinant of the physical mesh realized
as a projection of the periodic spacetime Dirac operator. -/
noncomputable def schwingerProjectedSwitchedDet (b m L T : ℝ) (n : ℕ)
    (bins : Finset ((ℤ × ℤ) × ℤ))
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℂ :=
  let S := bins.map schwingerDiracMeshFrequency.toEmbedding
  let e := Finset.equivMap schwingerDiracMeshFrequency.toEmbedding bins
  let i := fun ν : ↥(S : Set SchwingerTorusFrequency) => (e.symm ν).val
  let M := fun ν =>
    let x := schwingerTransverseCellPoint n (i ν).1
    Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
  let p := fun ν => (2 * Real.pi / L) * ((i ν).2 : ℝ)
  let W := fun ν => U (i ν).1 (i ν).2
  (schwingerDiracProjectedBoundaryMatrix S T (fun ν => p ν + b * T) M W
      (fun ν => u (i ν).1 (i ν).2) (fun ν => v (i ν).1 (i ν).2)).det /
    (schwingerDiracProjectedBoundaryMatrix S T p M W
      (fun ν => uVac (i ν).1 (i ν).2) (fun ν => vVac (i ν).1 (i ν).2)).det

/-- Reindexing the physical mesh by the actual torus characters
does not change the finite determinant. -/
theorem schwinger_projected_switched_det_eq
    (b m L T : ℝ) (n : ℕ) (bins : Finset ((ℤ × ℤ) × ℤ))
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ j k, (U j k)ᴴ * U j k = 1)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j =>
      let x := schwingerTransverseCellPoint n j
      Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    let α := fun i : (ℤ × ℤ) × ℤ =>
      schwingerDiracBoundaryRatioDet (p i.2 + b * T) (p i.2) (M i.1) T
        (u i.1 i.2) (v i.1 i.2) (uVac i.1 i.2) (vVac i.1 i.2)
    (∀ j k, schwingerNegativeBandAmplitude (p k) (M j) (uVac j k T) (vVac j k T) ≠ 0) →
    schwingerProjectedSwitchedDet b m L T n bins U u v uVac vVac =
      (schwingerTwoSpinOverlap bins α).det := by
  dsimp only
  intro hVac
  classical
  let S := bins.map schwingerDiracMeshFrequency.toEmbedding
  let e := Finset.equivMap schwingerDiracMeshFrequency.toEmbedding bins
  let i := fun ν : ↥(S : Set SchwingerTorusFrequency) => (e.symm ν).val
  let M := fun ν =>
    let x := schwingerTransverseCellPoint n (i ν).1
    Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
  let p := fun ν => (2 * Real.pi / L) * ((i ν).2 : ℝ)
  let W := fun ν => U (i ν).1 (i ν).2
  have h := (schwinger_dirac_projected_boundary_relative_factorization S T
    (fun ν => p ν + b * T) p M W (fun ν => hU (i ν).1 (i ν).2)
    (fun ν => u (i ν).1 (i ν).2) (fun ν => v (i ν).1 (i ν).2)
    (fun ν => uVac (i ν).1 (i ν).2) (fun ν => vVac (i ν).1 (i ν).2)
    (fun ν => hVac (i ν).1 (i ν).2)).2
  unfold schwingerProjectedSwitchedDet
  rw [h, schwingerTwoSpinOverlap, Matrix.det_diagonal]
  let E := e.prodCongr (Equiv.refl (Fin 2))
  let f (a : ↥(bins : Set ((ℤ × ℤ) × ℤ)) × Fin 2) :=
    let k := (2 * Real.pi / L) * (a.1.val.2 : ℝ)
    let x := schwingerTransverseCellPoint n a.1.val.1
    let M₀ := Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
    schwingerDiracBoundaryRatioDet (k + b * T) k M₀ T
      (u a.1.val.1 a.1.val.2) (v a.1.val.1 a.1.val.2)
      (uVac a.1.val.1 a.1.val.2) (vVac a.1.val.1 a.1.val.2)
  change (∏ a : ↥(S : Set SchwingerTorusFrequency) × Fin 2, f (E.symm a)) = ∏ a, f a
  exact E.symm.prod_comp f

/-- For the switched mode and volume exhaustions, the imaginary
density calculated directly from the ratio of the periodic
Fourier-projected Dirac mixed-boundary matrices converges to the
renormalized clockwise proper-time imaginary limit. -/
theorem schwinger_switched_joint_projected_full_clockwise_limit (b m : ℝ)
    (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L Filter.atTop Filter.atTop) (hGrowT : Tendsto T Filter.atTop Filter.atTop)
    (hMargin : Tendsto r Filter.atTop Filter.atTop)
    (hRelative : Tendsto (fun n => r n / T n) Filter.atTop (nhds 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) Filter.atTop (nhds 0))
    (hVolume : Tendsto (fun n => L n * T n) Filter.atTop Filter.atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => (cells n).product
      (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n))
    (∀ K : ℝ, ∀ᶠ n in Filter.atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
      (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ),
      (∀ n j k, (U n j k)ᴴ * U n j k = 1 ∧ U n j k * (U n j k)ᴴ = 1 ∧ ∀ q : ℝ,
        (U n j k)ᴴ * schwingerDiracFourHamiltonian m
          (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2 q * U n j k =
          schwingerDiracSpinDirectSum q (M n j)) ∧
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0 ∧
        IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
        (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) ∧
      Tendsto (fun n =>
        -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m (L n) (T n) n
          (bins n) (U n) (u n) (v n) (uVac n) (vVac n))) /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        Filter.atTop (nhds (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  dsimp only
  intro hCover
  classical
  obtain ⟨u, v, uVac, vVac, hPhys, hFree, hLim⟩ :=
    schwinger_switched_joint_boundary_full_clockwise_limit b m hb hm L T r hL hr hWidth
      hGrowL hGrowT hMargin hRelative hThin hVolume Npos Nneg cells hCover
  have hSpin (n : ℕ) (j : ℤ × ℤ) (_k : ℤ) :=
    schwinger_dirac_two_equivalent_spin_blocks m
      (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2
  choose U hU using hSpin
  refine ⟨U, u, v, uVac, vVac, hU, fun n j k => ⟨(hPhys n j k).1,
    (hPhys n j k).2.1, (hPhys n j k).2.2, (hFree n j k).1,
    (hFree n j k).2.1, (hFree n j k).2.2.1⟩, ?_⟩
  apply hLim.congr
  intro n
  let M := fun j =>
    let x := schwingerTransverseCellPoint n j
    Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
  let p := fun k : ℤ => (2 * Real.pi / L n) * (k : ℝ)
  let bins := (cells n).product (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n))
  let α := fun i : (ℤ × ℤ) × ℤ =>
    schwingerDiracBoundaryRatioDet (p i.2 + b * T n) (p i.2) (M i.1) (T n)
      (u n i.1 i.2) (v n i.1 i.2) (uVac n i.1 i.2) (vVac n i.1 i.2)
  have hT : 0 ≤ T n := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hr n).le).trans (hWidth n)
  have hM (j : ℤ × ℤ) : 0 < M j := by dsimp only [M]; positivity
  have hVac (j : ℤ × ℤ) (k : ℤ) :
      schwingerNegativeBandAmplitude (p k) (M j) (uVac n j k (T n)) (vVac n j k (T n)) ≠ 0 :=
    schwinger_fixed_upper_row_nonzero 0 (p k) (M j) (T n) (p k) le_rfl (hM j) hT
      (by simp) (uVac n j k) (vVac n j k) (hFree n j k).1 (hFree n j k).2.1 (hFree n j k).2.2.1
  have hα (i : (ℤ × ℤ) × ℤ) (_hi : i ∈ bins) : α i ≠ 0 := by
    dsimp only [α]
    rw [schwinger_dirac_boundary_ratio_det _ _ _ _ _ _ _ _ (hVac i.1 i.2)]
    exact div_ne_zero
      (schwinger_fixed_upper_row_nonzero b (p i.2) (M i.1) (T n) (p i.2 + b * T n)
        hb.le (hM i.1) hT le_rfl (u n i.1 i.2) (v n i.1 i.2)
        (hPhys n i.1 i.2).1 (hPhys n i.1 i.2).2.1 (hPhys n i.1 i.2).2.2)
      (hVac i.1 i.2)
  have hDet := schwinger_projected_switched_det_eq b m (L n) (T n) n bins (U n)
    (fun j k => (hU n j k).1) (u n) (v n) (uVac n) (vVac n) hVac
  have hLog := schwinger_two_spin_trace_log bins α hα
  have hImag := hLog.2.1 _ hLog.1
  change 2 * (schwingerTwoSpinTraceLog bins α).im / _ =
    -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m (L n) (T n) n
      bins (U n) (u n) (v n) (uVac n) (vVac n))) / _
  rw [hDet, hImag]

end Coelestis.QuantumFieldTheory
