import Coelestis.CondensedMatter.TKNNProjectorKuboAssembly
import Coelestis.CondensedMatter.TKNNCompositeChernAssembly
import Coelestis.SolidElectronic.WannierTimeReversalFlux

/-!
# CD-12 · Matrix Kubo response of a composite occupied subspace

Differentiate idempotence and commutation in the fixed orbital coordinates,
then transport those two identities to a unitary energy basis at the evaluation
point. The occupied–empty spectral gap suffices for the interband denominator.
The real part of the Kubo density has the negative of the BS-57 trace-curvature
sign, since `(i z).re = -z.im`. Pointwise energy bases may vary without any
differentiability assumption. Integrating over the square yields the same
signed projector Chern integral, and the composite-frame flux theorem makes
it an integer from periodicity or the explicit unitary edge transition data.
A smooth square frame and energy data are supplied.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.SolidElectronic ContinuousLinearMap
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Interband Hall density with the derivatives taken in fixed orbital
coordinates and then expressed in the pointwise energy basis. -/
noncomputable def tknnMatrixHallIntegrand
    (A : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ)
    (W : Matrix ι ι ℂ) (energy : ι → ℝ) (occ : Finset ι) : ℂ :=
  tknnInterbandHallIntegrand energy occ (fun μ =>
    Wᴴ * wannierProjectorDerivative A k (if μ = 0 then (1, 0) else (0, 1)) * W)

/-- Kubo Hall conductance on the positively oriented Brillouin square.
The matrix derivative is taken before changing to the pointwise basis. -/
noncomputable def tknnMatrixHallConductance (e hbar : ℝ) (A W : ℝ × ℝ → Matrix ι ι ℂ)
    (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι) : ℝ :=
  e ^ 2 / hbar * (1 / (2 * Real.pi) ^ 2) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (tknnMatrixHallIntegrand A (x, y) (W (x, y)) (energy (x, y)) occ).re

/-- The occupied projector's normalized curvature integral in the TKNN
orientation, opposite to the positive-imaginary trace convention. -/
noncomputable def tknnProjectorChernIntegral (P : ℝ × ℝ → Matrix ι ι ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      wannierProjectorTraceCurvature P (1, 0) (0, 1) (x, y)

omit [DecidableEq ι] in
private lemma tknn_matrix_derivative_mul
    (A B : ℝ × ℝ → Matrix ι ι ℂ) (k v : ℝ × ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) k) :
    wannierProjectorDerivative (fun q => A q * B q) k v =
      wannierProjectorDerivative A k v * B k + A k * wannierProjectorDerivative B k v := by
  ext i j
  change fderiv ℝ (fun q => ∑ m, A q i m * B q m j) k v =
    (∑ m, fderiv ℝ (fun q => A q i m) k v * B k m j) +
      ∑ m, A k i m * fderiv ℝ (fun q => B q m j) k v
  let f (m : ι) (q : ℝ × ℝ) := A q i m * B q m j
  have hf : ∀ m ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ (f m) k :=
    fun m _ => (hA i m).mul (hB m j)
  change fderiv ℝ (fun q => ∑ m, f m q) k v = _
  rw [fderiv_fun_sum hf, sum_apply]
  unfold f
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [fderiv_fun_mul (hA i m) (hB m j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Kubo sign convention gives minus the imaginary projector commutator
trace. Both tangent constraints follow from differentiating the matrix families. -/
theorem tknnMatrixHallIntegrand_eq_neg_projectorTraceCurvature
    (A P : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ)
    (W : Matrix ι ι ℂ) (energy : ι → ℝ) (occ : Finset ι)
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hP : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) k)
    (hIdem : ∀ q, P q * P q = P q) (hComm : ∀ q, A q * P q = P q * A q)
    (hUnit : W * Wᴴ = 1)
    (hEnergy : Wᴴ * A k * W = Matrix.diagonal (fun i => (energy i : ℂ)))
    (hOcc : Wᴴ * P k * W = tknnOccupationProjector occ)
    (hGap : ∀ n ∈ occ, ∀ m ∉ occ, energy n ≠ energy m) :
    (tknnMatrixHallIntegrand A k W energy occ).re =
      -wannierProjectorTraceCurvature P (1, 0) (0, 1) k := by
  let B (X : Matrix ι ι ℂ) := Wᴴ * X * W
  have hMul (X Y : Matrix ι ι ℂ) : B X * B Y = B (X * Y) := by
    simp only [B, Matrix.mul_assoc, ← Matrix.mul_assoc W Wᴴ, hUnit, Matrix.one_mul]
  have hAdd (X Y : Matrix ι ι ℂ) : B X + B Y = B (X + Y) := by
    simp only [B, Matrix.mul_add, Matrix.add_mul]
  have hSub (X Y : Matrix ι ι ℂ) : B X - B Y = B (X - Y) := by
    simp only [B, Matrix.mul_sub, Matrix.sub_mul]
  have hTrace (X : Matrix ι ι ℂ) : Matrix.trace (B X) = Matrix.trace X := by
    rw [show B X = Wᴴ * X * W from rfl, Matrix.trace_mul_cycle, hUnit, Matrix.one_mul]
  let d (μ : Fin 2) : ℝ × ℝ := if μ = 0 then (1, 0) else (0, 1)
  let D (μ : Fin 2) := wannierProjectorDerivative P k (d μ)
  let F (μ : Fin 2) := wannierProjectorDerivative A k (d μ)
  have hIdemD (μ : Fin 2) : P k * D μ + D μ * P k = D μ := by
    have h := tknn_matrix_derivative_mul P P k (d μ) hP hP
    rw [show (fun q => P q * P q) = P from funext hIdem] at h
    exact (add_comm _ _).trans h.symm
  have hCommD (μ : Fin 2) : A k * D μ - D μ * A k = P k * F μ - F μ * P k := by
    have h := (tknn_matrix_derivative_mul A P k (d μ) hA hP).symm.trans
      ((congrArg (fun Q => wannierProjectorDerivative Q k (d μ)) (funext hComm)).trans
        (tknn_matrix_derivative_mul P A k (d μ) hP hA))
    change F μ * P k + A k * D μ = D μ * A k + P k * F μ at h
    calc
      _ = (F μ * P k + A k * D μ) - (D μ * A k + F μ * P k) := by abel
      _ = _ := by rw [h]; abel
  have hBIdem (μ : Fin 2) :
      tknnOccupationProjector occ * B (D μ) + B (D μ) * tknnOccupationProjector occ = B (D μ) := by
    have hOcc' : B (P k) = tknnOccupationProjector occ := hOcc
    rw [← hOcc', hMul, hMul, hAdd, hIdemD]
  have hBComm (μ : Fin 2) :
      let E := Matrix.diagonal (fun i => (energy i : ℂ))
      E * B (D μ) - B (D μ) * E =
        tknnOccupationProjector occ * B (F μ) - B (F μ) * tknnOccupationProjector occ := by
    dsimp
    have hOcc' : B (P k) = tknnOccupationProjector occ := hOcc
    have hEnergy' : B (A k) = Matrix.diagonal (fun i => (energy i : ℂ)) := hEnergy
    rw [← hOcc', ← hEnergy', hMul, hMul, hMul, hMul, hSub, hSub, hCommD]
  change (tknnInterbandHallIntegrand energy occ (fun μ => B (F μ))).re = _
  rw [tknnInterbandHallIntegrand_eq_occupationProjectorTrace energy occ _
    (fun μ => B (D μ)) hGap hBIdem hBComm, ← show B (P k) = tknnOccupationProjector occ from hOcc,
    hMul, hMul, hSub, hMul, hTrace]
  simp [Complex.mul_re, D, d, wannierProjectorTraceCurvature]

/-- The matrix Kubo conductance equals e²/h times the signed projector Chern
integral. This equality precedes any edge matching or integrality argument. -/
theorem tknn_matrixHallConductance_eq_projectorChernIntegral
    (e hbar : ℝ) (A P W : ℝ × ℝ → Matrix ι ι ℂ)
    (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι)
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hP : ∀ i j, Differentiable ℝ (fun k => P k i j))
    (hIdem : ∀ k, P k * P k = P k) (hComm : ∀ k, A k * P k = P k * A k)
    (hUnit : ∀ k, W k * (W k)ᴴ = 1)
    (hEnergy : ∀ k, (W k)ᴴ * A k * W k = Matrix.diagonal (fun i => (energy k i : ℂ)))
    (hOcc : ∀ k, (W k)ᴴ * P k * W k = tknnOccupationProjector occ)
    (hGap : ∀ k, ∀ n ∈ occ, ∀ m ∉ occ, energy k n ≠ energy k m) :
    tknnMatrixHallConductance e hbar A W energy occ =
      e ^ 2 / (2 * Real.pi * hbar) * tknnProjectorChernIntegral P := by
  have hPoint (k : ℝ × ℝ) : (tknnMatrixHallIntegrand A k (W k) (energy k) occ).re =
      -wannierProjectorTraceCurvature P (1, 0) (0, 1) k :=
    tknnMatrixHallIntegrand_eq_neg_projectorTraceCurvature A P k (W k) (energy k) occ
      (fun i j => hA i j k) (fun i j => hP i j k) hIdem hComm (hUnit k) (hEnergy k) (hOcc k) (hGap k)
  unfold tknnMatrixHallConductance tknnProjectorChernIntegral
  simp_rw [hPoint, intervalIntegral.integral_neg]
  ring

omit [DecidableEq ι] in
private lemma tknn_orthonormal_frame_projector {r : Type*} [Fintype r] [DecidableEq r]
    (U : ℝ × ℝ → Matrix ι r ℂ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1) :
    let P := fun q => U q * (U q)ᴴ
    (∀ i j, Differentiable ℝ (fun k => P k i j)) ∧ (∀ k, P k * P k = P k) := by
  dsimp
  constructor
  · intro i j k
    change DifferentiableAt ℝ (fun q => ∑ a, U q i a * star (U q j a)) k
    have hTerm (a : r) : DifferentiableAt ℝ (fun q => U q i a * star (U q j a)) k := by
      have hUi := (hSmooth i a).differentiable (by norm_num) k
      have hUj := (hSmooth j a).differentiable (by norm_num) k
      exact hUi.mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp k hUj)
    exact (HasFDerivAt.fun_sum (fun a _ => (hTerm a).hasFDerivAt)).differentiableAt
  · intro k
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U k)ᴴ (U k), hIso, Matrix.one_mul]

omit [DecidableEq ι] in
private lemma tknn_projectorChernIntegral_of_flux
    (P : ℝ × ℝ → Matrix ι ι ℂ) (c : ℤ)
    (hFlux : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      wannierProjectorTraceCurvature P (1, 0) (0, 1) (x, y)) = (2 * Real.pi) * c) :
    tknnProjectorChernIntegral P = ((-c : ℤ) : ℝ) := by
  unfold tknnProjectorChernIntegral
  rw [hFlux, Int.cast_neg]
  have hτ : 2 * Real.pi ≠ 0 := by positivity
  field_simp

/-- For a supplied smooth orthonormal occupied frame on the momentum square
with unitary opposite-edge transitions, the signed projector Chern integral is
integer and the matrix Kubo conductance is that integer times e²/h. Only the
occupied–empty gap enters the response formula. -/
theorem tknn_matrixHallConductance_integer_of_composite_frame
    {r : Type*} [Fintype r] [DecidableEq r] (e hbar : ℝ)
    (A W : ℝ × ℝ → Matrix ι ι ℂ) (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι)
    (U : ℝ × ℝ → Matrix ι r ℂ) (Gx Gy : ℝ → Matrix r r ℂ) (α β : ℝ → ℝ)
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hComm : ∀ k, A k * (U k * (U k)ᴴ) = (U k * (U k)ᴴ) * A k)
    (hUnit : ∀ k, W k * (W k)ᴴ = 1)
    (hEnergy : ∀ k, (W k)ᴴ * A k * W k = Matrix.diagonal (fun i => (energy k i : ℂ)))
    (hOcc : ∀ k, (W k)ᴴ * (U k * (U k)ᴴ) * W k = tknnOccupationProjector occ)
    (hGap : ∀ k, ∀ n ∈ occ, ∀ m ∉ occ, energy k n ≠ energy k m)
    (hGx : ∀ i j, ContDiff ℝ 1 (fun y => Gx y i j))
    (hGy : ∀ i j, ContDiff ℝ 1 (fun x => Gy x i j))
    (hUnitX : ∀ y, (Gx y)ᴴ * Gx y = 1)
    (hUnitY : ∀ x, (Gy x)ᴴ * Gy x = 1)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y, U (2 * Real.pi, y) = U (0, y) * Gx y)
    (hTop : ∀ x, U (x, 2 * Real.pi) = U (x, 0) * Gy x)
    (hDetX : ∀ y, (Gx y).det = Complex.exp ((α y : ℂ) * Complex.I))
    (hDetY : ∀ x, (Gy x).det = Complex.exp ((β x : ℂ) * Complex.I)) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => U q * (U q)ᴴ) = C ∧
      tknnMatrixHallConductance e hbar A W energy occ = e ^ 2 / (2 * Real.pi * hbar) * C := by
  obtain ⟨c, hFlux, _⟩ := tknn_composite_projector_flux_integer U Gx Gy α β hSmooth hIso
    hGx hGy hUnitX hUnitY hα hβ hRight hTop hDetX hDetY
  obtain ⟨hP, hIdem⟩ := tknn_orthonormal_frame_projector U hSmooth hIso
  have hChern := tknn_projectorChernIntegral_of_flux (fun q => U q * (U q)ᴴ) c hFlux
  refine ⟨-c, hChern, ?_⟩
  rw [tknn_matrixHallConductance_eq_projectorChernIntegral e hbar A
    (fun q => U q * (U q)ᴴ) W energy occ hA hP hIdem hComm hUnit hEnergy hOcc hGap, hChern]

/-- The composite-band TKNN quantization for a supplied smooth square gauge whose
occupied projector matches across opposite edges. The determinant winding
follows from this periodicity. -/
theorem tknn_matrixHallConductance_integer_of_periodic_projector
    {r : Type*} [Fintype r] [DecidableEq r] (e hbar : ℝ)
    (A W : ℝ × ℝ → Matrix ι ι ℂ) (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι)
    (U : ℝ × ℝ → Matrix ι r ℂ)
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hComm : ∀ k, A k * (U k * (U k)ᴴ) = (U k * (U k)ᴴ) * A k)
    (hUnit : ∀ k, W k * (W k)ᴴ = 1)
    (hEnergy : ∀ k, (W k)ᴴ * A k * W k = Matrix.diagonal (fun i => (energy k i : ℂ)))
    (hOcc : ∀ k, (W k)ᴴ * (U k * (U k)ᴴ) * W k = tknnOccupationProjector occ)
    (hGap : ∀ k, ∀ n ∈ occ, ∀ m ∉ occ, energy k n ≠ energy k m)
    (hPeriodicX : ∀ y, U (2 * Real.pi, y) * (U (2 * Real.pi, y))ᴴ =
      U (0, y) * (U (0, y))ᴴ)
    (hPeriodicY : ∀ x, U (x, 2 * Real.pi) * (U (x, 2 * Real.pi))ᴴ =
      U (x, 0) * (U (x, 0))ᴴ) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => U q * (U q)ᴴ) = C ∧
      tknnMatrixHallConductance e hbar A W energy occ = e ^ 2 / (2 * Real.pi * hbar) * C := by
  obtain ⟨c, hFlux⟩ :=
    tknn_composite_periodic_projector_flux_integer U hSmooth hIso hPeriodicX hPeriodicY
  obtain ⟨hP, hIdem⟩ := tknn_orthonormal_frame_projector U hSmooth hIso
  have hChern := tknn_projectorChernIntegral_of_flux (fun q => U q * (U q)ᴴ) c hFlux
  refine ⟨-c, hChern, ?_⟩
  rw [tknn_matrixHallConductance_eq_projectorChernIntegral e hbar A
    (fun q => U q * (U q)ᴴ) W energy occ hA hP hIdem hComm hUnit hEnergy hOcc hGap, hChern]

end Coelestis.CondensedMatter
