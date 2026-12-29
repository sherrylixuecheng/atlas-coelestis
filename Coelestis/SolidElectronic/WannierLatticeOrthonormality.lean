import Coelestis.SolidElectronic.WannierStripDecay
import Mathlib.Analysis.Fourier.AddCircle

/-!
# BS-58 · Orthonormal Wannier translates on the integer lattice

The Bloch frame has finitely many orbital components and pointwise orthonormal columns on a
continuous one-dimensional Brillouin circle. Fourier coefficients with the positive-phase
convention specify lattice amplitudes. Parseval applied to the columns multiplied by momentum
characters gives the convergent inner product of two translates. No band Hamiltonian, analytic
frame construction, or spanning claim is assumed or established.
-/

set_option autoImplicit false

open AddCircle MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Coelestis.SolidElectronic

/-- The positive-phase lattice coefficient agrees with the strip-localization convention. -/
theorem wannier_stripCoeff_eq_circle (f : C(AddCircle (2 * Real.pi), ℂ))
    (u : ℂ → ℂ) (hReal : ∀ x : ℝ, u x = f (x : AddCircle (2 * Real.pi))) (n : ℤ) :
    wannierStripCoeff u n =
      letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      AddCircle.fourierCoeff f (-n) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  change wannierStripCoeff u n = AddCircle.fourierCoeff f (-n)
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, wannierStripCoeff]
  have hPhase (x : ℝ) : AddCircle.fourier (T := 2 * Real.pi) (- -n) x =
      Complex.exp ((n : ℂ) * Complex.I * x) := by
    rw [neg_neg, AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  simp_rw [hPhase, ← hReal, smul_eq_mul, mul_comm (Complex.exp _)]
  rw [div_eq_mul_inv, Complex.real_smul]
  push_cast
  ring

private theorem shiftedCoeff {T : ℝ} [Fact (0 < T)] (f : C(AddCircle T, ℂ))
    (R n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.fourier (-R) * f : C(AddCircle T, ℂ)) (-n) =
      AddCircle.fourierCoeff f (-(n - R)) := by
  unfold AddCircle.fourierCoeff
  apply integral_congr_ae
  filter_upwards with k
  simp only [mul_apply, smul_eq_mul, neg_neg, ← mul_assoc, ← AddCircle.fourier_add]
  rw [sub_eq_add_neg]

private theorem columnParseval {T : ℝ} [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    HasSum (fun n : ℤ => conj (AddCircle.fourierCoeff f (-n)) *
      AddCircle.fourierCoeff g (-n)) (∫ k, conj (f k) * g k ∂(@haarAddCircle T _)) := by
  let F := ContinuousMap.toLp 2 haarAddCircle ℂ f
  let G := ContinuousMap.toLp 2 haarAddCircle ℂ g
  let basis := (@AddCircle.fourierBasis T _).repr
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (lp.hasSum_inner (𝕜 := ℂ) (basis F) (basis G))
  change HasSum (fun n : ℤ => ⟪basis F (-n), basis G (-n)⟫_ℂ) ⟪basis F, basis G⟫_ℂ at h
  have hInner : ⟪F, G⟫_ℂ = ∫ k, conj (f k) * g k ∂(@haarAddCircle T _) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle f,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle g] with k hf hg
    change ⟪F k, G k⟫_ℂ = _
    rw [show F k = f k from hf, show G k = g k from hg]
    simp [mul_comm]
  rw [basis.inner_map_map, hInner] at h
  simpa only [basis, F, G, AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp,
    RCLike.inner_apply', mul_comm] using h

/-- For pointwise orthonormal Bloch columns, the summed lattice inner product is the
Kronecker delta of the cell and column labels. -/
theorem wannier_lattice_hasSum_inner {ι r : Type*} [Fintype ι] [DecidableEq r]
    {T : ℝ} [Fact (0 < T)] (frame : r → ι → C(AddCircle T, ℂ))
    (hFrame : ∀ k a b, ∑ i, conj (frame a i k) * frame b i k =
      (if a = b then 1 else 0 : ℂ))
    (a b : r) (R S : ℤ) :
    HasSum (fun n : ℤ => ∑ i,
      conj (AddCircle.fourierCoeff (frame a i) (-(n - R))) *
        AddCircle.fourierCoeff (frame b i) (-(n - S)))
      (if a = b ∧ R = S then 1 else 0 : ℂ) := by
  classical
  let f (i : ι) : C(AddCircle T, ℂ) := AddCircle.fourier (-R) * frame a i
  let g (i : ι) : C(AddCircle T, ℂ) := AddCircle.fourier (-S) * frame b i
  have hCols (i : ι) := columnParseval (f i) (g i)
  have h := hasSum_sum (s := Finset.univ) fun i _ => hCols i
  simp only [f, g, shiftedCoeff] at h
  have hValue : (∑ i, ∫ k, conj (f i k) * g i k ∂(@haarAddCircle T _)) =
      (if a = b ∧ R = S then 1 else 0 : ℂ) := by
    rw [← integral_finsetSum]
    · have hAt (k : AddCircle T) :
          (∑ i, conj (f i k) * g i k) =
            AddCircle.fourier (R - S) k * (if a = b then 1 else 0 : ℂ) := by
        rw [← hFrame k a b, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, g, mul_apply, map_mul, ← AddCircle.fourier_neg, neg_neg,
          sub_eq_add_neg, AddCircle.fourier_add]
        ring
      simp_rw [hAt]
      by_cases hab : a = b
      · simp only [hab, true_and, ite_true, mul_one]
        have hInt := congrFun (AddCircle.fourierCoeff_fourier (T := T) (R - S)) 0
        simpa [AddCircle.fourierCoeff, Pi.single_apply, sub_eq_zero, eq_comm,
          smul_eq_mul, AddCircle.fourier_zero, -AddCircle.fourier_apply] using hInt
      · simp [hab]
    · intro i _
      exact ((Complex.continuous_conj.comp (f i).continuous).mul (g i).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change HasSum _ (∑ i, ∫ k, conj (f i k) * g i k ∂(@haarAddCircle T _)) at h
  rwa [hValue] at h

end Coelestis.SolidElectronic
