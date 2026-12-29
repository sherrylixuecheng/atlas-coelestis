import CoelestisShared.WannierKineticBounds
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Shared L² Bloch graph operators

The proof and statement trees use the same Fourier chart, potential
multiplication and graph Hamiltonian with normalized Haar measure. This
module contains the operator definitions and the estimates required to
construct them. Extracted from the BS-15 proofs by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory UnitAddTorus Filter
open scoped Classical Topology ENNReal

namespace Coelestis.SolidElectronic

noncomputable local instance blochOperatorsCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
local instance blochOperatorsCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance blochOperatorsCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The operator of multiplying each Fourier coefficient by a bounded
sequence, acting on complex square-summable sequences. -/
noncomputable def wannierFourierDiagonal {ι : Type*}
    (a : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 := by
  let E := lp (fun _ : ι => ℂ) 2
  have hBound (f : E) (i : ι) : ‖a i * f i‖ ≤ ‖((M : ℂ) • f : E) i‖ := by
    change ‖a i * f i‖ ≤ ‖(M : ℂ) * f i‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  let F (f : E) : E := ⟨fun i => a i * f i, (lp.memℓp ((M : ℂ) • f : E)).mono' (hBound f)⟩
  let L : E →ₗ[ℂ] E :=
    { toFun := F
      map_add' := by
        intro f g
        apply lp.ext
        funext i
        exact mul_add (a i) (f i) (g i)
      map_smul' := by
        intro c f
        apply lp.ext
        funext i
        change a i * (c * f i) = c * (a i * f i)
        ring }
  refine L.mkContinuous M (fun f => ?_)
  change ‖F f‖ ≤ M * ‖f‖
  have hh : ‖F f‖ ≤ ‖(M : ℂ) • f‖ := lp.norm_mono (by norm_num) (hBound f)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM] using hh

@[simp]
theorem wannier_fourier_diagonal_apply {ι : Type*}
    (a : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M)
    (f : lp (fun _ : ι => ℂ) 2) (i : ι) :
    wannierFourierDiagonal a M hM ha f i = a i * f i := rfl

private lemma kinetic_coefficients_cauchy_schwarz {ι : Type*}
    (a : ι → ℂ) (ha : Summable (fun n => ‖a n‖^2)) (f : lp (fun _ : ι => ℂ) 2) :
    Summable (fun n => ‖a n‖ * ‖f n‖) ∧
      (∑' n, ‖a n‖ * ‖f n‖) ≤ Real.sqrt (∑' n, ‖a n‖^2) * ‖f‖ := by
  have hf : HasSum (fun n => ‖f n‖^2) (‖f‖^2) := by
    simpa [Real.rpow_ofNat] using lp.hasSum_norm (p := 2) (by norm_num) f
  have h (s : Finset ι) : ∑ n ∈ s, ‖a n‖ * ‖f n‖ ≤ Real.sqrt (∑' n, ‖a n‖^2) * ‖f‖ := by
    calc
      _ ≤ Real.sqrt (∑ n ∈ s, ‖a n‖^2) * Real.sqrt (∑ n ∈ s, ‖f n‖^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s (fun n => ‖a n‖) (fun n => ‖f n‖)
      _ ≤ Real.sqrt (∑' n, ‖a n‖^2) * Real.sqrt (‖f‖^2) := by
        refine mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum _ ?_))
          (Real.sqrt_le_sqrt (?_ : (∑ n ∈ s, ‖f n‖^2) ≤ ‖f‖^2)) (by positivity) (by positivity)
        · exact fun n _ => sq_nonneg _
        · rw [← hf.tsum_eq]
          exact hf.summable.sum_le_tsum _ fun n _ => sq_nonneg _
      _ = _ := by rw [Real.sqrt_sq (norm_nonneg _)]
  exact ⟨summable_of_sum_le (fun _ => by positivity) h, Real.tsum_le_of_sum_le (fun _ => by positivity) h⟩

private lemma kinetic_mode_norm {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ) :
    ‖(a n * f n) • mFourier n‖ = ‖a n‖ * ‖f n‖ := by
  rw [norm_smul, mFourier_norm, mul_one, norm_mul]

/-- A square-summable multiplier gives a summable series of weighted Fourier modes. -/
theorem wannier_kinetic_modes_summable {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (ha : Summable (fun n => ‖a n‖^2)) (f : lp (fun _ : Fin d → ℤ => ℂ) 2) :
    Summable (fun n => (a n * f n) • mFourier n) :=
  (kinetic_coefficients_cauchy_schwarz a ha f).1.of_norm_bounded (fun n => (kinetic_mode_norm a f n).le)

/-- A square-summable reciprocal multiplier sends arbitrary square-summable
Fourier coefficients to a continuous function with a controlled sup norm. -/
noncomputable def wannierKineticFourierSynthesis {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (ha : Summable (fun n => ‖a n‖^2)) :
    lp (fun _ : Fin d → ℤ => ℂ) 2 →L[ℂ] C(UnitAddTorus (Fin d), ℂ) := by
  let L : lp (fun _ : Fin d → ℤ => ℂ) 2 →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
    { toFun := fun f => ∑' n, (a n * f n) • mFourier n
      map_add' := by
        intro f g
        have he (n : Fin d → ℤ) : (a n * ((f + g : lp (fun _ : Fin d → ℤ => ℂ) 2) n)) •
            mFourier n = (a n * f n) • mFourier n + (a n * g n) • mFourier n := by
          rw [lp.coeFn_add, Pi.add_apply]
          apply ContinuousMap.ext
          intro t
          simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
          ring
        change (∑' n, (a n * ((f + g : lp (fun _ : Fin d → ℤ => ℂ) 2) n)) • mFourier n) = _
        simp only [he]
        exact (wannier_kinetic_modes_summable a ha f).tsum_add (wannier_kinetic_modes_summable a ha g)
      map_smul' := by
        intro c f
        have he (n : Fin d → ℤ) : (a n * ((c • f : lp (fun _ : Fin d → ℤ => ℂ) 2) n)) •
            mFourier n = c • ((a n * f n) • mFourier n) := by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
          congr 1
          ring
        change (∑' n, (a n * ((c • f : lp (fun _ : Fin d → ℤ => ℂ) 2) n)) • mFourier n) =
          c • (∑' n, (a n * f n) • mFourier n)
        simp only [he]
        exact (wannier_kinetic_modes_summable a ha f).tsum_const_smul c }
  exact L.mkContinuous (Real.sqrt (∑' n, ‖a n‖^2)) (fun f => by
    change ‖∑' n, (a n * f n) • mFourier n‖ ≤ _
    have hf := kinetic_coefficients_cauchy_schwarz a ha f
    exact (norm_tsum_le_tsum_norm (by simpa only [kinetic_mode_norm] using hf.1)).trans
      (by simpa only [kinetic_mode_norm] using hf.2))

/-- The normalized position-torus Fourier unitary. -/
noncomputable def wannierL2TorusFourier (d : ℕ) := (mFourierBasis (d := Fin d)).repr

/-- A square-integrable potential times a continuous cell function remains square-integrable. -/
theorem wannier_l2_potential_mul_memLp {d : ℕ}
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (f : C(UnitAddTorus (Fin d), ℂ)) :
    MemLp (fun x => V x * f x) 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  (Lp.memLp V).of_le_mul ((Lp.aestronglyMeasurable V).mul f.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, mul_comm ‖V x‖]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

/-- Multiplication by an L² periodic potential is a bounded operator from
continuous cell functions to L². -/
noncomputable def wannierL2PotentialMul {d : ℕ}
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    C(UnitAddTorus (Fin d), ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  let hLp := wannier_l2_potential_mul_memLp V
  let L : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    { toFun := fun f => (hLp f).toLp (fun x => V x * f x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hLp (f+g)).coeFn_toLp, (hLp f).coeFn_toLp, (hLp g).coeFn_toLp,
          Lp.coeFn_add ((hLp f).toLp (fun x => V x * f x)) ((hLp g).toLp (fun x => V x * g x))] with x h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        exact mul_add _ _ _
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hLp (c • f)).coeFn_toLp, (hLp f).coeFn_toLp,
          Lp.coeFn_smul c ((hLp f).toLp (fun x => V x * f x))] with x h₁ h₂ h₃
        change (hLp (c • f)).toLp (fun x => V x * (c • f) x) x =
          (c • (hLp f).toLp (fun x => V x * f x)) x
        rw [h₁, h₃, Pi.smul_apply, h₂]
        exact mul_left_comm _ _ _ }
  exact L.mkContinuous ‖V‖ fun f => by
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(hLp f).coeFn_toLp] with x h
    change ‖(hLp f).toLp (fun y => V y * f y) x‖ ≤ _
    rw [h, norm_mul, mul_comm ‖V x‖]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)


/-- Fourier coordinates of the common second-order graph domain. -/
noncomputable abbrev WannierL2BlochDomain (d : ℕ) := lp (fun _ : Fin d → ℤ => ℂ) 2

/-- The Hilbert space of Bloch functions in position-cell coordinates. -/
noncomputable abbrev WannierL2BlochCell (d : ℕ) :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- The fixed chart's continuous representative on the position torus. -/
noncomputable def wannierL2BlochSection {d : ℕ} (hd : d ≤ 3) :
    WannierL2BlochDomain d →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  wannierKineticFourierSynthesis (fun n => ((wannierKineticWeight n)⁻¹ : ℝ)) (by
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using wannier_kinetic_weight_inverse_square_summable hd)

/-- Inclusion of the fixed second-order graph domain into the cell Hilbert space. -/
noncomputable def wannierL2BlochInclusion {d : ℕ} (hd : d ≤ 3) :
    WannierL2BlochDomain d →L[ℂ] WannierL2BlochCell d :=
  ContinuousMap.toLp 2 volume ℂ ∘L wannierL2BlochSection hd

/-- The inhomogeneous graph weight is strictly positive at every mode. -/
theorem wannier_l2_bloch_weight_pos {d : ℕ} (n : Fin d → ℤ) : 0 < wannierKineticWeight n := by
  unfold wannierKineticWeight
  positivity

noncomputable def l2BlochWeightedMultiplier {d : ℕ}
    (a : (Fin d → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n, |a n| ≤ C * wannierKineticWeight n) :
    WannierL2BlochDomain d →L[ℂ] WannierL2BlochCell d :=
  (wannierL2TorusFourier d).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    wannierFourierDiagonal (fun n => ((a n / wannierKineticWeight n : ℝ) : ℂ)) C hC (by
      intro n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (wannier_l2_bloch_weight_pos n),
        div_le_iff₀ (wannier_l2_bloch_weight_pos n)]
      exact h n)

private lemma l2_bloch_momentum_bound {d : ℕ} (F : (Fin d → ℤ) → (Fin d → ℝ))
    (C : ℝ) (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (j : Fin d) (n : Fin d → ℤ) : |F n j| ≤ (C + 1) * wannierKineticWeight n := by
  have hN : 1 ≤ wannierKineticWeight n := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sq_nonneg (F n i))
    (Finset.mem_univ j)).trans (hF n)
  have ha : |F n j| ≤ (F n j)^2 + 1 := by
    nlinarith [sq_abs (F n j), sq_nonneg (|F n j| - 1)]
  linarith

/-- The graph Hamiltonian with a complex Bloch parameter. Only its free
quadratic polynomial depends on the parameter. -/
noncomputable def wannierL2BlochHamiltonian {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d) (z : Fin d → ℂ) : WannierL2BlochDomain d →L[ℂ] WannierL2BlochCell d :=
  l2BlochWeightedMultiplier (fun n => ∑ j, (F n j)^2) C hC
    (fun n => by rw [abs_of_nonneg (by positivity)]; exact hF n) +
  (wannierL2PotentialMul V ∘L wannierL2BlochSection hd) +
    ∑ j, ((2 * z j) • l2BlochWeightedMultiplier (fun n => F n j) (C+1) (by positivity)
      (l2_bloch_momentum_bound F C hF j) + (z j)^2 • wannierL2BlochInclusion hd)

end Coelestis.SolidElectronic
