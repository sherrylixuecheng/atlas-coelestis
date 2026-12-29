import Coelestis.SolidElectronic.WannierBlochSchrodinger
import Coelestis.SolidElectronic.WannierPeriodicFiberSpectrum
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# BS-15 · Fourier coordinates of the joint Schrödinger graph

Finite Fourier polynomial graphs are dense in the joint coefficient graph.
The graph topology controls the wavefunction, all Cartesian momenta, and the
Hamiltonian simultaneously. A bounded potential is included in the last
coordinate. Unit-period plane waves give the same multiplier signs and
normalization as the Cartesian differential expressions.

The Fourier conventions follow Mathlib's `mFourierBasis` on the unit torus
and the Bloch Hamiltonian in Brouder et al., *Exponential Localization of
Wannier Functions in Insulators*, Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance fiberGraphFourierMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance fiberGraphFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex MeasureTheory Set Topology
open scoped Classical

/-- The Hilbert space of the Fourier coefficients of a three-dimensional
unit cell. -/
noncomputable abbrev WannierFiberCoefficients := lp (fun _ : Fin 3 → ℤ => ℂ) 2

/-- Momentum multiplier of a unit-period Fourier mode. -/
noncomputable def wannierFiberModeMomentum (n : Fin 3 → ℤ) (j : Fin 3) : ℂ :=
  ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ)

/-- Free energy multiplier at zero Bloch momentum. -/
noncomputable def wannierFiberModeEnergy (n : Fin 3 → ℤ) : ℂ :=
  ∑ j, wannierFiberModeMomentum n j ^ 2

/-- The joint graph point of one Fourier mode, with a bounded potential
operator on the coefficients. -/
noncomputable def wannierFiberModeGraph (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients)
    (n : Fin 3 → ℤ) : WannierSchrodingerGraph WannierFiberCoefficients :=
  let s : WannierFiberCoefficients := lp.single 2 n 1
  (s, (fun j => wannierFiberModeMomentum n j • s, wannierFiberModeEnergy n • s + V s))

/-- The Cartesian representative of a unit-period Fourier mode. -/
noncomputable def wannierFiberPositionMode (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (∑ j, wannierFiberModeMomentum n j * (I * (x j : ℂ)))

/-- Fourier coefficient computed over the closed unit cube with Lebesgue
measure. The boundary has measure zero. -/
noncomputable def wannierFiberCubeCoefficient (f : (Fin 3 → ℝ) → ℂ)
    (n : Fin 3 → ℤ) : ℂ :=
  ∫ x in Icc (0 : Fin 3 → ℝ) 1, wannierFiberPositionMode (-n) x * f x

/-- The half-open representatives of a torus point, regarded as a point
of the closed unit cube. -/
noncomputable def wannierFourierCubeRepresentative (t : UnitAddTorus (Fin 3)) :
    Fin 3 → unitInterval :=
  let y := UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) t
  fun j => ⟨y.val j, ⟨(y.property j).1.le, by simpa using (y.property j).2⟩⟩

/-- Unit cell Lebesgue measure represented by the half-open fundamental
cube. The boundary representatives are immaterial in (L^2). -/
noncomputable def wannierFourierCellMeasure : Measure (Fin 3 → unitInterval) :=
  Measure.map wannierFourierCubeRepresentative volume

instance wannierFourierCellMeasureFinite : IsFiniteMeasure wannierFourierCellMeasure := by
  unfold wannierFourierCellMeasure
  infer_instance

/-- On the coefficient side, the closure of the Fourier polynomial graphs is
exactly the graph of the coordinate multipliers with bounded potential. -/
theorem wannier_fourier_joint_graph_iff
    (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients)
    (z : WannierSchrodingerGraph WannierFiberCoefficients) :
    z ∈ wannierSchrodingerGraphDomain (range (wannierFiberModeGraph V)) ↔
      (∀ j n, z.2.1 j n = wannierFiberModeMomentum n j * z.1 n) ∧
      (∀ n, (z.2.2 - V z.1) n = wannierFiberModeEnergy n * z.1 n) := by
  let E := WannierFiberCoefficients
  let G := WannierSchrodingerGraph E
  let ev (n : Fin 3 → ℤ) : E →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Fin 3 → ℤ => ℂ) 2 n
  let f (n : Fin 3 → ℤ) : G →L[ℂ] ℂ := (ev n).comp (ContinuousLinearMap.fst ℂ E _)
  let q (j : Fin 3) (n : Fin 3 → ℤ) : G →L[ℂ] ℂ :=
    (ev n).comp ((ContinuousLinearMap.proj j : (Fin 3 → E) →L[ℂ] E).comp
      ((ContinuousLinearMap.fst ℂ (Fin 3 → E) E).comp (ContinuousLinearMap.snd ℂ E _))) -
      wannierFiberModeMomentum n j • f n
  let a (n : Fin 3 → ℤ) : G →L[ℂ] ℂ :=
    (ev n).comp ((ContinuousLinearMap.snd ℂ (Fin 3 → E) E).comp
      (ContinuousLinearMap.snd ℂ E _) - V.comp (ContinuousLinearMap.fst ℂ E _)) -
      wannierFiberModeEnergy n • f n
  have hMode (n : Fin 3 → ℤ) :
      (∀ j m, q j m (wannierFiberModeGraph V n) = 0) ∧
        (∀ m, a m (wannierFiberModeGraph V n) = 0) := by
    constructor
    · intro j m
      let s : E := lp.single 2 n 1
      change (wannierFiberModeMomentum n j • s) m - wannierFiberModeMomentum m j * s m = 0
      change wannierFiberModeMomentum n j * s m - wannierFiberModeMomentum m j * s m = 0
      by_cases hm : m = n
      · subst m
        exact sub_self _
      · have hs : s m = 0 := by simp [s, lp.coeFn_single, Pi.single_eq_of_ne hm]
        rw [hs, mul_zero, mul_zero, sub_zero]
    · intro m
      let s : E := lp.single 2 n 1
      change (wannierFiberModeEnergy n • s + V s - V s) m -
        wannierFiberModeEnergy m * s m = 0
      rw [add_sub_cancel_right]
      change wannierFiberModeEnergy n * s m - wannierFiberModeEnergy m * s m = 0
      by_cases hm : m = n
      · subst m
        exact sub_self _
      · have hs : s m = 0 := by simp [s, lp.coeFn_single, Pi.single_eq_of_ne hm]
        rw [hs, mul_zero, mul_zero, sub_zero]
  have hKer (L : G →L[ℂ] ℂ)
      (h : ∀ n, L (wannierFiberModeGraph V n) = 0) :
      wannierSchrodingerGraphDomain (range (wannierFiberModeGraph V)) ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker L)
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact h n
  constructor
  · intro hz
    refine ⟨fun j n => ?_, fun n => ?_⟩
    · have h := hKer (q j n) (fun m => (hMode m).1 j n) hz
      change z.2.1 j n - wannierFiberModeMomentum n j * z.1 n = 0 at h
      exact sub_eq_zero.mp h
    · have h := hKer (a n) (fun m => (hMode m).2 n) hz
      change (z.2.2 - V z.1) n - wannierFiberModeEnergy n * z.1 n = 0 at h
      exact sub_eq_zero.mp h
  · rintro ⟨hMomentum, hEnergy⟩
    have hJ : HasSum (fun n : Fin 3 → ℤ => lp.single 2 n (z.1 n)) z.1 :=
      lp.hasSum_single ENNReal.ofNat_ne_top z.1
    have hP (j : Fin 3) : HasSum (fun n : Fin 3 → ℤ =>
        (z.1 n) • (wannierFiberModeMomentum n j • (lp.single 2 n (1 : ℂ) : E))) (z.2.1 j) := by
      have hs (n : Fin 3 → ℤ) : lp.single 2 n (z.2.1 j n) =
          z.1 n • (wannierFiberModeMomentum n j • (lp.single 2 n (1 : ℂ) : E)) := by
        rw [hMomentum j n, smul_smul, mul_comm (z.1 n),
          ← lp.single_smul, smul_eq_mul, mul_one]
      simpa only [hs] using lp.hasSum_single ENNReal.ofNat_ne_top (z.2.1 j)
    have hH : HasSum (fun n : Fin 3 → ℤ =>
        (z.1 n) • (wannierFiberModeEnergy n • (lp.single 2 n (1 : ℂ) : E) + V (lp.single 2 n 1))) z.2.2 := by
      have hFree := lp.hasSum_single ENNReal.ofNat_ne_top (z.2.2 - V z.1)
      have hs (n : Fin 3 → ℤ) : lp.single 2 n ((z.2.2 - V z.1) n) + V (lp.single 2 n (z.1 n)) =
          z.1 n • (wannierFiberModeEnergy n • (lp.single 2 n (1 : ℂ) : E) + V (lp.single 2 n 1)) := by
        rw [hEnergy n, smul_add, smul_smul, mul_comm (z.1 n), ← lp.single_smul,
          ← map_smul, ← lp.single_smul]
        simp only [smul_eq_mul, mul_one]
      have he := hFree.add (V.hasSum hJ)
      have ht : z.2.2 - V z.1 + V z.1 = z.2.2 := sub_add_cancel _ _
      rw [ht] at he
      simpa only [Pi.add_def, hs] using he
    have hJ' : HasSum (fun n : Fin 3 → ℤ => z.1 n • (lp.single 2 n (1 : ℂ) : E)) z.1 := by
      simpa only [← lp.single_smul, smul_eq_mul, mul_one] using hJ
    have hP' : HasSum (fun n : Fin 3 → ℤ => fun j : Fin 3 =>
        z.1 n • (wannierFiberModeMomentum n j • (lp.single 2 n (1 : ℂ) : E))) z.2.1 :=
      Pi.hasSum.mpr hP
    have hSum : HasSum (fun n : Fin 3 → ℤ => z.1 n • wannierFiberModeGraph V n) z := by
      have h := hJ'.prodMk (hP'.prodMk hH)
      exact h
    change z ∈ closure (Submodule.span ℂ (range (wannierFiberModeGraph V)) : Set G)
    apply mem_closure_of_tendsto hSum
    exact Filter.Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n, rfl⟩)

/-- The coordinate representative matches Mathlib's torus Fourier
monomial. In particular this uses the positive Fourier exponent. -/
theorem wannier_fiber_position_mode_eq_torus
    (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    wannierFiberPositionMode n x = UnitAddTorus.mFourier n (fun j => (x j : UnitAddCircle)) := by
  rw [wannierFiberPositionMode, Complex.exp_sum]
  change (∏ j, Complex.exp (wannierFiberModeMomentum n j * (I * (x j : ℂ)))) =
    ∏ j, AddCircle.fourier (n j) (x j : UnitAddCircle)
  apply Finset.prod_congr rfl
  intro j _
  rw [AddCircle.fourier_coe_apply]
  congr 1
  simp only [wannierFiberModeMomentum, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  ring

/-- The Cartesian plane wave is smooth and periodic across all unit-cell
faces. -/
theorem wannier_fiber_position_mode_smooth_periodic (n : Fin 3 → ℤ) :
    ContDiff ℝ 2 (wannierFiberPositionMode n) ∧
      ∀ j x, wannierFiberPositionMode n (x + Pi.single j 1) = wannierFiberPositionMode n x := by
  constructor
  · unfold wannierFiberPositionMode
    have hCoord (j : Fin 3) : ContDiff ℝ 2 (fun x : Fin 3 → ℝ => (x j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j)
    apply ContDiff.cexp
    exact ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_const.mul (hCoord j))
  · intro j x
    rw [wannier_fiber_position_mode_eq_torus, wannier_fiber_position_mode_eq_torus]
    congr 1
    funext k
    by_cases h : k = j
    · subst k
      change ((x j + (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j : ℝ) : UnitAddCircle) = _
      rw [Pi.single_eq_same]
      exact AddCircle.coe_add_period 1 (x j)
    · simp [Pi.single_eq_of_ne h]

/-- The actual Cartesian momentum on a unit-period plane wave is its
Fourier multiplier. -/
theorem wannier_fiber_position_mode_momentum (n : Fin 3 → ℤ) (j : Fin 3)
    (x : Fin 3 → ℝ) :
    wannierSmoothMomentum j (wannierFiberPositionMode n) x =
      wannierFiberModeMomentum n j * wannierFiberPositionMode n x := by
  let L (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)
  let A : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    ∑ k, (wannierFiberModeMomentum n k * I) • L k
  have hA (y : Fin 3 → ℝ) : A y = ∑ k, wannierFiberModeMomentum n k * (I * (y k : ℂ)) := by
    simp only [A, L, sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      mul_assoc]
  have hFun : (fun y => Complex.exp (A y)) = wannierFiberPositionMode n := by
    funext y
    rw [hA, wannierFiberPositionMode]
  have hAeval : A (Pi.single j 1) = wannierFiberModeMomentum n j * I := by
    rw [hA, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hDiff := (A.hasFDerivAt (x := x)).cexp.fderiv
  rw [hFun] at hDiff
  rw [wannierSmoothMomentum, hDiff]
  change -I * (Complex.exp (A x) * A (Pi.single j 1)) =
    wannierFiberModeMomentum n j * wannierFiberPositionMode n x
  rw [hAeval, show Complex.exp (A x) = wannierFiberPositionMode n x from congrFun hFun x]
  calc
    _ = -(I * I) * (wannierFiberModeMomentum n j * wannierFiberPositionMode n x) := by ring
    _ = _ := by rw [I_mul_I, neg_neg, one_mul]

/-- Acting on a plane wave, the differential expression gives the free
Fourier energy plus multiplication by the potential. -/
theorem wannier_fiber_position_mode_hamiltonian (V : (Fin 3 → ℝ) → ℂ)
    (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    wannierSmoothSchrodinger V (wannierFiberPositionMode n) x =
      wannierFiberModeEnergy n * wannierFiberPositionMode n x +
        V x * wannierFiberPositionMode n x := by
  have hDiff := (wannier_fiber_position_mode_smooth_periodic n).1.differentiable (by norm_num)
  have hIter (j : Fin 3) :
      wannierSmoothMomentum j (wannierSmoothMomentum j (wannierFiberPositionMode n)) x =
        wannierFiberModeMomentum n j ^ 2 * wannierFiberPositionMode n x := by
    rw [funext (wannier_fiber_position_mode_momentum n j)]
    unfold wannierSmoothMomentum
    rw [fderiv_const_mul (hDiff x)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have he := wannier_fiber_position_mode_momentum n j x
    unfold wannierSmoothMomentum at he
    calc
      _ = wannierFiberModeMomentum n j *
          (-I * fderiv ℝ (wannierFiberPositionMode n) x (Pi.single j 1)) := by ring
      _ = _ := by rw [he]; ring
  simp only [wannierSmoothSchrodinger, hIter, wannierFiberModeEnergy, Finset.sum_mul]

private lemma fiber_insertNth_one_eq (j : Fin 3) (y : Fin 2 → ℝ) :
    (Fin.insertNth j (1 : ℝ) y : Fin 3 → ℝ) =
      Fin.insertNth j (0 : ℝ) y + Pi.single j 1 := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

private lemma fiber_integral_periodic_momentum_zero (f : (Fin 3 → ℝ) → ℂ)
    (hf : ContDiff ℝ 1 f) (hPer : ∀ j x, f (x + Pi.single j 1) = f x) (j : Fin 3) :
    (∫ x in Icc (0 : Fin 3 → ℝ) 1, wannierSmoothMomentum j f x) = 0 := by
  let F (i : Fin 3) (x : Fin 3 → ℝ) := if i = j then f x else 0
  have hF (i : Fin 3) : ContDiff ℝ 1 (F i) := by
    by_cases hi : i = j
    · simpa [F, hi] using hf
    · simpa [F, hi] using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin 3 → ℝ => (0 : ℂ)))
  have hPerF (i : Fin 3) (x : Fin 3 → ℝ) : F i (x + Pi.single i 1) = F i x := by
    by_cases hi : i = j <;> simp [F, hi, hPer]
  have hSum (x : Fin 3 → ℝ) :
      ∑ i, fderiv ℝ (F i) x (Pi.single i 1) = fderiv ℝ f x (Pi.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp [F]
    · intro i _ hi
      simp [F, hi]
    · simp
  have hCont : Continuous (fun x => fderiv ℝ f x (Pi.single j 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hInt : IntegrableOn (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1))
      (Icc (0 : Fin 3 → ℝ) 1) := by
    simpa only [hSum] using hCont.integrableOn_Icc
  have hD := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) 0 1 zero_le_one
    F (fun i x => fderiv ℝ (F i) x) ∅ countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable one_ne_zero x).hasFDerivAt) hInt
  have hZero : (∫ x in Icc (0 : Fin 3 → ℝ) 1, fderiv ℝ f x (Pi.single j 1)) = 0 := by
    simp only [hSum] at hD
    rw [hD]
    refine Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ?_
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    simp only [Pi.one_apply, Pi.zero_apply]
    rw [fiber_insertNth_one_eq, hPerF]
  simp only [wannierSmoothMomentum, integral_const_mul, hZero, mul_zero]

private lemma fiber_momentum_contDiff (j : Fin 3) {f : (Fin 3 → ℝ) → ℂ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (wannierSmoothMomentum j f) := by
  let e : Fin 3 → ℝ := Pi.single j 1
  let L := ContinuousLinearMap.apply ℝ ℂ e
  have hDeriv : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hEval : ContDiff ℝ 1 (L ∘ fderiv ℝ f) := L.contDiff.comp hDeriv
  change ContDiff ℝ 1 (fun x => -I * (L ∘ fderiv ℝ f) x)
  exact (contDiff_const (c := -I)).mul hEval

private lemma fiber_momentum_periodic (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (hPer : ∀ i x, f (x + Pi.single i 1) = f x) :
    ∀ i x, wannierSmoothMomentum j f (x + Pi.single i 1) = wannierSmoothMomentum j f x := by
  intro i x
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (Pi.single i 1)
  rw [funext (hPer i)] at h
  simp only [wannierSmoothMomentum, h]

/-- On the smooth periodic core, Fourier coefficients of Cartesian momentum
are the frequency multipliers. Boundary contributions cancel on the
opposite faces of the unit cell. -/
theorem wannier_fiber_cube_coefficient_momentum (f : (Fin 3 → ℝ) → ℂ)
    (hf : ContDiff ℝ 1 f) (hPer : ∀ i x, f (x + Pi.single i 1) = f x)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    wannierFiberCubeCoefficient (wannierSmoothMomentum j f) n =
      wannierFiberModeMomentum n j * wannierFiberCubeCoefficient f n := by
  let g := wannierFiberPositionMode (-n)
  let a := wannierFiberModeMomentum n j
  have hg := (wannier_fiber_position_mode_smooth_periodic (-n)).1.of_le (by norm_num :
    (1 : WithTop ℕ∞) ≤ 2)
  have hgP : ∀ i x, g (x + Pi.single i 1) = g x :=
    (wannier_fiber_position_mode_smooth_periodic (-n)).2
  have hNeg : wannierFiberModeMomentum (-n) j = -a := by
    simp [wannierFiberModeMomentum, a, Pi.neg_apply]
  have hProd (x : Fin 3 → ℝ) :
      wannierSmoothMomentum j (fun y => g y * f y) x =
        g x * wannierSmoothMomentum j f x - a * (g x * f x) := by
    have hG : wannierSmoothMomentum j g x = -a * g x := by
      change wannierSmoothMomentum j (wannierFiberPositionMode (-n)) x = _
      rw [wannier_fiber_position_mode_momentum, hNeg]
    unfold wannierSmoothMomentum at hG ⊢
    rw [fderiv_fun_mul (hg.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination f x * hG
  have hPeriod : ∀ i x, g (x + Pi.single i 1) * f (x + Pi.single i 1) = g x * f x :=
    fun i x => by rw [hgP i x, hPer i x]
  have hZero := fiber_integral_periodic_momentum_zero (fun x => g x * f x) (hg.mul hf) hPeriod j
  have hLeft : Continuous (fun x => g x * wannierSmoothMomentum j f x) :=
    hg.continuous.mul (continuous_const.mul
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hRight : Continuous (fun x => a * (g x * f x)) :=
    continuous_const.mul (hg.continuous.mul hf.continuous)
  rw [show wannierSmoothMomentum j (fun x => g x * f x) =
      (fun x => g x * wannierSmoothMomentum j f x - a * (g x * f x)) from funext hProd,
    integral_sub hLeft.integrableOn_Icc hRight.integrableOn_Icc, integral_const_mul] at hZero
  exact sub_eq_zero.mp hZero

/-- The Hamiltonian Fourier coefficient on the full smooth periodic core is
the free energy multiplier plus the coefficient of the physical potential
times the orbital. -/
theorem wannier_fiber_cube_coefficient_hamiltonian (V f : (Fin 3 → ℝ) → ℂ)
    (hV : Continuous V) (hf : ContDiff ℝ 2 f)
    (hPer : ∀ i x, f (x + Pi.single i 1) = f x)
    (n : Fin 3 → ℤ) :
    wannierFiberCubeCoefficient (wannierSmoothSchrodinger V f) n =
      wannierFiberModeEnergy n * wannierFiberCubeCoefficient f n +
        wannierFiberCubeCoefficient (fun x => V x * f x) n := by
  let g := wannierFiberPositionMode (-n)
  let P (j : Fin 3) := wannierSmoothMomentum j f
  have hg := (wannier_fiber_position_mode_smooth_periodic (-n)).1.continuous
  have hP (j : Fin 3) : ContDiff ℝ 1 (P j) := fiber_momentum_contDiff j hf
  have hPPer (j : Fin 3) := fiber_momentum_periodic j f hPer
  have hC (j : Fin 3) : Continuous (fun x => g x * wannierSmoothMomentum j (P j) x) :=
    hg.mul (continuous_const.mul (((hP j).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hPot : Continuous (fun x => g x * (V x * f x)) := hg.mul (hV.mul hf.continuous)
  have hFree : Continuous (fun x => ∑ j, g x * wannierSmoothMomentum j (P j) x) :=
    continuous_finsetSum _ fun j _ => hC j
  have hExpansion : (fun x => g x * wannierSmoothSchrodinger V f x) =
      fun x => (∑ j, g x * wannierSmoothMomentum j (P j) x) + g x * (V x * f x) := by
    funext x
    simp only [wannierSmoothSchrodinger, mul_add, Finset.mul_sum, P]
  unfold wannierFiberCubeCoefficient
  change (∫ x in Icc (0 : Fin 3 → ℝ) 1, g x * wannierSmoothSchrodinger V f x) = _
  rw [hExpansion, integral_add hFree.integrableOn_Icc hPot.integrableOn_Icc,
    integral_finsetSum _ (fun j _ => (hC j).integrableOn_Icc)]
  congr 1
  change (∑ j, wannierFiberCubeCoefficient (wannierSmoothMomentum j (P j)) n) =
    wannierFiberModeEnergy n * wannierFiberCubeCoefficient f n
  have hIter (j : Fin 3) :
      wannierFiberCubeCoefficient (wannierSmoothMomentum j (P j)) n =
        wannierFiberModeMomentum n j ^ 2 * wannierFiberCubeCoefficient f n := by
    rw [wannier_fiber_cube_coefficient_momentum _ (hP j) (hPPer j) j n]
    change _ * wannierFiberCubeCoefficient (wannierSmoothMomentum j f) n = _
    rw [wannier_fiber_cube_coefficient_momentum f (hf.of_le (by norm_num)) hPer j n]
    ring
  simp only [hIter, wannierFiberModeEnergy, Finset.sum_mul]

private lemma fiberCubeRepresentative_measurable : Measurable wannierFourierCubeRepresentative := by
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply j).comp (measurable_subtypeVal.comp
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).measurable)).subtype_mk

/-- Fourier representation on the actual unit-cell (L^2) space, from
the measure-preserving half-open representatives of the torus. On smooth
cell restrictions its values are the Lebesgue cube coefficients. -/
theorem wannier_fiber_cube_fourier_coordinates :
    ∃ e : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] WannierFiberCoefficients,
      (∀ (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) (n : Fin 3 → ℤ),
        e (wannierSmoothCellRestriction wannierFourierCellMeasure f hf) n =
          wannierFiberCubeCoefficient f n) ∧
      ∀ (n : Fin 3 → ℤ) (hn : Continuous (wannierFiberPositionMode n)),
        e (wannierSmoothCellRestriction wannierFourierCellMeasure
          (wannierFiberPositionMode n) hn) = lp.single 2 n 1 := by
  let X := UnitAddTorus (Fin 3)
  let Y := Fin 3 → unitInterval
  let A := Lp ℂ 2 (volume : Measure X)
  let B := Lp ℂ 2 wannierFourierCellMeasure
  let r := wannierFourierCubeRepresentative
  let q (x : Y) : X := fun j => (x j : ℝ)
  have hq : Measurable q := Measurable.of_eval fun j =>
    AddCircle.measurable_mk'.comp (measurable_subtypeVal.comp (measurable_pi_apply j))
  have hRep : MeasurePreserving r (volume : Measure X) wannierFourierCellMeasure :=
    ⟨fiberCubeRepresentative_measurable, rfl⟩
  have hComp : q ∘ r = id := by
    funext t
    change (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).symm
      (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) t) = t
    exact (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).symm_apply_apply t
  have hQ : MeasurePreserving q wannierFourierCellMeasure (volume : Measure X) := by
    refine ⟨hq, ?_⟩
    change Measure.map q (Measure.map r (volume : Measure X)) = volume
    rw [Measure.map_map hq hRep.measurable, hComp, Measure.map_id]
  let F : B →ₗᵢ[ℂ] A := Lp.compMeasurePreservingₗᵢ ℂ r hRep
  have hSurj : Function.Surjective F := by
    intro u
    refine ⟨Lp.compMeasurePreserving q hQ u, ?_⟩
    change Lp.compMeasurePreserving r hRep (Lp.compMeasurePreserving q hQ u) = u
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving q hQ u) hRep,
      hRep.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hQ)] with t ht hu
    change Lp.compMeasurePreserving r hRep (Lp.compMeasurePreserving q hQ u) t = u t
    rw [ht]
    change Lp.compMeasurePreserving q hQ u (r t) = u t
    change Lp.compMeasurePreserving q hQ u (r t) = u (q (r t)) at hu
    rw [hu, show q (r t) = t from congrFun hComp t]
  let J := LinearIsometryEquiv.ofSurjective F hSurj
  have hPull (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) :
      (F (wannierSmoothCellRestriction wannierFourierCellMeasure f hf) : X → ℂ) =ᵐ[volume]
        fun t => f (fun j => (r t j : ℝ)) := by
    let u : B := wannierSmoothCellRestriction wannierFourierCellMeasure f hf
    have hu : (u : Y → ℂ) =ᵐ[wannierFourierCellMeasure] fun x => f (fun j => (x j : ℝ)) := by
      unfold u wannierSmoothCellRestriction
      exact ContinuousMap.coeFn_toLp _ _
    exact (Lp.coeFn_compMeasurePreserving u hRep).trans (hRep.quasiMeasurePreserving.ae_eq_comp hu)
  refine ⟨J.trans (UnitAddTorus.mFourierBasis (d := Fin 3)).repr, ?_, ?_⟩
  swap
  · intro n hn
    let u := wannierSmoothCellRestriction wannierFourierCellMeasure (wannierFiberPositionMode n) hn
    have hMode : F u = UnitAddTorus.mFourierBasis n := by
      apply Lp.ext
      rw [UnitAddTorus.coe_mFourierBasis]
      filter_upwards [hPull (wannierFiberPositionMode n) hn,
        UnitAddTorus.coeFn_mFourierLp 2 n] with t ht hFourier
      rw [ht, hFourier, wannier_fiber_position_mode_eq_torus]
      exact congrArg (UnitAddTorus.mFourier n) (congrFun hComp t)
    change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (F u) = _
    rw [hMode, HilbertBasis.repr_self]
  intro f hf n
  let u : B := wannierSmoothCellRestriction wannierFourierCellMeasure f hf
  have hRepr := hPull f hf
  change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (F u) n = _
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierCoeff]
  have hReplace :
      (∫ t : X, UnitAddTorus.mFourier (-n) t • F u t) =
      ∫ t : X, UnitAddTorus.mFourier (-n) t * f (fun j => (r t j : ℝ)) := by
    apply integral_congr_ae
    filter_upwards [hRepr] with t ht
    rw [ht, smul_eq_mul]
  rw [hReplace, UnitAddTorus.integral_preimage _ (0 : Fin 3 → ℝ)]
  have hCell : {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc ((0 : Fin 3 → ℝ) j) ((0 : Fin 3 → ℝ) j + 1)} =ᵐ[volume]
      Icc (0 : Fin 3 → ℝ) 1 := by
    rw [volume_pi]
    have he : {x : Fin 3 → ℝ | ∀ j, x j ∈ Ioc ((0 : Fin 3 → ℝ) j) ((0 : Fin 3 → ℝ) j + 1)} =
        univ.pi (fun j => Ioc ((0 : Fin 3 → ℝ) j) ((0 : Fin 3 → ℝ) j + 1)) := by
      ext x
      simp
    rw [he]
    simpa only [Pi.zero_apply, Pi.one_apply, zero_add] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := (0 : Fin 3 → ℝ)) (g := 1))
  let S : Set (Fin 3 → ℝ) := {x | ∀ j, x j ∈ Ioc ((0 : Fin 3 → ℝ) j) ((0 : Fin 3 → ℝ) j + 1)}
  have hMeas : MeasurableSet S := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  calc
    _ = ∫ x in S, wannierFiberPositionMode (-n) x * f x := by
      apply setIntegral_congr_fun hMeas
      intro x hx
      change UnitAddTorus.mFourier (-n) (fun j => (x j : UnitAddCircle)) *
        f (fun j => (r (fun i => (x i : UnitAddCircle)) j : ℝ)) =
          wannierFiberPositionMode (-n) x * f x
      rw [← wannier_fiber_position_mode_eq_torus]
      have hRepEq : (fun j => (r (fun i => (x i : UnitAddCircle)) j : ℝ)) = x := by
        let y : {x : Fin 3 → ℝ // ∀ j, x j ∈ Ioc ((0 : Fin 3 → ℝ) j) ((0 : Fin 3 → ℝ) j + 1)} := ⟨x, hx⟩
        let M := UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)
        change (M (M.symm y)).val = x
        rw [M.apply_symm_apply]
      rw [hRepEq]
    _ = _ := by rw [wannierFiberCubeCoefficient, setIntegral_congr_set hCell]

/-- Continuous multiplication by the physical potential on the unit cell. -/
noncomputable def wannierFourierPhysicalPotential (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    Lp ℂ 2 wannierFourierCellMeasure →L[ℂ] Lp ℂ 2 wannierFourierCellMeasure :=
  wannierCellMultiplier wannierFourierCellMeasure
    ⟨fun x => V (fun j => (x j : ℝ)), hV.comp (continuous_pi fun j =>
      continuous_subtype_val.comp (continuous_apply j))⟩

private lemma fiberPotential_restriction (V f : (Fin 3 → ℝ) → ℂ)
    (hV : Continuous V) (hf : Continuous f) :
    wannierFourierPhysicalPotential V hV
        (wannierSmoothCellRestriction wannierFourierCellMeasure f hf) =
      wannierSmoothCellRestriction wannierFourierCellMeasure (fun x => V x * f x) (hV.mul hf) := by
  let μ := wannierFourierCellMeasure
  let u := wannierSmoothCellRestriction μ f hf
  have hu : u =ᵐ[μ] fun x => f (fun j => (x j : ℝ)) := by
    unfold u wannierSmoothCellRestriction
    exact ContinuousMap.coeFn_toLp _ _
  have hMul : wannierFourierPhysicalPotential V hV u =ᵐ[μ]
      fun x => V (fun j => (x j : ℝ)) * u x := by
    let a : C(Fin 3 → unitInterval, ℂ) :=
      ⟨fun x => V (fun j => (x j : ℝ)), hV.comp (continuous_pi fun j =>
        continuous_subtypeVal.comp (continuous_apply j))⟩
    have hMem : MemLp (fun x => a x * u x) 2 μ :=
      (Lp.memLp u).of_le_mul
        (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))
    exact MemLp.coeFn_toLp hMem
  have hProd : wannierSmoothCellRestriction μ (fun x => V x * f x) (hV.mul hf) =ᵐ[μ]
      fun x => V (fun j => (x j : ℝ)) * f (fun j => (x j : ℝ)) := by
    unfold wannierSmoothCellRestriction
    exact ContinuousMap.coeFn_toLp _ _
  apply Lp.ext
  filter_upwards [hu, hMul, hProd] with x hx hmx hp
  rw [hmx, hp, hx]

/-- Fourier transform identifies the joint closure of the physical smooth
Schrödinger graph with the closure of the finite polynomial coefficient graph.
The potential on coefficients is the transport of physical multiplication.
The equivalence acts by Fourier transform on each of the graph coordinates. -/
theorem wannier_physical_core_fourier_joint_graph
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    let E := Lp ℂ 2 wannierFourierCellMeasure
    ∃ e : E ≃ₗᵢ[ℂ] WannierFiberCoefficients,
      let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V hV)
      let Dc := wannierSchrodingerGraphDomain
        (wannierPeriodicSchrodingerCore wannierFourierCellMeasure V hV)
      let Df := wannierSchrodingerGraphDomain (range (wannierFiberModeGraph Vc))
      ∃ J : Dc ≃L[ℂ] Df, ∀ z : Dc,
        (J z).val = (e z.val.1, (fun j => e (z.val.2.1 j), e z.val.2.2)) := by
  intro E
  obtain ⟨e, hCoeff, hBasis⟩ := wannier_fiber_cube_fourier_coordinates
  let E' := WannierFiberCoefficients
  let ec := e.toContinuousLinearEquiv
  let Vc : E' →L[ℂ] E' := ec.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V hV)
  let F : WannierSchrodingerGraph E ≃L[ℂ] WannierSchrodingerGraph E' :=
    ec.prodCongr ((ContinuousLinearEquiv.piCongrRight fun _ : Fin 3 => ec).prodCongr ec)
  let C := wannierPeriodicSchrodingerCore wannierFourierCellMeasure V hV
  let Df := wannierSchrodingerGraphDomain (range (wannierFiberModeGraph Vc))
  let Dc := wannierSchrodingerGraphDomain C
  let L := Submodule.span ℂ C
  let R := L.map F.toLinearEquiv.toLinearMap
  have hCore (z : WannierSchrodingerGraph E) (hz : z ∈ C) : F z ∈ Df := by
    obtain ⟨f, hf, hp, rfl⟩ := hz
    apply (wannier_fourier_joint_graph_iff Vc _).mpr
    constructor
    · intro j n
      change e (wannierSmoothCellRestriction wannierFourierCellMeasure (wannierSmoothMomentum j f) _) n =
        wannierFiberModeMomentum n j * e
          (wannierSmoothCellRestriction wannierFourierCellMeasure f hf.continuous) n
      rw [hCoeff, hCoeff, wannier_fiber_cube_coefficient_momentum f (hf.of_le (by norm_num)) hp]
    · intro n
      have hMul : Vc (e (wannierSmoothCellRestriction wannierFourierCellMeasure f hf.continuous)) =
          e (wannierSmoothCellRestriction wannierFourierCellMeasure
            (fun x => V x * f x) (hV.mul hf.continuous)) := by
        change e (wannierFourierPhysicalPotential V hV
          (ec.symm (ec (wannierSmoothCellRestriction wannierFourierCellMeasure f hf.continuous)))) = _
        rw [ec.symm_apply_apply, fiberPotential_restriction]
      change (e (wannierSmoothCellRestriction wannierFourierCellMeasure
        (wannierSmoothSchrodinger V f) _) -
          Vc (e (wannierSmoothCellRestriction wannierFourierCellMeasure f hf.continuous))) n =
        wannierFiberModeEnergy n * e
          (wannierSmoothCellRestriction wannierFourierCellMeasure f hf.continuous) n
      rw [hMul]
      change e (wannierSmoothCellRestriction wannierFourierCellMeasure
        (wannierSmoothSchrodinger V f) _) n -
        e (wannierSmoothCellRestriction wannierFourierCellMeasure
          (fun x => V x * f x) (hV.mul hf.continuous)) n = _
      simp only [hCoeff, wannier_fiber_cube_coefficient_hamiltonian V f hV hf hp,
        add_sub_cancel_right]
  have hMode (n : Fin 3 → ℤ) : wannierFiberModeGraph Vc n ∈ R := by
    let f := wannierFiberPositionMode n
    obtain ⟨hf, hp⟩ := wannier_fiber_position_mode_smooth_periodic n
    have hM (j : Fin 3) : Continuous (wannierSmoothMomentum j f) :=
      (fiber_momentum_contDiff j hf).continuous
    have hH : Continuous (wannierSmoothSchrodinger V f) := by
      have hEq := funext (wannier_fiber_position_mode_hamiltonian V n)
      change wannierSmoothSchrodinger V f = _ at hEq
      rw [hEq]
      exact (continuous_const.mul hf.continuous).add (hV.mul hf.continuous)
    let z := (wannierSmoothCellRestriction wannierFourierCellMeasure f hf.continuous,
      (fun j => wannierSmoothCellRestriction wannierFourierCellMeasure (wannierSmoothMomentum j f) (hM j),
        wannierSmoothCellRestriction wannierFourierCellMeasure (wannierSmoothSchrodinger V f) hH))
    have hz : z ∈ C := ⟨f, hf, hp, rfl⟩
    have hOne : (F z).1 = (wannierFiberModeGraph Vc n).1 :=
      hBasis n hf.continuous
    have hF := (wannier_fourier_joint_graph_iff Vc (F z)).mp (hCore z hz)
    have hN := (wannier_fourier_joint_graph_iff Vc (wannierFiberModeGraph Vc n)).mp
      (Submodule.le_topologicalClosure
        (Submodule.span ℂ (range (wannierFiberModeGraph Vc)))
        (Submodule.subset_span (mem_range_self n)))
    have hEqual : F z = wannierFiberModeGraph Vc n := by
      apply Prod.ext hOne
      apply Prod.ext
      · funext j
        apply lp.ext
        funext m
        change (F z).2.1 j m = (wannierFiberModeGraph Vc n).2.1 j m
        rw [hF.1 j m, hN.1 j m, hOne]
      · apply lp.ext
        funext m
        change (F z).2.2 m = (wannierFiberModeGraph Vc n).2.2 m
        have hEq : (F z).2.2 m - Vc (F z).1 m =
            (wannierFiberModeGraph Vc n).2.2 m - Vc (wannierFiberModeGraph Vc n).1 m := by
          change ((F z).2.2 - Vc (F z).1) m =
            ((wannierFiberModeGraph Vc n).2.2 - Vc (wannierFiberModeGraph Vc n).1) m
          rw [hF.2 m, hN.2 m, hOne]
        rw [hOne] at hEq
        exact sub_left_injective hEq
    exact Submodule.mem_map.mpr ⟨z, Submodule.subset_span hz, hEqual⟩
  have hSpan : Submodule.span ℂ (range (wannierFiberModeGraph Vc)) ≤ R :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hMode n)
  have hUpper : R ≤ Df := by
    change (Submodule.span ℂ C).map _ ≤ _
    rw [Submodule.map_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨v, hv, rfl⟩; exact hCore v hv)
  have hR : R.topologicalClosure = Df := le_antisymm
    (Submodule.topologicalClosure_minimal _ hUpper (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono hSpan)
  have hGraph : Dc.map F.toLinearEquiv.toLinearMap = Df := by
    rw [← hR]
    apply SetLike.coe_injective
    change F '' closure (L : Set (WannierSchrodingerGraph E)) =
      closure (F '' (L : Set (WannierSchrodingerGraph E)))
    exact (F.toHomeomorph.isClosedMap.closure_image_eq_of_continuous F.continuous _).symm
  exact ⟨e, F.ofSubmodules Dc Df hGraph, fun z => rfl⟩

private lemma fourier_graph_first_injective
    (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients) :
    Function.Injective (wannierSchrodingerInclusion (range (wannierFiberModeGraph V))) := by
  intro u v h
  apply Subtype.ext
  have hu := (wannier_fourier_joint_graph_iff V u.val).mp u.property
  have hv := (wannier_fourier_joint_graph_iff V v.val).mp v.property
  change u.val.1 = v.val.1 at h
  apply Prod.ext h
  apply Prod.ext
  · funext j
    apply lp.ext
    funext n
    change u.val.2.1 j n = v.val.2.1 j n
    rw [hu.1 j n, hv.1 j n, h]
  · apply lp.ext
    funext n
    change u.val.2.2 n = v.val.2.2 n
    have hh : u.val.2.2 n - V u.val.1 n = v.val.2.2 n - V v.val.1 n := by
      change (u.val.2.2 - V u.val.1) n = (v.val.2.2 - V v.val.1) n
      rw [hu.2 n, hv.2 n, h]
    rw [h] at hh
    exact sub_left_injective hh

set_option maxHeartbeats 2000000 in
/-- The free resolvent coordinates at real momentum parametrize the same
closed joint Fourier graph. The inclusion and the full Hamiltonian
intertwine with their bounded representatives on the coefficient space. -/
theorem wannier_fourier_joint_graph_resolvent_coordinates
    (V : WannierFiberCoefficients →L[ℂ] WannierFiberCoefficients)
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m) :
    let core := range (wannierFiberModeGraph V)
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core) (fun j => (k j : ℂ))
    let Jf := wannierPeriodicFreeInclusion k m hm
    let Hf := 1 - (m : ℂ) • Jf + V ∘L Jf
    ∃ S : D ≃L[ℂ] WannierFiberCoefficients,
      ∀ v : D, J v = Jf (S v) ∧ H v = Hf (S v) := by
  intro core D J H Jf Hf
  let E := WannierFiberCoefficients
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let L (n : Fin 3 → ℤ) (j : Fin 3) := 2 * Real.pi * (n j : ℝ)
  let e0 (n : Fin 3 → ℤ) := ∑ j, (L n j)^2
  let d (n : Fin 3 → ℤ) := m + wannierPeriodicFreeEnergy k n
  let K := ∑ j, (k j)^2
  let M := 2 + (1 + 2 * K) / m
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEnergy (n : Fin 3 → ℤ) : 0 ≤ wannierPeriodicFreeEnergy k n :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd (n : Fin 3 → ℤ) : 0 < d n := by
    dsimp only [d]
    linarith [hEnergy n]
  have hdm (n : Fin 3 → ℤ) : m ≤ d n := le_add_of_nonneg_right (hEnergy n)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE0 (n : Fin 3 → ℤ) : e0 n ≤ 2 * wannierPeriodicFreeEnergy k n + 2 * K := by
    calc
      _ ≤ ∑ j, (2 * (L n j + k j)^2 + 2 * (k j)^2) :=
        Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (L n j + 2 * k j)]
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, L, K, wannierPeriodicFreeEnergy]
  have hC (n : Fin 3 → ℤ) : 1 + 2 * K ≤ ((1 + 2 * K) / m) * d n := by
    calc
      _ = ((1 + 2 * K) / m) * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdm n) (by positivity)
  have hMomentumNorm (j : Fin 3) (n : Fin 3 → ℤ) : ‖((L n j / d n : ℝ) : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hd n), div_le_iff₀ (hd n)]
    have hOne : |L n j| ≤ (L n j)^2 + 1 := by
      nlinarith [sq_abs (L n j), sq_nonneg (|L n j| - 1), abs_nonneg (L n j)]
    have hSq : (L n j)^2 ≤ e0 n :=
      Finset.single_le_sum (fun i _ => sq_nonneg (L n i)) (Finset.mem_univ j)
    have hh := hE0 n
    have hβ : wannierPeriodicFreeEnergy k n ≤ d n := by dsimp [d]; linarith
    calc
      _ ≤ 2 * d n + (1 + 2 * K) := by linarith
      _ ≤ 2 * d n + ((1 + 2 * K) / m) * d n := add_le_add_right (hC n) (2 * d n)
      _ = _ := by dsimp [M]; ring
  have hEnergyNorm (n : Fin 3 → ℤ) : ‖((e0 n / d n : ℝ) : ℂ)‖ ≤ M := by
    have he0 : 0 ≤ e0 n := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Complex.norm_of_nonneg (div_nonneg he0 (hd n).le), div_le_iff₀ (hd n)]
    have hβ : wannierPeriodicFreeEnergy k n ≤ d n := by dsimp [d]; linarith
    calc
      _ ≤ 2 * d n + (1 + 2 * K) := by linarith [hE0 n]
      _ ≤ 2 * d n + ((1 + 2 * K) / m) * d n := add_le_add_right (hC n) (2 * d n)
      _ = _ := by dsimp [M]; ring
  let Dj (j : Fin 3) := wannierFourierDiagonal (fun n => ((L n j / d n : ℝ) : ℂ)) M hM (hMomentumNorm j)
  let D0 := wannierFourierDiagonal (fun n => ((e0 n / d n : ℝ) : ℂ)) M hM hEnergyNorm
  let A : D →L[ℂ] E := (m : ℂ) • J + H - V.comp J
  have hJf (u : E) (n : Fin 3 → ℤ) : Jf u n = ((d n)⁻¹ : ℝ) * u n := by
    simp only [Jf, d, wannierPeriodicFreeInclusion, wannier_fourier_diagonal_apply]
  have hE0C (n : Fin 3 → ℤ) : (e0 n : ℂ) = wannierFiberModeEnergy n := by
    simp only [e0, Complex.ofReal_sum, Complex.ofReal_pow, wannierFiberModeEnergy,
      wannierFiberModeMomentum, L]
  have hDisp (n : Fin 3 → ℤ) :
      (wannierPeriodicFreeEnergy k n : ℂ) = wannierFiberModeEnergy n +
        ∑ j, ((2 * (k j : ℂ)) * wannierFiberModeMomentum n j + (k j : ℂ)^2) := by
    simp only [wannierPeriodicFreeEnergy, wannierFiberModeEnergy, wannierFiberModeMomentum,
      Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hEval (v : D) (n : Fin 3 → ℤ) : A v n = (d n : ℂ) * J v n := by
    have hGraph := (wannier_fourier_joint_graph_iff V v.val).mp v.property
    have he := hGraph.2 n
    simp only [lp.coeFn_sub, Pi.sub_apply] at he
    have hSum :
        (∑ j, ((2 * (k j : ℂ)) * v.val.2.1 j n + (k j : ℂ)^2 * v.val.1 n)) =
          (∑ j, ((2 * (k j : ℂ)) * wannierFiberModeMomentum n j + (k j : ℂ)^2)) * v.val.1 n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hGraph.1 j n]
      ring
    change ((m : ℂ) • v.val.1 + (v.val.2.2 +
      ∑ j, ((2 * (k j : ℂ)) • v.val.2.1 j + (k j : ℂ)^2 • v.val.1)) - V v.val.1) n =
        (d n : ℂ) * v.val.1 n
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sum, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hSum, d, Complex.ofReal_add, hDisp]
    linear_combination he
  have hInjective : Function.Injective A := by
    intro u v h
    apply fourier_graph_first_injective V
    apply lp.ext
    funext n
    change J u n = J v n
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hd n).ne')
    rw [← hEval u n, ← hEval v n, h]
  have hSurjective : Function.Surjective A := by
    intro u
    let z : WannierSchrodingerGraph E := (Jf u, (fun j => Dj j u, D0 u + V (Jf u)))
    have hz : z ∈ D := by
      apply (wannier_fourier_joint_graph_iff V z).mpr
      constructor
      · intro j n
        change Dj j u n = wannierFiberModeMomentum n j * Jf u n
        simp only [Dj, wannier_fourier_diagonal_apply, hJf, Complex.ofReal_div,
          Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, L, wannierFiberModeMomentum, mul_assoc]
      · intro n
        change (D0 u + V (Jf u) - V (Jf u)) n = wannierFiberModeEnergy n * Jf u n
        rw [add_sub_cancel_right]
        simp only [D0, wannier_fourier_diagonal_apply, hJf, Complex.ofReal_div, hE0C,
          Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_assoc]
    refine ⟨⟨z, hz⟩, ?_⟩
    apply lp.ext
    funext n
    rw [hEval]
    change (d n : ℂ) * Jf u n = u n
    rw [hJf, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd n).ne'),
      one_mul]
  let S := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hInjective)
    (LinearMap.range_eq_top.mpr hSurjective)
  have hFirst (v : D) : J v = Jf (S v) := by
    apply lp.ext
    funext n
    change J v n = Jf (A v) n
    rw [hJf, hEval, Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd n).ne'), one_mul]
  refine ⟨S, fun v => ⟨hFirst v, ?_⟩⟩
  change H v = A v - (m : ℂ) • Jf (S v) + V (Jf (S v))
  rw [← hFirst v]
  change H v = ((m : ℂ) • J v + H v - V (J v)) - (m : ℂ) • J v + V (J v)
  abel

/-- Fourier resolvent coordinates intertwine inclusion and the entire real
Bloch Hamiltonian on the actual periodic joint graph. One Fourier transform
is used for every momentum, while the graph equivalence may depend on it. -/
theorem wannier_physical_fiber_resolvent_coordinates
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    let μ := wannierFourierCellMeasure
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core) (wannierSchrodingerMomentum core)
    ∃ e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] WannierFiberCoefficients,
      let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V hV)
      ∀ (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m),
        let Jf := wannierPeriodicFreeInclusion k m hm
        let Hf := 1 - (m : ℂ) • Jf + Vc ∘L Jf
        ∃ S : D ≃L[ℂ] WannierFiberCoefficients,
          ∀ v : D, e (J v) = Jf (S v) ∧ e (H (fun i => (k i : ℂ)) v) = Hf (S v) := by
  intro μ core D J H
  obtain ⟨e, R, hR⟩ := wannier_physical_core_fourier_joint_graph V hV
  refine ⟨e, ?_⟩
  intro Vc k m hm Jf Hf
  obtain ⟨S, hS⟩ := wannier_fourier_joint_graph_resolvent_coordinates Vc k m hm
  refine ⟨R.trans S, fun v => ⟨?_, ?_⟩⟩
  · have hv := (hS (R v)).1
    change (R v).val.1 = Jf (S (R v)) at hv
    rw [hR v] at hv
    exact hv
  · have hv := (hS (R v)).2
    change (R v).val.2.2 + (∑ j, ((2 * (k j : ℂ)) • (R v).val.2.1 j +
      (k j : ℂ)^2 • (R v).val.1)) = Hf (S (R v)) at hv
    rw [hR v] at hv
    change e (v.val.2.2 + (∑ j, ((2 * (k j : ℂ)) • v.val.2.1 j +
      (k j : ℂ)^2 • v.val.1))) = Hf (S (R v))
    simpa only [map_add, map_sum, map_smul] using hv

end Coelestis.SolidElectronic
