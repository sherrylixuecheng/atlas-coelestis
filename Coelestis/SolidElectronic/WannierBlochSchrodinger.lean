import Coelestis.SolidElectronic.WannierBlochPhase
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# BS-15 · Reciprocal shifts on a closed Schrödinger graph domain

The common domain is the closure of the joint graph of the wavefunction,
its three momenta, and the zero-momentum Hamiltonian. Reciprocal shifts
act triangularly on these coordinates, so their bounded extensions are
obtained by restriction of an ambient continuous linear equivalence.
For the periodic Schrödinger Bloch fibers see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Set
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Function, momentum, and Hamiltonian coordinates of the joint graph. -/
abbrev WannierSchrodingerGraph (E : Type*) := E × ((Fin 3 → E) × E)

/-- The triangular operator induced on graph coordinates by reciprocal
translation in coordinate `k`. Its action on the wavefunction is `T`. -/
def wannierSchrodingerShift (k : Fin 3) (a : ℂ) (T : E ≃L[ℂ] E)
    (v : WannierSchrodingerGraph E) : WannierSchrodingerGraph E :=
  (T v.1, (fun j => T (v.2.1 j - (if j = k then a else 0) • v.1),
    T (v.2.2 - (2 * a) • v.2.1 k + a^2 • v.1)))

private lemma schrodingerShift_inverse (k : Fin 3) (a : ℂ) (T : E ≃L[ℂ] E)
    (v : WannierSchrodingerGraph E) :
    wannierSchrodingerShift k (-a) T.symm (wannierSchrodingerShift k a T v) = v := by
  refine Prod.ext (T.symm_apply_apply _) (Prod.ext ?_ ?_)
  · funext j
    change T.symm (T (v.2.1 j - (if j = k then a else 0) • v.1) -
      (if j = k then -a else 0) • T v.1) = v.2.1 j
    simp only [map_sub, map_smul, T.symm_apply_apply]
    split_ifs <;> simp <;> module
  · change T.symm (T (v.2.2 - (2 * a) • v.2.1 k + a^2 • v.1) -
      (2 * (-a)) • T (v.2.1 k - (if k = k then a else 0) • v.1) +
      (-a)^2 • T v.1) = v.2.2
    simp only [map_add, map_sub, map_smul, T.symm_apply_apply, if_true]
    module

private lemma schrodingerShift_continuous (k : Fin 3) (a : ℂ) (T : E ≃L[ℂ] E) :
    Continuous (wannierSchrodingerShift k a T) := by
  apply (T.continuous.comp continuous_fst).prodMk
  refine (continuous_pi (fun j => T.continuous.comp ?_)).prodMk (T.continuous.comp ?_)
  · exact ((continuous_apply j).comp continuous_snd.fst).sub
      (continuous_const.smul continuous_fst)
  · exact (continuous_snd.snd.sub (continuous_const.smul
      ((continuous_apply k).comp continuous_snd.fst))).add (continuous_const.smul continuous_fst)

/-- In the ambient product the reciprocal shift has inverse with opposite
momentum and inverse cell multiplier. -/
noncomputable def wannierSchrodingerShiftEquiv (k : Fin 3) (a : ℂ) (T : E ≃L[ℂ] E) :
    WannierSchrodingerGraph E ≃L[ℂ] WannierSchrodingerGraph E where
  toFun := wannierSchrodingerShift k a T
  invFun := wannierSchrodingerShift k (-a) T.symm
  map_add' := by
    intro v w
    refine Prod.ext (map_add T _ _) (Prod.ext ?_ ?_)
    · funext j
      simp only [wannierSchrodingerShift, Prod.snd_add, Prod.fst_add, Pi.add_apply,
        smul_add, map_add, map_sub]
      abel
    · simp only [wannierSchrodingerShift, Prod.snd_add, Prod.fst_add, Pi.add_apply,
        smul_add, map_add, map_sub]
      abel
  map_smul' := by
    intro b v
    refine Prod.ext (map_smul T _ _) (Prod.ext ?_ ?_)
    · funext j
      simp only [wannierSchrodingerShift, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
        smul_sub, map_sub, map_smul, RingHom.id_apply]
      module
    · simp only [wannierSchrodingerShift, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
        smul_sub, smul_add, map_add, map_sub, map_smul, RingHom.id_apply]
      module
  left_inv := schrodingerShift_inverse k a T
  right_inv v := by simpa only [neg_neg, ContinuousLinearEquiv.symm_symm] using
    schrodingerShift_inverse k (-a) T.symm v
  continuous_toFun := schrodingerShift_continuous k a T
  continuous_invFun := schrodingerShift_continuous k (-a) T.symm

/-- The common Banach domain is the closure of the linear span of the
joint graph on the smooth core. -/
noncomputable def wannierSchrodingerGraphDomain (core : Set (WannierSchrodingerGraph E)) :
    Submodule ℂ (WannierSchrodingerGraph E) :=
  (Submodule.span ℂ core).topologicalClosure

/-- A reciprocal shift that permutes the core graphs extends to a bounded
equivalence on the common closed graph domain. -/
theorem wannier_schrodinger_shift_closure (core : Set (WannierSchrodingerGraph E))
    (k : Fin 3) (a : ℂ) (T : E ≃L[ℂ] E)
    (hCore : wannierSchrodingerShift k a T '' core = core) :
    ∃ S : wannierSchrodingerGraphDomain core ≃L[ℂ] wannierSchrodingerGraphDomain core,
      ∀ v : wannierSchrodingerGraphDomain core, (S v).val = wannierSchrodingerShift k a T v.val := by
  let e := wannierSchrodingerShiftEquiv k a T
  let D := wannierSchrodingerGraphDomain core
  have hMap : D.map e.toLinearEquiv.toLinearMap = D := by
    have hSpan : (Submodule.span ℂ core).map e.toLinearEquiv.toLinearMap = Submodule.span ℂ core := by
      rw [Submodule.map_span]
      exact congrArg (Submodule.span ℂ) hCore
    apply SetLike.coe_injective
    change e.toHomeomorph '' closure (↑(Submodule.span ℂ core) : Set _) =
      closure (↑(Submodule.span ℂ core) : Set _)
    rw [← e.toHomeomorph.isClosedMap.closure_image_eq_of_continuous e.continuous]
    exact congrArg closure (congrArg (fun p : Submodule ℂ (WannierSchrodingerGraph E) =>
      (p : Set (WannierSchrodingerGraph E))) hSpan)
  exact ⟨e.ofSubmodules D D hMap, fun v => rfl⟩

/-- The L² inclusion coordinate on the common graph domain. -/
noncomputable def wannierSchrodingerInclusion (core : Set (WannierSchrodingerGraph E)) :
    wannierSchrodingerGraphDomain core →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E ((Fin 3 → E) × E)).comp (wannierSchrodingerGraphDomain core).subtypeL

/-- The momentum coordinate on the common graph domain. -/
noncomputable def wannierSchrodingerMomentum (core : Set (WannierSchrodingerGraph E)) (k : Fin 3) :
    wannierSchrodingerGraphDomain core →L[ℂ] E :=
  (ContinuousLinearMap.proj k : (Fin 3 → E) →L[ℂ] E).comp
    ((ContinuousLinearMap.fst ℂ (Fin 3 → E) E).comp
      ((ContinuousLinearMap.snd ℂ E ((Fin 3 → E) × E)).comp (wannierSchrodingerGraphDomain core).subtypeL))

/-- The zero-momentum Hamiltonian coordinate on the common graph domain. -/
noncomputable def wannierSchrodingerHamiltonian (core : Set (WannierSchrodingerGraph E)) :
    wannierSchrodingerGraphDomain core →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ (Fin 3 → E) E).comp
    ((ContinuousLinearMap.snd ℂ E ((Fin 3 → E) × E)).comp (wannierSchrodingerGraphDomain core).subtypeL)

/-- Scalar plane wave for a reciprocal translation in coordinate `k`. -/
noncomputable def wannierReciprocalWave (k : Fin 3) (a : ℂ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp ((-a * I) * (x k : ℂ))

/-- The differential operator `-i ∂ⱼ` on smooth functions of position. -/
noncomputable def wannierSmoothMomentum (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) : ℂ :=
  -I * fderiv ℝ f x (Pi.single j 1)

/-- The zero-momentum Schrödinger differential expression with potential `V`. -/
noncomputable def wannierSmoothSchrodinger (V f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) : ℂ :=
  (∑ j, wannierSmoothMomentum j (wannierSmoothMomentum j f) x) + V x * f x

private lemma reciprocalWave_smooth (k : Fin 3) (a : ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (wannierReciprocalWave k a) := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)
  show ContDiff ℝ n (fun x => Complex.exp ((-a * I) * L x))
  exact Complex.contDiff_exp.comp (contDiff_const.mul L.contDiff)

private lemma smoothMomentum_contDiff (j : Fin 3) {f : (Fin 3 → ℝ) → ℂ}
    {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (wannierSmoothMomentum j f) := by
  let e : Fin 3 → ℝ := Pi.single j 1
  let L := ContinuousLinearMap.apply ℝ ℂ e
  have hD : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right hmn
  have hEval : ContDiff ℝ m (L ∘ fderiv ℝ f) := L.contDiff.comp hD
  change ContDiff ℝ m (fun x => -I * (L ∘ fderiv ℝ f) x)
  exact (contDiff_const (c := -I)).mul hEval

private lemma reciprocalWave_fderiv (k j : Fin 3) (a : ℂ) (x : Fin 3 → ℝ) :
    fderiv ℝ (wannierReciprocalWave k a) x (Pi.single j 1) =
      wannierReciprocalWave k a x * (-a * I) * (if j = k then 1 else 0) := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)
  have hL : ∀ y, L y = (y k : ℂ) := fun _ => rfl
  have h := ((L.hasFDerivAt (x := x)).const_mul (-a * I)).cexp.fderiv
  change fderiv ℝ (wannierReciprocalWave k a) x = _ at h
  rw [h]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hL]
  by_cases hj : j = k
  · subst j
    simp [wannierReciprocalWave]
  · simp [hj, Pi.single_eq_of_ne hj]

/-- A plane wave lowers the translated component of `-i∇` by its
reciprocal momentum. -/
theorem wannier_smooth_momentum_reciprocal_shift (k j : Fin 3) (a : ℂ)
    (f : (Fin 3 → ℝ) → ℂ) (hf : Differentiable ℝ f) (x : Fin 3 → ℝ) :
    wannierSmoothMomentum j (fun y => wannierReciprocalWave k a y * f y) x =
      wannierReciprocalWave k a x *
        (wannierSmoothMomentum j f x - (if j = k then a else 0) * f x) := by
  unfold wannierSmoothMomentum
  rw [fderiv_fun_mul (((reciprocalWave_smooth k a 1).differentiable one_ne_zero) x) (hf x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    reciprocalWave_fderiv]
  by_cases h : j = k
  · simp only [if_pos h, mul_one]
    have hI : (-I : ℂ) * (-a * I) = -a := by
      calc
        _ = a * (I * I) := by ring
        _ = _ := by rw [I_mul_I, mul_neg_one]
    linear_combination (wannierReciprocalWave k a x * f x) * hI
  · simp [h] <;> ring

private lemma smoothMomentum_sub_constMul (j : Fin 3) (a : ℂ)
    {f g : (Fin 3 → ℝ) → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Fin 3 → ℝ) :
    wannierSmoothMomentum j (fun y => f y - a * g y) x =
      wannierSmoothMomentum j f x - a * wannierSmoothMomentum j g x := by
  unfold wannierSmoothMomentum
  rw [fderiv_fun_sub (hf x) ((hg x).const_mul a), fderiv_const_mul (hg x)]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The second-order shift formula for the Schrödinger expression is
obtained by applying the first-order product rule twice. -/
theorem wannier_smooth_schrodinger_reciprocal_shift (k : Fin 3) (a : ℂ)
    (V f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ) :
    wannierSmoothSchrodinger V (fun y => wannierReciprocalWave k a y * f y) x =
      wannierReciprocalWave k a x *
        (wannierSmoothSchrodinger V f x - (2*a) * wannierSmoothMomentum k f x + a^2 * f x) := by
  have hf' : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hP (j : Fin 3) : Differentiable ℝ (wannierSmoothMomentum j f) :=
    (smoothMomentum_contDiff j hf (m := 1) (by norm_num)).differentiable one_ne_zero
  have hSq (j : Fin 3) :
      wannierSmoothMomentum j
          (wannierSmoothMomentum j (fun y => wannierReciprocalWave k a y * f y)) x =
        wannierReciprocalWave k a x *
          (wannierSmoothMomentum j (wannierSmoothMomentum j f) x -
            (2 * (if j = k then a else 0)) * wannierSmoothMomentum j f x +
            (if j = k then a else 0)^2 * f x) := by
    let b := if j = k then a else 0
    have h := funext (wannier_smooth_momentum_reciprocal_shift k j a f hf')
    rw [h, wannier_smooth_momentum_reciprocal_shift k j a
      (fun y => wannierSmoothMomentum j f y - b * f y)
      ((hP j).sub (hf'.const_mul b)), smoothMomentum_sub_constMul j b (hP j) hf']
    change wannierReciprocalWave k a x *
      (wannierSmoothMomentum j (wannierSmoothMomentum j f) x -
        b * wannierSmoothMomentum j f x - b * (wannierSmoothMomentum j f x - b * f x)) = _
    ring
  simp only [wannierSmoothSchrodinger, hSq, Fin.sum_univ_three]
  fin_cases k <;> simp <;> ring

private lemma reciprocalWave_periodic (n : ℤ) (k j : Fin 3) (x : Fin 3 → ℝ) :
    wannierReciprocalWave k ((n : ℂ) * (2 * Real.pi)) (x + Pi.single j 1) =
      wannierReciprocalWave k ((n : ℂ) * (2 * Real.pi)) x := by
  by_cases h : k = j
  · subst j
    unfold wannierReciprocalWave
    simp only [Pi.add_apply, Pi.single_eq_same, ofReal_add, ofReal_one]
    rw [show (-((n : ℂ) * (2 * Real.pi)) * I) * ((x k : ℂ) + 1) =
        (-((n : ℂ) * (2 * Real.pi)) * I) * (x k : ℂ) + (-n : ℤ) * (2 * Real.pi * I) by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [wannierReciprocalWave, Pi.single_eq_of_ne h]

/-- Restriction of a continuous full-space wavefunction to a compact cell,
as an L² class. -/
noncomputable def wannierSmoothCellRestriction (μ : Measure (Fin 3 → unitInterval))
    [IsFiniteMeasure μ] (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ
    ⟨fun x => f (fun j => (x j : ℝ)), hf.comp (continuous_pi fun j =>
      continuous_subtype_val.comp (continuous_apply j))⟩

private lemma smoothCellRestriction_ae (μ : Measure (Fin 3 → unitInterval))
    [IsFiniteMeasure μ] (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) :
    wannierSmoothCellRestriction μ f hf =ᵐ[μ] fun x => f (fun j => (x j : ℝ)) :=
  ContinuousMap.coeFn_toLp μ _

private lemma smoothSchrodinger_continuous (V f : (Fin 3 → ℝ) → ℂ)
    (hV : Continuous V) (hf : ContDiff ℝ 2 f) : Continuous (wannierSmoothSchrodinger V f) := by
  unfold wannierSmoothSchrodinger
  exact (continuous_finsetSum _ fun j _ =>
    (smoothMomentum_contDiff j
      (smoothMomentum_contDiff j hf (m := 1) (by norm_num)) (m := 0) (by norm_num)).continuous).add
    (hV.mul hf.continuous)

/-- The graph data on the smooth periodic core of the unit cell. -/
noncomputable def wannierPeriodicSchrodingerCore (μ : Measure (Fin 3 → unitInterval))
    [IsFiniteMeasure μ] (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) :
    Set (WannierSchrodingerGraph (Lp ℂ 2 μ)) :=
  {v | ∃ (f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ 2 f),
    (∀ j x, f (x + Pi.single j 1) = f x) ∧
    v = (wannierSmoothCellRestriction μ f hf.continuous,
      (fun j => wannierSmoothCellRestriction μ (wannierSmoothMomentum j f)
        (smoothMomentum_contDiff j hf (m := 1) (by norm_num)).continuous,
      wannierSmoothCellRestriction μ (wannierSmoothSchrodinger V f)
        (smoothSchrodinger_continuous V f hV hf)))}

private lemma cellPhase_single_ae (μ : Measure (Fin 3 → unitInterval))
    (k : Fin 3) (a : ℂ) (u : Lp ℂ 2 μ) :
    wannierCellBlochPhase μ wannierUnitCubeCoordinates (-Pi.single k a) u =ᵐ[μ]
      fun x => wannierReciprocalWave k a (fun j => (x j : ℝ)) * u x := by
  filter_upwards [wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates (-Pi.single k a) u]
    with x hx
  rw [hx]
  have hSum : (∑ j, (-(Pi.single k a : Fin 3 → ℂ)) j * (I * (wannierUnitCubeCoordinates j x : ℂ))) =
      (-a * I) * (x k : ℝ) := by
    rw [Finset.sum_eq_single k]
    · simp [wannierUnitCubeCoordinates, mul_assoc] <;> ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hSum] <;> rfl

private lemma cellTranslation_ae (μ : Measure (Fin 3 → unitInterval)) (k : Fin 3)
    (u : Lp ℂ 2 μ) :
    wannierCellBlochTranslation μ wannierUnitCubeCoordinates k u =ᵐ[μ]
      fun x => wannierReciprocalWave k (2 * Real.pi) (fun j => (x j : ℝ)) * u x :=
  cellPhase_single_ae μ k (2 * Real.pi) u

private lemma cellTranslation_symm_ae (μ : Measure (Fin 3 → unitInterval)) (k : Fin 3)
    (u : Lp ℂ 2 μ) :
    (wannierCellBlochTranslation μ wannierUnitCubeCoordinates k).symm u =ᵐ[μ]
      fun x => wannierReciprocalWave k (-(2 * Real.pi)) (fun j => (x j : ℝ)) * u x := by
  change wannierCellBlochPhase μ wannierUnitCubeCoordinates (-(-Pi.single k (2 * (Real.pi : ℂ)))) u
    =ᵐ[μ] _
  have he : -(Pi.single k (-(2 * (Real.pi : ℂ))) : Fin 3 → ℂ) =
      -(-(Pi.single k (2 * (Real.pi : ℂ)) : Fin 3 → ℂ)) := by
    funext j
    by_cases h : j = k
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [← he]
  exact cellPhase_single_ae μ k _ u

set_option maxHeartbeats 800000 in
private lemma smoothCore_maps (μ : Measure (Fin 3 → unitInterval)) [IsFiniteMeasure μ]
    (k : Fin 3) (n : ℤ) (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V)
    (T : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ u : Lp ℂ 2 μ, T u =ᵐ[μ] fun x =>
      wannierReciprocalWave k ((n : ℂ) * (2 * Real.pi)) (fun j => (x j : ℝ)) * u x) :
    MapsTo (wannierSchrodingerShift k ((n : ℂ) * (2 * Real.pi)) T)
      (wannierPeriodicSchrodingerCore μ V hV) (wannierPeriodicSchrodingerCore μ V hV) := by
  let a : ℂ := (n : ℂ) * (2 * Real.pi)
  rintro v ⟨f, hf, hfper, rfl⟩
  let g := fun y => wannierReciprocalWave k a y * f y
  have hg : ContDiff ℝ 2 g := (reciprocalWave_smooth k a 2).mul hf
  refine ⟨g, hg, fun j x => ?_, ?_⟩
  · dsimp only [g, a]
    rw [reciprocalWave_periodic, hfper]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Lp.ext
    change T (wannierSmoothCellRestriction μ f hf.continuous) =ᵐ[μ] wannierSmoothCellRestriction μ g hg.continuous
    filter_upwards [hT (wannierSmoothCellRestriction μ f hf.continuous),
      smoothCellRestriction_ae μ f hf.continuous, smoothCellRestriction_ae μ g hg.continuous] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  · funext j
    let b : ℂ := if j = k then a else 0
    let fP := wannierSmoothCellRestriction μ (wannierSmoothMomentum j f)
      (smoothMomentum_contDiff j hf (m := 1) (by norm_num)).continuous
    let gP := wannierSmoothCellRestriction μ (wannierSmoothMomentum j g)
      (smoothMomentum_contDiff j hg (m := 1) (by norm_num)).continuous
    let u := wannierSmoothCellRestriction μ f hf.continuous
    apply Lp.ext
    change T (fP - b • u) =ᵐ[μ] gP
    filter_upwards [hT (fP - b • u), Lp.coeFn_sub fP (b • u), Lp.coeFn_smul b u,
      smoothCellRestriction_ae μ f hf.continuous,
      smoothCellRestriction_ae μ (wannierSmoothMomentum j f)
        (smoothMomentum_contDiff j hf (m := 1) (by norm_num)).continuous,
      smoothCellRestriction_ae μ (wannierSmoothMomentum j g)
        (smoothMomentum_contDiff j hg (m := 1) (by norm_num)).continuous] with x h₁ h₂ h₃ h₄ h₅ h₆
    let y : Fin 3 → ℝ := fun i => (x i : ℝ)
    change u x = f y at h₄
    change fP x = wannierSmoothMomentum j f y at h₅
    change gP x = wannierSmoothMomentum j g y at h₆
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hD : Differentiable ℝ f := hf.differentiable (by norm_num)
    change wannierReciprocalWave k a y * (wannierSmoothMomentum j f y - b * f y) =
      wannierSmoothMomentum j g y
    exact (wannier_smooth_momentum_reciprocal_shift k j a f hD y).symm
  · let u := wannierSmoothCellRestriction μ f hf.continuous
    let fP := wannierSmoothCellRestriction μ (wannierSmoothMomentum k f)
      (smoothMomentum_contDiff k hf (m := 1) (by norm_num)).continuous
    let fH := wannierSmoothCellRestriction μ (wannierSmoothSchrodinger V f) (smoothSchrodinger_continuous V f hV hf)
    let gH := wannierSmoothCellRestriction μ (wannierSmoothSchrodinger V g) (smoothSchrodinger_continuous V g hV hg)
    apply Lp.ext
    change T (fH - (2*a) • fP + a^2 • u) =ᵐ[μ] gH
    filter_upwards [hT (fH - (2*a) • fP + a^2 • u),
      Lp.coeFn_add (fH - (2*a) • fP) (a^2 • u), Lp.coeFn_sub fH ((2*a) • fP),
      Lp.coeFn_smul (2*a) fP, Lp.coeFn_smul (a^2) u,
      smoothCellRestriction_ae μ f hf.continuous,
      smoothCellRestriction_ae μ (wannierSmoothMomentum k f)
        (smoothMomentum_contDiff k hf (m := 1) (by norm_num)).continuous,
      smoothCellRestriction_ae μ (wannierSmoothSchrodinger V f) (smoothSchrodinger_continuous V f hV hf),
      smoothCellRestriction_ae μ (wannierSmoothSchrodinger V g) (smoothSchrodinger_continuous V g hV hg)]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    let y : Fin 3 → ℝ := fun i => (x i : ℝ)
    change u x = f y at h₆
    change fP x = wannierSmoothMomentum k f y at h₇
    change fH x = wannierSmoothSchrodinger V f y at h₈
    change gH x = wannierSmoothSchrodinger V g y at h₉
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change wannierReciprocalWave k a y *
        (wannierSmoothSchrodinger V f y - (2 * a) * wannierSmoothMomentum k f y + a ^ 2 * f y) =
      wannierSmoothSchrodinger V g y
    exact (wannier_smooth_schrodinger_reciprocal_shift k a V f hf y).symm

/-- The two reciprocal multipliers permute the actual core graphs of
`-Δ + V` on twice continuously differentiable periodic wavefunctions. -/
theorem wannier_periodic_schrodinger_core_shift (μ : Measure (Fin 3 → unitInterval)) [IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) (k : Fin 3) :
    wannierSchrodingerShift k (2 * Real.pi) (wannierCellBlochTranslation μ wannierUnitCubeCoordinates k) ''
      wannierPeriodicSchrodingerCore μ V hV = wannierPeriodicSchrodingerCore μ V hV := by
  let T := wannierCellBlochTranslation μ wannierUnitCubeCoordinates k
  have hp := smoothCore_maps μ k 1 V hV T (by simpa using cellTranslation_ae μ k)
  have hm := smoothCore_maps μ k (-1) V hV T.symm (by simpa using cellTranslation_symm_ae μ k)
  apply subset_antisymm
  · simpa using hp.image_subset
  · intro v hv
    refine ⟨wannierSchrodingerShift k (-(2 * Real.pi)) T.symm v, ?_, ?_⟩
    · simpa using hm hv
    · simpa only [neg_neg, ContinuousLinearEquiv.symm_symm] using
        schrodingerShift_inverse k (-(2 * Real.pi)) T.symm v

/-- A bounded graph resolvent and a complete lifted eigenbasis make
the inclusion injective. Indeed the ambient resolvent acts diagonally
with nonzero entries on that basis, so its kernel vanishes. -/
theorem wannier_graph_inclusion_injective_of_eigenbasis {D F ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J A : D →L[ℂ] F) (w : ℂ) (hRes : WannierGraphInvertible (w • J - A))
    (b : HilbertBasis ι ℂ F) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, A (u i) = (eig i : ℂ) • b i) :
    Function.Injective J := by
  let G := w • J - A
  obtain ⟨B, hBG, _⟩ := hRes
  let L := J ∘L B
  let d (i : ι) := w - (eig i : ℂ)
  have hLeft (v : D) : B (G v) = v :=
    DFunLike.congr_fun hBG v
  have hG (i : ι) : G (u i) = d i • b i := by
    change w • J (u i) - A (u i) = (w - (eig i : ℂ)) • b i
    rw [hJ, hEig, sub_smul]
  have hd (i : ι) : d i ≠ 0 := by
    intro hz
    have hv := hLeft (u i)
    rw [hG, hz, zero_smul, map_zero] at hv
    exact b.orthonormal.ne_zero i ((hJ i).symm.trans (by rw [← hv, map_zero]))
  have hAct (i : ι) : L (b i) = (d i)⁻¹ • b i := by
    have he : G ((d i)⁻¹ • u i) = b i := by
      rw [map_smul, hG, smul_smul, inv_mul_cancel₀ (hd i), one_smul]
    change J (B (b i)) = _
    calc
      _ = J (B (G ((d i)⁻¹ • u i))) := congrArg (fun y => J (B y)) he.symm
      _ = _ := by rw [hLeft, map_smul, hJ]
  have hDual (i : ι) : (innerSL ℂ (b i)).comp L = (d i)⁻¹ • innerSL ℂ (b i) := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨j, rfl⟩
    change inner ℂ (b i) (L (b j)) = (d i)⁻¹ * inner ℂ (b i) (b j)
    rw [hAct, inner_smul_right]
    by_cases hij : i = j
    · subst j
      rfl
    · rw [b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hInj : Function.Injective L := by
    intro v v' h
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    apply mul_left_cancel₀ (inv_ne_zero (hd i))
    have h₁ := DFunLike.congr_fun (hDual i) v
    have h₂ := DFunLike.congr_fun (hDual i) v'
    change inner ℂ (b i) (L v) = (d i)⁻¹ * inner ℂ (b i) v at h₁
    change inner ℂ (b i) (L v') = (d i)⁻¹ * inner ℂ (b i) v' at h₂
    rw [← h₁, ← h₂, h]
  intro v v' he
  have hG' : G v = G v' := hInj (by change J (B (G v)) = J (B (G v')); rw [hLeft, hLeft, he])
  exact (hLeft v).symm.trans ((congrArg B hG').trans (hLeft v'))

/-- For the closed graph of the periodic Schrödinger core, both the
analytic phase and the graph-domain reciprocal action are constructed.
The spectral hypotheses refer to the polynomial on that common domain. -/
theorem wannier_periodic_schrodinger_localization_criterion {ι : Type*} {r : ℕ}
    (μ : Measure (Fin 3 → unitInterval)) [IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let P := wannierSchrodingerMomentum core
    let H₀ := wannierSchrodingerHamiltonian core
    let H := wannierBlochGraphPolynomial J H₀ P
    ∀ (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ Metric.sphere c R,
        WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
      (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
      (eig : (Fin 3 → ℝ) → ι → ℝ)
      (hJ : ∀ x i, J (u x i) = b x i)
      (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
      (C : (Fin 3 → ℝ) → Finset ι)
      (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ Metric.ball c R)
      (hRank : ∀ x, (C x).card = r + 1),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ Metric.sphere c R, WannierGraphInvertible (w • J - H z)}
    Function.Injective J ∧ IsOpen t ∧ (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ (Lp ℂ 2 μ)) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro core D J P H₀ H hRes b u eig hJ hEig C hC hRank
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ core)).isComplete.completeSpace_coe
  let T := wannierCellBlochTranslation μ wannierUnitCubeCoordinates
  have hCore (k : Fin 3) : wannierSchrodingerShift k (2 * Real.pi) (T k) '' core = core :=
    wannier_periodic_schrodinger_core_shift μ V hV k
  choose S hS using fun k => wannier_schrodinger_shift_closure core k (2 * Real.pi) (T k) (hCore k)
  have hInc (k : Fin 3) (v : D) : J (S k v) = T k (J v) :=
    congrArg Prod.fst (hS k v)
  have hP (k j : Fin 3) (v : D) : P j (S k v) = T k
      (P j v - if j = k then (2 * (Real.pi : ℂ)) • J v else 0) := by
    have he := congrArg (fun y : WannierSchrodingerGraph (Lp ℂ 2 μ) => y.2.1 j) (hS k v)
    change P j (S k v) = T k (P j v - (if j = k then (2 * (Real.pi : ℂ)) else 0) • J v) at he
    split_ifs at he ⊢ <;> simpa only [zero_smul] using he
  have hH₀ (k : Fin 3) (v : D) : H₀ (S k v) = T k
      (H₀ v - (4 * (Real.pi : ℂ)) • P k v + (2 * (Real.pi : ℂ))^2 • J v) := by
    have he := congrArg (fun y : WannierSchrodingerGraph (Lp ℂ 2 μ) => y.2.2) (hS k v)
    change H₀ (S k v) = T k
      (H₀ v - (2 * (2 * (Real.pi : ℂ))) • P k v + (2 * (Real.pi : ℂ))^2 • J v) at he
    rw [show (2 : ℂ) * (2 * (Real.pi : ℂ)) = 4 * (Real.pi : ℂ) by ring] at he
    exact he
  let x₀ : Fin 3 → ℝ := 0
  let w := circleMap c R 0
  have hInjective := wannier_graph_inclusion_injective_of_eigenbasis J
    (H (fun i => (x₀ i : ℂ))) w (hRes x₀ w (circleMap_mem_sphere c hR.le 0))
    (b x₀) (u x₀) (eig x₀) (hJ x₀) (hEig x₀)
  exact ⟨hInjective, wannier_cell_polynomial_hamiltonian_localization_criterion μ wannierUnitCubeCoordinates
    J H₀ P S hInc hP hH₀ c hR hRes b u eig hJ hEig C hC hRank⟩

end Coelestis.SolidElectronic
