import CoelestisStatements.SolidElectronic.WannierBlochPhase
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
      ∀ v : wannierSchrodingerGraphDomain core, (S v).val = wannierSchrodingerShift k a T v.val := sorry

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

private lemma smoothMomentum_contDiff (j : Fin 3) {f : (Fin 3 → ℝ) → ℂ}
    {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (wannierSmoothMomentum j f) := by
  let e : Fin 3 → ℝ := Pi.single j 1
  let L := ContinuousLinearMap.apply ℝ ℂ e
  have hD : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right hmn
  have hEval : ContDiff ℝ m (L ∘ fderiv ℝ f) := L.contDiff.comp hD
  change ContDiff ℝ m (fun x => -I * (L ∘ fderiv ℝ f) x)
  exact (contDiff_const (c := -I)).mul hEval

/-- A plane wave lowers the translated component of `-i∇` by its
reciprocal momentum. -/
theorem wannier_smooth_momentum_reciprocal_shift (k j : Fin 3) (a : ℂ)
    (f : (Fin 3 → ℝ) → ℂ) (hf : Differentiable ℝ f) (x : Fin 3 → ℝ) :
    wannierSmoothMomentum j (fun y => wannierReciprocalWave k a y * f y) x =
      wannierReciprocalWave k a x *
        (wannierSmoothMomentum j f x - (if j = k then a else 0) * f x) := sorry

/-- The second-order shift formula for the Schrödinger expression is
obtained by applying the first-order product rule twice. -/
theorem wannier_smooth_schrodinger_reciprocal_shift (k : Fin 3) (a : ℂ)
    (V f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ) :
    wannierSmoothSchrodinger V (fun y => wannierReciprocalWave k a y * f y) x =
      wannierReciprocalWave k a x *
        (wannierSmoothSchrodinger V f x - (2*a) * wannierSmoothMomentum k f x + a^2 * f x) := sorry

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

/-- The two reciprocal multipliers permute the actual core graphs of
`-Δ + V` on twice continuously differentiable periodic wavefunctions. -/
theorem wannier_periodic_schrodinger_core_shift (μ : Measure (Fin 3 → unitInterval)) [IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) (k : Fin 3) :
    wannierSchrodingerShift k (2 * Real.pi) (wannierCellBlochTranslation μ wannierUnitCubeCoordinates k) ''
      wannierPeriodicSchrodingerCore μ V hV = wannierPeriodicSchrodingerCore μ V hV := sorry

/-- A bounded graph resolvent and a complete lifted eigenbasis make
the inclusion injective. Indeed the ambient resolvent acts diagonally
with nonzero entries on that basis, so its kernel vanishes. -/
theorem wannier_graph_inclusion_injective_of_eigenbasis {D F ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J A : D →L[ℂ] F) (w : ℂ) (hRes : WannierGraphInvertible (w • J - A))
    (b : HilbertBasis ι ℂ F) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, A (u i) = (eig i : ℂ) • b i) :
    Function.Injective J := sorry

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
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := sorry

end Coelestis.SolidElectronic
