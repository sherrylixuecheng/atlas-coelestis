import Coelestis.SolidElectronic.WannierHilbertLocalization
import Coelestis.SolidElectronic.WannierPhysicalBlochFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# BS-15 · Angular and torus normalizations of Bloch coefficients

Continuous coordinatewise (2π)-periodic angular functions descend to
the unit torus by rescaling. One-dimensional substitution and Bochner
Fubini identify the two and three angular integrations with a single
normalized torus Fourier coefficient evaluated at the negative lattice
index. The convention matches the positive inverse Bloch phase.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eq. (1),
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance angularBlochMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance angularBlochProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex Set MeasureTheory UnitAddTorus
open scoped Classical Topology

/-- A continuous angular function with each reciprocal coordinate period
(2π) defines a continuous function on the normalized Brillouin torus. -/
theorem wannier_angular_continuous_torus_descend {d E : Type*} [Fintype d] [DecidableEq d]
    [TopologicalSpace E]
    (u : (d → ℝ) → E) (hu : Continuous u)
    (hPer : ∀ j, Function.Periodic u (Pi.single j (2 * Real.pi))) :
    ∃ v : C(UnitAddTorus d, E), ∀ x : d → ℝ,
      v (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) = u x := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  let q (x : d → ℝ) : UnitAddTorus d := fun j => (x j : UnitAddCircle)
  let g (x : d → ℝ) := u (p • x)
  have hScaleCont : Continuous (fun x : d → ℝ => p • x) := continuous_id.const_smul p
  have hg : Continuous g := hu.comp hScaleCont
  have hGper (j : d) : Function.Periodic g (Pi.single j 1) := by
    intro x
    change u (p • (x + Pi.single j 1)) = u (p • x)
    rw [smul_add]
    have he : p • (Pi.single j (1 : ℝ) : d → ℝ) = Pi.single j p := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [Pi.smul_apply, smul_eq_mul]
      · simp [Pi.smul_apply, Pi.single_eq_of_ne hi]
    rw [he]
    exact hPer j (p • x)
  have hSurj₀ : Function.Surjective (fun t : ℝ => (t : UnitAddCircle)) :=
    QuotientAddGroup.mk_surjective
  have hSurj : Function.Surjective q := by
    intro z
    choose x hx using fun j => hSurj₀ (z j)
    exact ⟨x, funext hx⟩
  have hOpen : IsOpenMap q :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => hSurj₀)
  have hContinuous : Continuous q := Continuous.piMap (fun _ => AddCircle.continuous_mk' 1)
  have hSame (x y : d → ℝ) (hxy : q x = q y) : g x = g y := by
    have hDiff (j : d) : ∃ n : ℤ, n • (1 : ℝ) = y j - x j := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      rw [AddCircle.coe_sub, show (y j : UnitAddCircle) = (x j : UnitAddCircle) from
        (congrFun hxy j).symm, sub_self]
    choose n hn using hDiff
    let a (j : d) : d → ℝ := Pi.single j 1
    have hVec : y = x + ∑ j, n j • a j := by
      funext i
      have hSum : (∑ j, n j • a j) i = n i • (1 : ℝ) := by
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [a]
        · intro j _ hji
          simp [a, Pi.single_eq_of_ne hji.symm]
        · simp
      change y i = x i + (∑ j, n j • a j) i
      rw [hSum, hn]
      abel
    have hShift (s : Finset d) : Function.Periodic g (∑ j ∈ s, n j • a j) := by
      induction s using Finset.induction_on with
      | empty => intro x; simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact ((hGper j).zsmul (n j)).add_period ih
    exact ((hShift Finset.univ) x).symm.trans (congrArg g hVec.symm)
  have hQuotient := hOpen.isQuotientMap hContinuous hSurj
  choose s hs using hSurj
  let v (z : UnitAddTorus d) := g (s z)
  have hv (x : d → ℝ) : v (q x) = g x := hSame _ _ (hs (q x))
  have hvCont : Continuous v := hQuotient.continuous_iff.mpr
    (show Continuous (v ∘ q) by rw [show v ∘ q = g from funext hv]; exact hg)
  refine ⟨⟨v, hvCont⟩, fun x => ?_⟩
  change v (q (fun i => x i / p)) = u x
  rw [hv]
  change u (p • (fun i => x i / p)) = u x
  congr 1
  funext i
  change p * (x i / p) = x i
  field_simp [hp.ne']

/-- One angular coefficient is the corresponding normalized unit-circle
Bochner integral. Index `m` carries the positive inverse phase. -/
theorem wannier_angular_strip_coeff_eq_unit_circle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (u : ℂ → E) (v : UnitAddCircle → E) (m : ℤ)
    (hReal : ∀ x : ℝ, u x = v ((x / (2 * Real.pi) : ℝ) : UnitAddCircle)) :
    wannierHilbertStripCoeff u m = ∫ t : UnitAddCircle, AddCircle.fourier m t • v t := by
  let p : ℝ := 2 * Real.pi
  have hp : p ≠ 0 := (mul_pos (by norm_num) Real.pi_pos : 0 < p).ne'
  let f (x : ℝ) := Complex.exp ((m : ℂ) * I * (x : ℂ)) • u x
  have hSub : (∫ x : ℝ in 0..1, f (p * x)) = p⁻¹ • ∫ x : ℝ in 0..p, f x := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f hp)
  have hScale : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) • (∫ x : ℝ in 0..p, f x) =
      p⁻¹ • (∫ x : ℝ in 0..p, f x) := by
    have he : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) = algebraMap ℝ ℂ p⁻¹ := by
      simp [p, Complex.ofReal_inv, Complex.ofReal_mul]
    rw [he, algebraMap_smul]
  unfold wannierHilbertStripCoeff
  change ((2 * (Real.pi : ℂ))⁻¹ : ℂ) • (∫ x : ℝ in 0..p, f x) = _
  let G (t : UnitAddCircle) := AddCircle.fourier m t • v t
  have hMeasure : @MeasureSpace.volume UnitAddCircle (AddCircle.measureSpace 1) =
      (volume : Measure UnitAddCircle) := by
    change ENNReal.ofReal (1 : ℝ) • AddCircle.haarAddCircle = _
    rw [ENNReal.ofReal_one, one_smul] <;> rfl
  have hLift : (∫ x : ℝ in 0..1, G (x : UnitAddCircle)) = ∫ t, G t ∂volume := by
    simpa only [zero_add, hMeasure] using UnitAddCircle.intervalIntegral_preimage 0 G
  rw [hScale, ← hSub]
  change (∫ x : ℝ in 0..1, f (p * x)) = ∫ t, G t ∂volume
  rw [← hLift]
  apply intervalIntegral.integral_congr
  intro x _
  change f (p * x) = AddCircle.fourier m (x : UnitAddCircle) • v (x : UnitAddCircle)
  have hPhase : AddCircle.fourier m (x : UnitAddCircle) =
      Complex.exp ((m : ℂ) * I * ((p * x : ℝ) : ℂ)) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    simp [p] <;> ring
  rw [hPhase]
  change Complex.exp _ • u (p * x : ℝ) = _
  rw [hReal]
  have he : p * x / p = x := mul_div_cancel_left₀ x hp
  rw [he]

private lemma unitTorus_integral_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin 2) → E) (hg : Continuous g) :
    (∫ t, g t) = ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, g ![x,y] := by
  let e : UnitAddTorus (Fin 2) ≃ᵐ UnitAddCircle × UnitAddCircle := MeasurableEquiv.finTwoArrow
  have hE := (volume_preserving_finTwoArrow UnitAddCircle).symm e
  have hI : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f (t : UnitAddCircle × UnitAddCircle) := g (e.symm t)
  have hComp : (∫ t, f t ∂volume) = ∫ t, g t ∂volume := hE.integral_comp' g
  have hFI : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hE.integrable_comp_of_integrable hI
  rw [← hComp, Measure.volume_eq_prod, integral_prod_symm f hFI] <;> rfl

private lemma unitTorus_integral_three {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin 3) → E) (hg : Continuous g) :
    (∫ t, g t) = ∫ z : UnitAddCircle, ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, g ![x,y,z] := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) (Fin.last 2)
  have hE := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) (Fin.last 2)).symm e
  have hI : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f (t : UnitAddCircle × UnitAddTorus (Fin 2)) := g (e.symm t)
  have hComp : (∫ t, f t ∂volume) = ∫ t, g t ∂volume := hE.integral_comp' g
  have hFI : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hE.integrable_comp_of_integrable hI
  rw [← hComp, Measure.volume_eq_prod, integral_prod f hFI]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (∫ t : UnitAddTorus (Fin 2), g (e.symm (z, t))) =
    ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, g ![x,y,z]
  have hTuple (t : UnitAddTorus (Fin 2)) : e.symm (z, t) = ![t 0, t 1, z] := by
    rw [show e.symm (z, t) = (Fin.last 2).insertNth z t from rfl, Fin.insertNth_last']
    funext j
    fin_cases j <;> rfl
  simp_rw [hTuple]
  have hTupleCont : Continuous (fun t : UnitAddTorus (Fin 2) => ![t 0, t 1, z]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  have hc : Continuous (fun t : UnitAddTorus (Fin 2) => g ![t 0, t 1, z]) := hg.comp hTupleCont
  exact unitTorus_integral_two _ hc

/-- Two angular integrations give the normalized torus coefficient at the
negative lattice index. -/
theorem wannier_angular_two_coeff_eq_torus {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (u : ℂ → ℂ → E) (v : C(UnitAddTorus (Fin 2), E)) (m n : ℤ)
    (hReal : ∀ x y : ℝ, u x y =
      v ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)]) :
    wannierHilbertTwoDimensionalCoeff u m n = mFourierCoeff v (-![m,n]) := by
  let f (t : UnitAddTorus (Fin 2)) := mFourier (![m,n] : Fin 2 → ℤ) t • v t
  have hf : Continuous f := (mFourier _).continuous.smul v.continuous
  let q (x : ℝ) : UnitAddCircle := (x / (2 * Real.pi) : ℝ)
  have hInner (y : ℝ) :
      wannierHilbertStripCoeff (fun x => u x y) m =
        ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a, q y] :=
    wannier_angular_strip_coeff_eq_unit_circle _ _ _ (fun x => hReal x y)
  have hOuter := wannier_angular_strip_coeff_eq_unit_circle
    (fun y => wannierHilbertStripCoeff (fun x => u x y) m)
    (fun b => ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a,b]) n hInner
  rw [wannierHilbertTwoDimensionalCoeff, hOuter]
  simp only [mFourierCoeff, neg_neg]
  change _ = ∫ t, f t
  rw [unitTorus_integral_two f hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  change AddCircle.fourier n b • (∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a,b]) =
    ∫ x : UnitAddCircle, f ![x,b]
  rw [← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp [f, mFourier, Fin.sum_univ_two, Fin.prod_univ_two, smul_smul, mul_comm]

/-- Three angular integrations give the normalized torus coefficient at
the negative lattice index, with the same phase convention. -/
theorem wannier_angular_three_coeff_eq_torus {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (u : ℂ → ℂ → ℂ → E) (v : C(UnitAddTorus (Fin 3), E)) (m n l : ℤ)
    (hReal : ∀ x y z : ℝ, u x y z =
      v ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((y / (2 * Real.pi) : ℝ) : UnitAddCircle), ((z / (2 * Real.pi) : ℝ) : UnitAddCircle)]) :
    wannierHilbertThreeDimensionalCoeff u m n l = mFourierCoeff v (-![m,n,l]) := by
  let f (t : UnitAddTorus (Fin 3)) := mFourier (![m,n,l] : Fin 3 → ℤ) t • v t
  have hf : Continuous f := (mFourier _).continuous.smul v.continuous
  let q (x : ℝ) : UnitAddCircle := (x / (2 * Real.pi) : ℝ)
  have hInner (y z : ℝ) :
      wannierHilbertStripCoeff (fun x => u x y z) m =
        ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a, q y, q z] :=
    wannier_angular_strip_coeff_eq_unit_circle _ _ _ (fun x => hReal x y z)
  have hMiddle (z : ℝ) := wannier_angular_strip_coeff_eq_unit_circle
    (fun y => wannierHilbertStripCoeff (fun x => u x y z) m)
    (fun b => ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a,b,q z]) n
    (fun y => hInner y z)
  have hOuter := wannier_angular_strip_coeff_eq_unit_circle
    (fun z => wannierHilbertStripCoeff (fun y => wannierHilbertStripCoeff (fun x => u x y z) m) n)
    (fun c => ∫ b : UnitAddCircle, AddCircle.fourier n b •
      ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a,b,c]) l hMiddle
  rw [wannierHilbertThreeDimensionalCoeff, hOuter]
  simp only [mFourierCoeff, neg_neg]
  change _ = ∫ t, f t
  rw [unitTorus_integral_three f hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro c
  change AddCircle.fourier l c • (∫ b : UnitAddCircle, AddCircle.fourier n b •
    ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a,b,c]) =
    ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, f ![x,y,c]
  rw [← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  change AddCircle.fourier l c • (AddCircle.fourier n b •
    ∫ a : UnitAddCircle, AddCircle.fourier m a • v ![a,b,c]) =
    ∫ x : UnitAddCircle, f ![x,b,c]
  rw [smul_smul]
  rw [← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp [f, mFourier, Fin.prod_univ_three, smul_smul, mul_assoc, mul_left_comm, mul_comm]

/-- The normalized Fourier integral is unchanged when a continuous torus
section is viewed as an (L²) equivalence class. -/
theorem wannier_torus_fourier_toLp {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : C(UnitAddTorus d, E)) (R : d → ℤ) :
    mFourierCoeff (ContinuousMap.toLp 2 volume ℂ v) (-R) = mFourierCoeff v (-R) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (μ := volume) v] with t ht
  rw [ht]

end Coelestis.SolidElectronic
