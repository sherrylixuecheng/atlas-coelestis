import Coelestis.SolidElectronic.WannierSeamWinding
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# BS-15 · Gluing a three-dimensional rank-one Bloch slab

A periodic seam on the two remaining angular axes lifts through the
circle covering to a real phase on `ℝ²`. The changes of the lifted phase
over the two lattice translations are the basic circle windings. They
vanish exactly when the lift is periodic. This gives the seam correction
for a normalized rank-one slab section, and the two transverse
projector fluxes determine the windings by restriction to coordinate planes.

The section on the slab is an input. Constructing it from a three-dimensional
projector and the remaining face flux is a separate step. For the
matching-matrix approach to three-dimensional Wannier frames see Cornean
and Monaco, https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate unitInterval

namespace Coelestis.SolidElectronic

/-- A continuous doubly periodic seam has a doubly periodic real phase
exactly when the two coordinate loops through the origin have zero winding. -/
theorem wannier_torus_seam_periodic_phase_iff (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hUnit : ∀ p, ‖g p‖ = 1)
    (hY : ∀ z, Function.Periodic (fun y => g (y, z)) 1)
    (hZ : ∀ y, Function.Periodic (fun z => g (y, z)) 1) :
    (wannierSeamWinding (fun y => g (y, 0)) (hg.comp (continuous_id.prodMk continuous_const))
        (fun y => hUnit (y, 0)) (hY 0).eq = 0 ∧
      wannierSeamWinding (fun z => g (0, z)) (hg.comp (continuous_const.prodMk continuous_id))
        (fun z => hUnit (0, z)) (hZ 0).eq = 0) ↔
    ∃ θ : C(ℝ × ℝ, ℝ),
      (∀ p, Complex.exp ((θ p : ℂ) * Complex.I) = g p) ∧
      (∀ z, Function.Periodic (fun y => θ (y, z)) 1) ∧
      (∀ y, Function.Periodic (fun z => θ (y, z)) 1) := by
  let T : ℝ := 2 * Real.pi
  letI : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  let q (r : ℝ) : AddCircle T := r
  let F : C(ℝ × ℝ, AddCircle T) :=
    ⟨fun p => wannierSeamAngle (g p) (hUnit p), by
      unfold wannierSeamAngle
      apply AddCircle.homeomorphCircle'.symm.continuous_toFun.comp
      exact hg.subtype_mk (fun p => by
        change dist (g p) 0 = 1
        simpa only [dist_zero_right] using hUnit p)⟩
  have hQuot (p : ℝ × ℝ) (r : ℝ) :
      q r = F p ↔ Complex.exp ((r : ℂ) * Complex.I) = g p := by
    rw [← AddCircle.homeomorphCircle'.injective.eq_iff]
    change AddCircle.homeomorphCircle' (r : AddCircle (2 * Real.pi)) =
      AddCircle.homeomorphCircle' (wannierSeamAngle (g p) (hUnit p)) ↔ _
    rw [AddCircle.homeomorphCircle'_apply_mk]
    let u : Circle := ⟨g p, by
      change dist (g p) 0 = 1
      simpa only [dist_zero_right] using hUnit p⟩
    change Circle.exp r = AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm u) ↔ _
    rw [AddCircle.homeomorphCircle'.apply_symm_apply u]
    exact Circle.coe_inj.symm
  have hJump (θ : C(ℝ × ℝ, ℝ)) (hLift : q ∘ θ = F) :
      (wannierSeamWinding (fun y => g (y, 0)) (hg.comp (continuous_id.prodMk continuous_const))
        (fun y => hUnit (y, 0)) (hY 0).eq : ℝ) = (θ (1, 0) - θ (0, 0)) / T ∧
      (wannierSeamWinding (fun z => g (0, z)) (hg.comp (continuous_const.prodMk continuous_id))
        (fun z => hUnit (0, z)) (hZ 0).eq : ℝ) = (θ (0, 1) - θ (0, 0)) / T := by
    let θY : C(I, ℝ) := ⟨fun t => θ (t, 0),
      θ.continuous.comp (continuous_subtypeVal.prodMk continuous_const)⟩
    let θZ : C(I, ℝ) := ⟨fun t => θ (0, t),
      θ.continuous.comp (continuous_const.prodMk continuous_subtypeVal)⟩
    exact ⟨AddCircle.windingNumber_eq_div _ θY
        (funext fun t => congrFun hLift ((t : ℝ), 0)),
      AddCircle.windingNumber_eq_div _ θZ
        (funext fun t => congrFun hLift (0, (t : ℝ)))⟩
  constructor
  · rintro ⟨hZeroY, hZeroZ⟩
    obtain ⟨r, hr⟩ := (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).surjective
      (F (0, 0))
    have hc : IsCoveringMap q := AddCircle.isCoveringMap_coe T
    obtain ⟨θ, ⟨hθ₀, hθ⟩, hUnique⟩ :=
      hc.existsUnique_continuousMap_lifts F (0, 0) r hr
    obtain ⟨hDY, hDZ⟩ := hJump θ hθ
    rw [hZeroY, Int.cast_zero] at hDY
    rw [hZeroZ, Int.cast_zero] at hDZ
    have hY₀ := sub_eq_zero.mp ((div_eq_zero_iff.mp hDY.symm).resolve_right hT)
    have hZ₀ := sub_eq_zero.mp ((div_eq_zero_iff.mp hDZ.symm).resolve_right hT)
    let shiftY : C(ℝ × ℝ, ℝ) :=
      ⟨fun p => θ (p.1 + 1, p.2), θ.continuous.comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd)⟩
    let shiftZ : C(ℝ × ℝ, ℝ) :=
      ⟨fun p => θ (p.1, p.2 + 1), θ.continuous.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const))⟩
    have hShiftY : shiftY = θ := hUnique shiftY
      ⟨by simpa only [shiftY, ContinuousMap.coe_mk, zero_add] using hY₀.trans hθ₀,
        funext fun p => (congrFun hθ (p.1 + 1, p.2)).trans
          (congrArg (fun z : Circle => AddCircle.homeomorphCircle'.symm z)
            (Circle.ext (hY p.2 p.1)))⟩
    have hShiftZ : shiftZ = θ := hUnique shiftZ
      ⟨by simpa only [shiftZ, ContinuousMap.coe_mk, zero_add] using hZ₀.trans hθ₀,
        funext fun p => (congrFun hθ (p.1, p.2 + 1)).trans
          (congrArg (fun z : Circle => AddCircle.homeomorphCircle'.symm z)
            (Circle.ext (hZ p.1 p.2)))⟩
    exact ⟨θ, fun p => (hQuot p (θ p)).mp (congrFun hθ p),
      fun z y => congrArg (fun f : C(ℝ × ℝ, ℝ) => f (y, z)) hShiftY,
      fun y z => congrArg (fun f : C(ℝ × ℝ, ℝ) => f (y, z)) hShiftZ⟩
  · rintro ⟨θ, hPhase, hθY, hθZ⟩
    have hθ : q ∘ θ = F := funext fun p => (hQuot p (θ p)).mpr (hPhase p)
    obtain ⟨hDY, hDZ⟩ := hJump θ hθ
    rw [(hθY 0).eq, sub_self, zero_div] at hDY
    rw [(hθZ 0).eq, sub_self, zero_div] at hDZ
    exact ⟨by exact_mod_cast hDY, by exact_mod_cast hDZ⟩

private lemma wannier_descend_cube {E : Type*} [TopologicalSpace E]
    (f : ℝ × (ℝ × ℝ) → E) (hf : Continuous f)
    (hX : ∀ y z, f (0, y, z) = f (1, y, z))
    (hY : ∀ x z, f (x, 0, z) = f (x, 1, z))
    (hZ : ∀ x y, f (x, y, 0) = f (x, y, 1)) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), E),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle)) = f (x, y, z) := by
  have liftAgrees (a : ℝ → E) (ha : a 0 = a 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AddCircle.liftIco 1 0 a (t : UnitAddCircle) = a t := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h⟩
    · have he : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        simpa only [zero_add] using AddCircle.coe_add_period (1 : ℝ) 0
      rw [he, AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1), ha]
  let fx (a : UnitAddCircle) (y z : ℝ) := AddCircle.liftIco 1 0 (fun x => f (x, y, z)) a
  let fxy (a b : UnitAddCircle) (z : ℝ) := AddCircle.liftIco 1 0 (fun y => fx a y z) b
  let v (p : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :=
    AddCircle.liftIco 1 0 (fxy p.1 p.2.1) p.2.2
  have hY' (a : UnitAddCircle) (z : ℝ) : fx a 0 z = fx a 1 z := by
    have he : (fun x : ℝ => f (x, 0, z)) = fun x => f (x, 1, z) := funext fun x => hY x z
    simp only [fx, he]
  have hZ' (a : UnitAddCircle) (y : ℝ) : fx a y 0 = fx a y 1 := by
    have he : (fun x : ℝ => f (x, y, 0)) = fun x => f (x, y, 1) := funext fun x => hZ x y
    simp only [fx, he]
  have hZ'' (a b : UnitAddCircle) : fxy a b 0 = fxy a b 1 := by
    have he : (fun y => fx a y 0) = fun y => fx a y 1 := funext (hZ' a)
    simp only [fxy, he]
  have hv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
      (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle)) = f (x, y, z) := by
    change AddCircle.liftIco 1 0 (fxy (x : UnitAddCircle) (y : UnitAddCircle))
      (z : UnitAddCircle) = _
    rw [liftAgrees _ (hZ'' _ _) z hz]
    change AddCircle.liftIco 1 0 (fun t => fx (x : UnitAddCircle) t z) (y : UnitAddCircle) = _
    rw [liftAgrees _ (hY' _ z) y hy]
    exact liftAgrees _ (hX y z) x hx
  let Cell := Icc (0 : ℝ) 1
  let c (p : Cell) : UnitAddCircle := p.val
  have hc : Continuous c := (AddCircle.continuous_mk' 1).comp continuous_subtypeVal
  have hs : Function.Surjective c := by
    intro a
    let r := AddCircle.equivIco (1 : ℝ) (0 : ℝ) a
    exact ⟨⟨r.val, ⟨r.prop.1, by simpa only [zero_add] using r.prop.2.le⟩⟩, AddCircle.coe_equivIco⟩
  let q := Prod.map c (Prod.map c c)
  have hq : Continuous q := hc.prodMap (hc.prodMap hc)
  have hQuot : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq (hs.prodMap (hs.prodMap hs))
  have hComp : v ∘ q = fun p : Cell × (Cell × Cell) => f (p.1.val, p.2.1.val, p.2.2.val) :=
    funext fun p => hv p.1.val p.1.prop p.2.1.val p.2.1.prop p.2.2.val p.2.2.prop
  have hCont : Continuous v := by
    apply hQuot.continuous_iff.mpr
    rw [hComp]
    exact hf.comp (continuous_subtypeVal.prodMap
      (continuous_subtypeVal.prodMap continuous_subtypeVal))
  exact ⟨⟨v, hCont⟩, hv⟩

/-- The two transverse flux conditions glue a normalized rank-one slab
section to a continuous unit section on the three-torus. -/
theorem wannier_rank_one_slab_glue_of_transverse_flux_zero {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (u : ι → ℝ × (ℝ × ℝ) → ℂ)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hPer : ∀ y z, Q (1, y, z) = Q (0, y, z))
    (hDiffY : ∀ i j, Differentiable ℝ (fun p : ℝ × ℝ => Q (p.1, p.2, 0) i j))
    (hDiffZ : ∀ i j, Differentiable ℝ (fun p : ℝ × ℝ => Q (p.1, 0, p.2) i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hNorm : ∀ p, ∑ i, conj (u i p) * u i p = 1)
    (hUY : ∀ i x z, Function.Periodic (fun y => u i (x, y, z)) 1)
    (hUZ : ∀ i x y, Function.Periodic (fun z => u i (x, y, z)) 1)
    (hFixed : ∀ p, p.1 ∈ Icc (0 : ℝ) 1 → Q p *ᵥ (fun i => u i p) = fun i => u i p)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
        (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w := by
  let g (p : ℝ × ℝ) : ℂ := ∑ i, conj (u i (0, p.1, p.2)) * u i (1, p.1, p.2)
  let uY (z : ℝ) (i : ι) (p : ℝ × ℝ) := u i (p.1, p.2, z)
  let uZ (i : ι) (p : ℝ × ℝ) := u i (p.1, 0, p.2)
  have hSmoothY (z : ℝ) (i : ι) : ContDiff ℝ 2 (uY z i) :=
    (hu i).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hSmoothZ (i : ι) : ContDiff ℝ 2 (uZ i) :=
    (hu i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hg : Continuous g := by
    unfold g
    apply continuous_finsetSum
    intro i _
    exact (Complex.conjCLE.continuous.comp
      ((hu i).continuous.comp (continuous_const.prodMk continuous_id))).mul
      ((hu i).continuous.comp (continuous_const.prodMk continuous_id))
  have hY (z : ℝ) : Function.Periodic (fun y => g (y, z)) 1 := fun y => by
    simp only [g, hUY _ _ _ y]
  have hZ (y : ℝ) : Function.Periodic (fun z => g (y, z)) 1 := fun z => by
    simp only [g, hUZ _ _ _ z]
  have hEdges (z : ℝ) := wannier_rank_one_cylinder_edge_phase (fun p => Q (p.1, p.2, z))
    (uY z) (hSmoothY z) (fun p => hNorm (p.1, p.2, z)) (fun y => hPer y z)
    (fun y => hRank (0, y, z)) (fun y => hFixed (0, y, z) (by norm_num))
    (fun y => hFixed (1, y, z) (by norm_num))
  have hUnit (p : ℝ × ℝ) : ‖g p‖ = 1 := (hEdges p.2).2.1 p.1
  have hSeam (i : ι) (y z : ℝ) : u i (1, y, z) = g (y, z) * u i (0, y, z) :=
    (hEdges z).2.2 i y
  have hWY : wannierSeamWinding (fun y => g (y, 0))
      (hg.comp (continuous_id.prodMk continuous_const)) (fun y => hUnit (y, 0)) (hY 0).eq = 0 := by
    obtain ⟨_, _, _, hw⟩ := wannier_cylinder_winding_eq_projector_flux
      (fun p => Q (p.1, p.2, 0)) (uY 0) hDiffY
      (fun p => hRank (p.1, p.2, 0)) (fun p => hHerm (p.1, p.2, 0)) (fun y => hPer y 0)
      (hSmoothY 0) (fun p => hNorm (p.1, p.2, 0)) (fun i x => (hUY i x 0).eq)
      (fun p hp => hFixed (p.1, p.2, 0) hp)
    rw [hFluxY, zero_div] at hw
    exact_mod_cast hw
  have hWZ : wannierSeamWinding (fun z => g (0, z))
      (hg.comp (continuous_const.prodMk continuous_id)) (fun z => hUnit (0, z)) (hZ 0).eq = 0 := by
    obtain ⟨_, _, _, hw⟩ := wannier_cylinder_winding_eq_projector_flux
      (fun p => Q (p.1, 0, p.2)) uZ hDiffZ
      (fun p => hRank (p.1, 0, p.2)) (fun p => hHerm (p.1, 0, p.2)) (fun z => hPer 0 z)
      hSmoothZ (fun p => hNorm (p.1, 0, p.2)) (fun i x => (hUZ i x 0).eq)
      (fun p hp => hFixed (p.1, 0, p.2) hp)
    rw [hFluxZ, zero_div] at hw
    exact_mod_cast hw
  obtain ⟨θ, hPhase, hθY, hθZ⟩ :=
    (wannier_torus_seam_periodic_phase_iff g hg hUnit hY hZ).mp ⟨hWY, hWZ⟩
  let e (p : ℝ × (ℝ × ℝ)) : ℂ :=
    Complex.exp ((-p.1 * θ p.2 : ℝ) * Complex.I)
  let f (p : ℝ × (ℝ × ℝ)) (i : ι) : ℂ := e p * u i p
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_fst.neg.mul
        (θ.continuous.comp continuous_snd))).mul continuous_const)).mul (hu i).continuous
  have hx (y z : ℝ) : f (0, y, z) = f (1, y, z) := by
    funext i
    have hInv : Complex.exp (-(θ (y, z) : ℂ) * Complex.I) * g (y, z) = 1 := by
      rw [← hPhase, ← Complex.exp_add]
      rw [show -(θ (y, z) : ℂ) * Complex.I + (θ (y, z) : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    change e (0, y, z) * u i (0, y, z) = e (1, y, z) * u i (1, y, z)
    simp only [e, neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      neg_one_mul, Complex.ofReal_neg]
    rw [hSeam, ← mul_assoc, hInv, one_mul]
  have hy (x z : ℝ) : f (x, 0, z) = f (x, 1, z) := by
    funext i
    have hθ : θ (1, z) = θ (0, z) := (hθY z).eq
    simp only [f, e, hθ, (hUY i x z).eq]
  have hz (x y : ℝ) : f (x, y, 0) = f (x, y, 1) := by
    funext i
    have hθ : θ (y, 1) = θ (y, 0) := (hθZ y).eq
    simp only [f, e, hθ, (hUZ i x y).eq]
  obtain ⟨v, hv⟩ := wannier_descend_cube f hf hx hy hz
  refine ⟨v, fun x hx y hy z hz => ?_⟩
  dsimp only
  rw [hv x hx y hy z hz]
  have hNormE : ‖e (x, y, z)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hE : conj (e (x, y, z)) * e (x, y, z) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hNormE]
    norm_num
  constructor
  · calc
      _ = ∑ i, (conj (e (x, y, z)) * e (x, y, z)) *
          (conj (u i (x, y, z)) * u i (x, y, z)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, map_mul]
        ring
      _ = 1 := by rw [← Finset.mul_sum, hE, one_mul, hNorm]
  · change Q (x, y, z) *ᵥ (e (x, y, z) • (fun i => u i (x, y, z))) =
      e (x, y, z) • (fun i => u i (x, y, z))
    rw [mulVec_smul, hFixed _ hx]

end Coelestis.SolidElectronic
