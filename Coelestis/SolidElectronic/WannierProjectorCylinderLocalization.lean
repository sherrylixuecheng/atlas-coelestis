import Coelestis.SolidElectronic.WannierCylinderLocalization
import Coelestis.SolidElectronic.WannierCompositeFrameCurvature

/-!
# BS-15 · Projector curvature and seam data for rank-one cylinder localization

A normalized section on a unit cylinder gives the rank-one orthogonal
projector by its outer product. The overlap of the edge sections is
therefore the unit seam phase and is as differentiable as the section.
The projector formula agrees with the section Berry curl on the closed
cell, including at its boundary by uniqueness of the within-cell derivative.
The zero-flux localization theorem then needs the flux of the projector,
with derivatives taken in the unit coordinates, rather than the seam or
curvature of the chosen section as inputs.

The smooth cylinder section, analytic projector, arbitrary rank case and
three-dimensional topology are separate. See Brouder et al., Eq. (4),
https://doi.org/10.1103/PhysRevLett.98.046402 and Cornean, Monaco and Teufel,
§3, https://arxiv.org/abs/1603.06752.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The restriction of an angular projector to real unit cylinder coordinates. -/
noncomputable def wannierUnitCylinderProjector {ι : Type*} (P : (Fin 2 → ℂ) → Matrix ι ι ℂ)
    (k : ℝ × ℝ) : Matrix ι ι ℂ :=
  P ![((2 * Real.pi * k.1 : ℝ) : ℂ), ((2 * Real.pi * k.2 : ℝ) : ℂ)]

/-- The scalar overlap of the sections on the two vertical edges. -/
noncomputable def wannierCylinderEdgeOverlap {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ i, conj (u i (0, y)) * u i (1, y)

private lemma cylinder_unit_ne_zero {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (hv : ∑ i, conj (v i) * v i = 1) : v ≠ 0 := by
  intro h
  rw [h] at hv
  simp at hv

private lemma cylinder_rank_one_range {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℂ) (v : ι → ℂ)
    (hRank : Q.rank = 1) (hv : v ≠ 0) (hFix : Q *ᵥ v = v) :
    Submodule.span ℂ {v} = Q.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨v, hFix⟩
  · rw [finrank_range_mulVecLin, hRank, finrank_span_singleton hv]

/-- Two unit orbital sections on the periodic edges differ by their smooth unit overlap. -/
theorem wannier_rank_one_cylinder_edge_phase {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (u : ι → ℝ × ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hPer : ∀ y, Q (1, y) = Q (0, y))
    (hRank : ∀ y, (Q (0, y)).rank = 1)
    (hLeft : ∀ y, Q (0, y) *ᵥ (fun i => u i (0, y)) = fun i => u i (0, y))
    (hRight : ∀ y, Q (1, y) *ᵥ (fun i => u i (1, y)) = fun i => u i (1, y)) :
    ContDiff ℝ 2 (wannierCylinderEdgeOverlap u) ∧
      (∀ y, ‖wannierCylinderEdgeOverlap u y‖ = 1) ∧
      ∀ i y, u i (1, y) = wannierCylinderEdgeOverlap u y * u i (0, y) := by
  have hScale (y : ℝ) :
      (fun i => u i (1, y)) = wannierCylinderEdgeOverlap u y • (fun i => u i (0, y)) := by
    let v (i : ι) := u i (0, y)
    let w (i : ι) := u i (1, y)
    have hv : v ≠ 0 := cylinder_unit_ne_zero v (hNorm _)
    have hRange := cylinder_rank_one_range (Q (0, y)) v (hRank y) hv (hLeft y)
    have hw : w ∈ (Q (0, y)).mulVecLin.range := by
      refine ⟨w, ?_⟩
      rw [← hPer y]
      exact hRight y
    rw [← hRange] at hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    have hOverlap : wannierCylinderEdgeOverlap u y = c := by
      change (star v ⬝ᵥ w) = c
      rw [← hc, dotProduct_smul]
      change c * (∑ i, conj (u i (0, y)) * u i (0, y)) = c
      rw [hNorm, mul_one]
    rw [hOverlap]
    exact hc.symm
  refine ⟨?_, ?_, fun i y => congrFun (hScale y) i⟩
  · unfold wannierCylinderEdgeOverlap
    apply ContDiff.sum
    intro i _
    exact (Complex.conjCLE.contDiff.comp ((hu i).comp (contDiff_const.prodMk contDiff_id))).mul
      ((hu i).comp (contDiff_const.prodMk contDiff_id))
  · intro y
    let c := wannierCylinderEdgeOverlap u y
    have hEdge (i : ι) : u i (1, y) = c * u i (0, y) := congrFun (hScale y) i
    have hC : conj c * c = 1 := by
      calc
        _ = (conj c * c) * (∑ i, conj (u i (0, y)) * u i (0, y)) := by rw [hNorm, mul_one]
        _ = ∑ i, conj (u i (1, y)) * u i (1, y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hEdge, map_mul]
          ring
        _ = 1 := hNorm _
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one] at hC
    have hSq := Complex.ofReal_injective hC
    rw [Complex.normSq_eq_norm_sq] at hSq
    change ‖c‖ = 1
    exact (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp (by simpa only [one_pow] using hSq)

private lemma cylinder_rank_one_outer {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (v : ι → ℂ) (hRank : Q.rank = 1)
    (hHerm : Q.IsHermitian) (hFixed : Q *ᵥ v = v)
    (hNorm : ∑ i, conj (v i) * v i = 1) :
    Q = Matrix.of (fun i j => v i * conj (v j)) := by
  classical
  have hRange := cylinder_rank_one_range Q v hRank (cylinder_unit_ne_zero v hNorm) hFixed
  have hCoeff (w : ι → ℂ) : Q *ᵥ w = (star v ⬝ᵥ w) • v := by
    have hw : Q *ᵥ w ∈ Q.mulVecLin.range := ⟨w, rfl⟩
    rw [← hRange] at hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    have hC : star v ⬝ᵥ w = c := by
      calc
        _ = star (star w ⬝ᵥ Q *ᵥ v) := by
          rw [hFixed]
          exact star_dotProduct v w
        _ = star v ⬝ᵥ Q *ᵥ w := hHerm.star_dotProduct_mulVec_comm w v
        _ = c := by
          rw [← hc, dotProduct_smul]
          change c * (∑ i, conj (v i) * v i) = c
          rw [hNorm, mul_one]
    rw [hC]
    exact hc.symm
  ext i j
  have h := congrFun (hCoeff (Pi.single j 1)) i
  rw [mulVec_single_one, dotProduct_single_one] at h
  change Q i j = conj (v j) * v i at h
  exact h.trans (mul_comm _ _)

/-- The trace of the projector curvature on the closed cell is the
curl of the Berry connection of any normalized cylinder section. -/
theorem wannier_rank_one_cell_projector_curvature {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (u : ι → ℝ × ℝ → ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => Q k i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hRank : ∀ k, (Q k).rank = 1) (hHerm : ∀ k, (Q k).IsHermitian)
    (hFixed : ∀ k, k.1 ∈ Icc (0 : ℝ) 1 → Q k *ᵥ (fun i => u i k) = fun i => u i k)
    (k : ℝ × ℝ) (hk : k ∈ Icc ((0, 0) : ℝ × ℝ) (1, 1)) :
    wannierProjectorTraceCurvature Q (1, 0) (0, 1) k =
      berryConnectionCurl (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k := by
  classical
  let U (q : ℝ × ℝ) : Matrix ι (Fin 1) ℂ := Matrix.of (fun i _ => u i q)
  let R (q : ℝ × ℝ) : Matrix ι ι ℂ := U q * (U q)ᴴ
  have hU (i : ι) (j : Fin 1) : ContDiff ℝ 2 (fun q => U q i j) := hu i
  have hIso (q : ℝ × ℝ) : (U q)ᴴ * U q = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa only [U, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.star_def]
      using hNorm q
  have hREntry (q : ℝ × ℝ) (i j : ι) : R q i j = u i q * conj (u j q) := by
    simp [R, U, Matrix.mul_apply, Fin.sum_univ_one]
  let C := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hkC : k ∈ C := ⟨⟨hk.1.1, hk.2.1⟩, ⟨hk.1.2, hk.2.2⟩⟩
  have hEq : EqOn Q R C := by
    intro q hq
    calc
      _ = Matrix.of (fun i j => u i q * conj (u j q)) :=
        cylinder_rank_one_outer (Q q) (fun i => u i q) (hRank q) (hHerm q)
          (hFixed q hq.1) (hNorm q)
      _ = _ := by ext i j; exact (hREntry q i j).symm
  have hRDiff (i j : ι) : Differentiable ℝ (fun q => R q i j) := by
    simp only [hREntry]
    exact ((hu i).differentiable (by norm_num)).mul
      (Complex.conjCLE.toContinuousLinearMap.differentiable.comp ((hu j).differentiable (by norm_num)))
  have hUnique : UniqueDiffWithinAt ℝ C k :=
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) k hkC
  have hDeriv (w : ℝ × ℝ) : wannierProjectorDerivative Q k w = wannierProjectorDerivative R k w := by
    ext i j
    have hEqEntry : EqOn (fun q => Q q i j) (fun q => R q i j) C := by
      intro q hq
      change Q q i j = R q i j
      rw [hEq hq]
    have hEqD : fderiv ℝ (fun q => Q q i j) k = fderiv ℝ (fun q => R q i j) k := by
      rw [← (hDiff i j k).fderivWithin hUnique, ← (hRDiff i j k).fderivWithin hUnique]
      exact fderivWithin_congr' hEqEntry hkC
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℂ => A w) hEqD
  have hTrace : wannierProjectorTraceCurvature Q (1, 0) (0, 1) k =
      wannierProjectorTraceCurvature R (1, 0) (0, 1) k := by
    unfold wannierProjectorTraceCurvature
    rw [hEq hkC, hDeriv, hDeriv]
  rw [hTrace]
  have hConn (v : ℝ × ℝ) :
      berrySectionConnection (fun p : ι × Fin 1 => fun q => U q p.1 p.2) v =
        berrySectionConnection u v := by
    funext q
    unfold berrySectionConnection
    change (∑ p : ι × Fin 1, conj (u p.1 q) * fderiv ℝ (u p.1) q v).im =
      (∑ i, conj (u i q) * fderiv ℝ (u i) q v).im
    rw [Fintype.sum_prod_type]
    simp
  simpa only [R, hConn] using wannier_composite_projector_curvature_eq_curl U hU hIso k

/-- Zero projector Berry flux gives localized rank-one Wannier coefficients in
two dimensions as soon as a smooth normalized cylinder section is given. -/
theorem wannier_rank_one_localization_of_projector_flux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
    (u : ι → ℝ × ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hFixed : ∀ k, k.1 ∈ Icc (0 : ℝ) 1 →
      wannierUnitCylinderProjector P k *ᵥ (fun i => u i k) = fun i => u i k)
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (wannierUnitCylinderProjector P) (1, 0) (0, 1) k) = 0) :
    ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  let Q := wannierUnitCylinderProjector P
  let realPack (k : ℝ × ℝ) : Fin 2 → ℝ := ![2 * Real.pi * k.1, 2 * Real.pi * k.2]
  let complexPack (k : ℝ × ℝ) : Fin 2 → ℂ := fun j => (realPack k j : ℂ)
  have hPack (k : ℝ × ℝ) : P (complexPack k) = Q k := by
    apply congrArg P
    funext j
    fin_cases j <;> rfl
  have hQRank (k : ℝ × ℝ) : (Q k).rank = 1 := by rw [← hPack]; exact hRank (realPack k)
  have hQHerm (k : ℝ × ℝ) : (Q k).IsHermitian := by rw [← hPack]; exact hHerm (realPack k)
  have hQPer (y : ℝ) : Q (1, y) = Q (0, y) := by
    have he : complexPack (1, y) = Function.update (complexPack (0, y)) 0
        (complexPack (0, y) 0 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [complexPack, realPack, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hPack (1, y), ← hPack (0, y), he, hPer]
  have hPDiff (i j : ι) (k : ℝ × ℝ) :
      DifferentiableAt ℝ (fun z => P z i j) (complexPack k) :=
    (((hHol i j) _ (hReal (realPack k))).differentiableAt
      (hs.mem_nhds (hReal (realPack k)))).restrictScalars ℝ
  have hPackDiff : Differentiable ℝ complexPack := by
    intro k
    refine differentiableAt_pi.mpr fun j => ?_
    fin_cases j
    · exact Complex.ofRealCLM.differentiableAt.comp k (differentiableAt_fst.const_mul _)
    · exact Complex.ofRealCLM.differentiableAt.comp k (differentiableAt_snd.const_mul _)
  have hQDiff (i j : ι) : Differentiable ℝ (fun k => Q k i j) := by
    intro k
    have hd := (hPDiff i j k).comp k (hPackDiff k)
    change DifferentiableAt ℝ (fun q => P (complexPack q) i j) k at hd
    simpa only [hPack] using hd
  obtain ⟨hg, hUnit, hSeam⟩ := wannier_rank_one_cylinder_edge_phase Q u hu hNorm hQPer
    (fun y => hQRank (0, y)) (fun y => hFixed (0, y) (by norm_num))
    (fun y => hFixed (1, y) (by norm_num))
  have hUFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0 := by
    refine Eq.trans ?_ hFlux
    apply setIntegral_congr_fun measurableSet_Icc
    intro k hk
    exact (wannier_rank_one_cell_projector_curvature Q u hQDiff hu hNorm hQRank hQHerm hFixed k hk).symm
  exact wannier_rank_one_localization_of_cylinder_zero_flux P s hs hReal hHol hPer hIdem hRank
    hB hUpper u (wannierCylinderEdgeOverlap u) hu (hg.of_le (by norm_num)) hUnit hNorm
    hVertical hSeam (fun x hx y _ => hFixed (x, y) hx) hUFlux

end Coelestis.SolidElectronic
