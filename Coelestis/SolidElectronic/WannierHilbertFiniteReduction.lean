import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# BS-15 · Fixed finite-dimensional reduction of Bloch projector families

Over a compact parameter space, finitely many sampled ranges of an
operator-norm continuous finite-rank projector family generate one
subspace that approximately contains every fiber. Orthogonal compression
to this subspace is uniformly bounded below on the fibers. A Neumann
inverse then gives an orthogonal projection onto the compressed fibers
and explicit mutually inverse maps on the ranges.

For the finite-rank Bloch bundle and its relation to Wannier localization
see Panati, https://arxiv.org/abs/math-ph/0601034, and Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Metric Set Topology
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

/-- A fixed finite-dimensional subspace uniformly approximates all the
ranges of a norm-continuous finite-rank projector family on a compact space. -/
theorem wannier_compact_family_finite_range_approximation
    {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : K → E →L[ℂ] E) (hP : Continuous P)
    (hIdem : ∀ k, P k * P k = P k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule ℂ E, ∃ hW : FiniteDimensional ℂ W,
      letI := hW
      ∀ k v, v ∈ (P k).toLinearMap.range →
        ‖v - W.starProjection v‖ ≤ ε * ‖v‖ := by
  let U (k : K) := P ⁻¹' Metric.ball (P k) ε
  have hU (k : K) : IsOpen (U k) := Metric.isOpen_ball.preimage hP
  have hCover : (univ : Set K) ⊆ ⋃ k, U k := fun k _ =>
    mem_iUnion.mpr ⟨k, show P k ∈ Metric.ball (P k) ε from Metric.mem_ball_self hε⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hCover
  let W : Submodule ℂ E := s.sup fun k => (P k).toLinearMap.range
  letI (k : K) : FiniteDimensional ℂ (P k).toLinearMap.range := hFinite k
  letI : FiniteDimensional ℂ W :=
    Submodule.finiteDimensional_finset_sup s (fun k => (P k).toLinearMap.range)
  refine ⟨W, inferInstance, ?_⟩
  intro k v hv
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hs (mem_univ k))
  obtain ⟨hlS, hNear⟩ := mem_iUnion.mp hl
  have hNear' : ‖P k - P l‖ < ε := by
    simpa only [U, mem_preimage, Metric.mem_ball, dist_eq_norm] using hNear
  have hFixed : P k v = v := by
    obtain ⟨u, rfl⟩ := hv
    exact congrArg (fun Q : E →L[ℂ] E => Q u) (hIdem k)
  have hLe : (P l).toLinearMap.range ≤ W :=
    Finset.le_sup (f := fun k => (P k).toLinearMap.range) hlS
  have hPL : P l v ∈ W := hLe ⟨v, rfl⟩
  calc
    ‖v - W.starProjection v‖ = Metric.infDist v W := by
      rw [← dist_eq_norm, W.dist_starProjection_eq_infDist]
    _ ≤ dist v (P l v) := Metric.infDist_le_dist_of_mem hPL
    _ = ‖(P k - P l) v‖ := by rw [dist_eq_norm, ContinuousLinearMap.sub_apply, hFixed]
    _ ≤ ‖P k - P l‖ * ‖v‖ := (P k - P l).le_opNorm v
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hNear'.le (norm_nonneg _)

private lemma selfAdjoint_projector_norm_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (hP : P * P = P) (hHerm : IsSelfAdjoint P) : ‖P‖ ≤ 1 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self P
  rw [hHerm.adjoint_eq, ← ContinuousLinearMap.mul_def, hP] at h
  by_contra! hLt
  have he := mul_lt_mul_of_pos_right hLt (zero_lt_one.trans hLt)
  rw [one_mul] at he
  exact he.ne h

private lemma compact_projection_range_fixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (hP : P * P = P) {v : E} (hv : v ∈ P.toLinearMap.range) :
    P v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact congrArg (fun A : E →L[ℂ] E => A w) hP

/-- Orthogonal compression to one fixed finite-dimensional space gives
a norm-continuous family of orthogonal projections, with uniformly
injective compression on the original fibers. The two maps restrict to
mutual inverses between the original and compressed ranges. -/
theorem wannier_compact_hilbert_projector_finite_reduction
    {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : K → E →L[ℂ] E) (hP : Continuous P)
    (hIdem : ∀ k, P k * P k = P k) (hHerm : ∀ k, IsSelfAdjoint (P k))
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range) :
    ∃ W : Submodule ℂ E, ∃ hW : FiniteDimensional ℂ W,
      letI := hW
      ∃ (A : K → E →L[ℂ] W) (B : K → W →L[ℂ] E) (Q : K → W →L[ℂ] W),
        Continuous A ∧ Continuous B ∧ Continuous Q ∧
        (∀ k, A k = W.orthogonalProjectionOnto ∘L P k) ∧
        (∀ k, ‖P k * (1 - W.starProjection) * P k‖ < 1) ∧
        (∀ k, W.subtypeL ∘L Q k ∘L W.orthogonalProjectionOnto =
          W.starProjection * P k * Ring.inverse (1 - P k * (1 - W.starProjection) * P k) *
            P k * W.starProjection) ∧
        ∀ k, IsSelfAdjoint (Q k) ∧ Q k * Q k = Q k ∧
          B k ∘L A k = P k ∧ A k ∘L B k = Q k ∧
          ∀ v ∈ (P k).toLinearMap.range, (1 / 2 : ℝ) * ‖v‖ ≤ ‖A k v‖ := by
  obtain ⟨W, hW, hApprox⟩ := wannier_compact_family_finite_range_approximation P hP hIdem hFinite
    (ε := 1 / 2) (by norm_num)
  letI : FiniteDimensional ℂ W := hW
  let π := W.starProjection
  let D (k : K) := P k * (1 - π) * P k
  let T (k : K) := 1 - D k
  let A (k : K) : E →L[ℂ] W := W.orthogonalProjectionOnto ∘L P k
  let I (k : K) := Ring.inverse (T k)
  let B (k : K) : W →L[ℂ] E := I k ∘L (P k ∘L W.subtypeL)
  let Q (k : K) : W →L[ℂ] W := A k ∘L B k
  have hNorm (k : K) : ‖D k‖ ≤ 1 / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have hPv : P k v ∈ (P k).toLinearMap.range := ⟨v, rfl⟩
    have hPnorm := selfAdjoint_projector_norm_le_one (P k) (hIdem k) (hHerm k)
    change ‖P k (P k v - π (P k v))‖ ≤ (1 / 2 : ℝ) * ‖v‖
    calc
      _ ≤ ‖P k‖ * ‖P k v - π (P k v)‖ := (P k).le_opNorm _
      _ ≤ (1 : ℝ) * ((1 / 2 : ℝ) * ‖P k v‖) :=
        mul_le_mul hPnorm (hApprox k (P k v) hPv) (norm_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left
          (((P k).le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hPnorm (norm_nonneg v)))
          (by norm_num)
  have hUnit (k : K) : IsUnit (T k) :=
    (Units.oneSub (D k) ((hNorm k).trans_lt (by norm_num))).isUnit
  have hT : Continuous T := continuous_const.sub ((hP.mul continuous_const).mul hP)
  have hI : Continuous I := continuous_iff_continuousAt.mpr fun k => by
    have he : ContinuousAt Ring.inverse (T k) := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt (hUnit k).unit
    exact he.comp hT.continuousAt
  have hA : Continuous A := continuous_const.clm_comp hP
  have hB : Continuous B := hI.clm_comp (hP.clm_comp continuous_const)
  have hQ : Continuous Q := hA.clm_comp hB
  have hπ : IsSelfAdjoint π := isSelfAdjoint_starProjection W
  have hTself (k : K) : IsSelfAdjoint (T k) := by
    change star (1 - P k * (1 - π) * P k) = _
    simp only [star_sub, star_mul, star_one, (hHerm k).star_eq, hπ.star_eq, mul_assoc, T, D]
  have hAAdj (k : K) : (A k)† = P k ∘L W.subtypeL := by
    simp only [A, ContinuousLinearMap.adjoint_comp, (hHerm k).adjoint_eq,
      W.adjoint_orthogonalProjectionOnto]
  have hTP (k : K) : T k * P k = (A k)† ∘L A k := by
    calc
      T k * P k = P k - (P k * (1 - π)) * (P k * P k) := by
        dsimp only [T, D]
        noncomm_ring
      _ = P k * π * P k := by
        rw [hIdem k, mul_sub, mul_one, sub_mul, hIdem k]
        abel
      _ = (A k)† ∘L A k := by
        simp only [hAAdj, A, π, Submodule.starProjection, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_assoc]
  have hBA (k : K) : B k ∘L A k = P k := by
    change (I k ∘L (P k ∘L W.subtypeL)) ∘L A k = P k
    rw [ContinuousLinearMap.comp_assoc, ← hAAdj, ← hTP, ← ContinuousLinearMap.mul_def]
    exact Ring.inverse_mul_cancel_left _ _ (hUnit k)
  have hAP (k : K) : A k ∘L P k = A k := by
    dsimp only [A]
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, hIdem]
  have hExtend (k : K) : W.subtypeL ∘L Q k ∘L W.orthogonalProjectionOnto =
      π * P k * I k * P k * π := by
    simp only [Q, A, B, π, Submodule.starProjection, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  refine ⟨W, hW, A, B, Q, hA, hB, hQ, fun _ => rfl,
    (fun k => (hNorm k).trans_lt (by norm_num)), hExtend,
    fun k => ⟨?_, ?_, hBA k, rfl, ?_⟩⟩
  · have hIself : (I k)† = I k := (hTself k).ringInverse.adjoint_eq
    change (A k ∘L B k)† = A k ∘L B k
    simp only [B, ← hAAdj, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hIself, ContinuousLinearMap.comp_assoc]
  · change (A k ∘L B k) ∘L (A k ∘L B k) = A k ∘L B k
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (B k) (A k) (B k),
      hBA, ← ContinuousLinearMap.comp_assoc, hAP]
  · intro v hv
    have hFixed := compact_projection_range_fixed (P k) (hIdem k) hv
    have hBound := hApprox k v hv
    have hTriangle : ‖v‖ ≤ ‖v - π v‖ + ‖π v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - π v) (π v)
    have hAV : ‖A k v‖ = ‖π v‖ := by
      change ‖W.orthogonalProjectionOnto (P k v)‖ = ‖π v‖
      rw [hFixed] <;> rfl
    rw [hAV]
    linarith

/-- Operators factoring both projections restrict to mutually inverse
linear maps on their ranges. -/
theorem wannier_compressed_ranges_linear_equiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hP : P * P = P) (hQ : Q * Q = Q) (hBA : B ∘L A = P) (hAB : A ∘L B = Q) :
    Nonempty (P.toLinearMap.range ≃ₗ[ℂ] Q.toLinearMap.range) := by
  have hPfix (v : P.toLinearMap.range) : P v = v := by
    obtain ⟨x, hx⟩ := v.property
    change P x = (v : E) at hx
    rw [← hx]
    exact congrArg (fun L : E →L[ℂ] E => L x) hP
  have hQfix (v : Q.toLinearMap.range) : Q v = v := by
    obtain ⟨x, hx⟩ := v.property
    change Q x = (v : F) at hx
    rw [← hx]
    exact congrArg (fun L : F →L[ℂ] F => L x) hQ
  have hAmap (v : P.toLinearMap.range) : A v ∈ Q.toLinearMap.range := by
    refine ⟨A v, ?_⟩
    change Q (A v) = A v
    rw [← hAB]
    change A (B (A v)) = A v
    rw [show B (A v) = P v from congrArg (fun L : E →L[ℂ] E => L v) hBA, hPfix]
  have hBmap (v : Q.toLinearMap.range) : B v ∈ P.toLinearMap.range := by
    refine ⟨B v, ?_⟩
    change P (B v) = B v
    rw [← hBA]
    change B (A (B v)) = B v
    rw [show A (B v) = Q v from congrArg (fun L : F →L[ℂ] F => L v) hAB, hQfix]
  let e : P.toLinearMap.range ≃ₗ[ℂ] Q.toLinearMap.range := {
    toFun := fun v => ⟨A v, hAmap v⟩
    invFun := fun v => ⟨B v, hBmap v⟩
    left_inv := by
      intro v
      apply Subtype.ext
      exact (congrArg (fun L : E →L[ℂ] E => L v) hBA).trans (hPfix v)
    right_inv := by
      intro v
      apply Subtype.ext
      exact (congrArg (fun L : F →L[ℂ] F => L v) hAB).trans (hQfix v)
    map_add' := by
      intro u v
      apply Subtype.ext
      exact map_add A (u : E) (v : E)
    map_smul' := by
      intro c v
      apply Subtype.ext
      exact map_smul A c (v : E) }
  exact ⟨e⟩

/-- Finite compression preserves the fiber rank. -/
theorem wannier_compressed_ranges_finrank_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hP : P * P = P) (hQ : Q * Q = Q) (hBA : B ∘L A = P) (hAB : A ∘L B = Q) :
    Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ Q.toLinearMap.range := by
  obtain ⟨e⟩ := wannier_compressed_ranges_linear_equiv P Q A B hP hQ hBA hAB
  exact e.finrank_eq

/-- The finite-dimensional compression has an analytic extension on the
open set where its Neumann defect has norm strictly below one. -/
theorem wannier_hilbert_compression_analytic
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : X → E →L[ℂ] E) (s : Set X) (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] :
    let π := W.starProjection
    let D (z : X) := F z * (1 - π) * F z
    let t := s ∩ {z | ‖D z‖ < 1}
    IsOpen t ∧ AnalyticOnNhd ℂ
      (fun z => π * F z * Ring.inverse (1 - D z) * F z * π) t := by
  let π := W.starProjection
  let D (z : X) := F z * (1 - π) * F z
  let t := s ∩ {z | ‖D z‖ < 1}
  have hD : AnalyticOnNhd ℂ D s := fun z hz =>
    ((hF z hz).mul analyticAt_const).mul (hF z hz)
  have ht : IsOpen t := by
    have he : t = s ∩ D ⁻¹' Metric.ball 0 1 := by
      ext z
      simp [t, Metric.mem_ball, dist_zero_right]
    rw [he]
    exact hD.continuousOn.isOpen_inter_preimage hs Metric.isOpen_ball
  refine ⟨ht, ?_⟩
  intro z hz
  have hzD : ‖D z‖ < 1 := hz.2
  have hUnit : IsUnit (1 - D z) := (Units.oneSub (D z) hzD).isUnit
  have hInverse : AnalyticAt ℂ Ring.inverse (1 - D z) := by
    simpa only [IsUnit.unit_spec] using
      (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) hUnit.unit)
  have hT : AnalyticAt ℂ (fun w => 1 - D w) z := analyticAt_const.sub (hD z hz.1)
  have hInv : AnalyticAt ℂ (fun w => Ring.inverse (1 - D w)) z :=
    hInverse.comp (f := fun w => 1 - D w) hT
  exact ((((analyticAt_const.mul (hF z hz.1)).mul hInv).mul (hF z hz.1)).mul analyticAt_const)

/-- An analytic Hilbert-space projector extension restricts to an
analytic finite-dimensional model of the same fibers on the compact
real parameter space. -/
theorem wannier_compact_hilbert_analytic_finite_model
    {K X E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : K → X) (hx : Continuous x) (s : Set X) (hs : IsOpen s)
    (F : X → E →L[ℂ] E) (hF : AnalyticOnNhd ℂ F s) (hReal : ∀ k, x k ∈ s)
    (hIdem : ∀ k, F (x k) * F (x k) = F (x k))
    (hHerm : ∀ k, IsSelfAdjoint (F (x k)))
    (hFinite : ∀ k, FiniteDimensional ℂ (F (x k)).toLinearMap.range) :
    ∃ W : Submodule ℂ E, ∃ hW : FiniteDimensional ℂ W,
      letI := hW
      ∃ (A : K → E →L[ℂ] W) (B : K → W →L[ℂ] E) (G : X → W →L[ℂ] W) (t : Set X),
        Continuous A ∧ Continuous B ∧ IsOpen t ∧ t ⊆ s ∧ (∀ k, x k ∈ t) ∧
        AnalyticOnNhd ℂ G t ∧ (∀ z w, F z = F w → G z = G w) ∧
        ∀ k, IsSelfAdjoint (G (x k)) ∧ G (x k) * G (x k) = G (x k) ∧
          B k ∘L A k = F (x k) ∧ A k ∘L B k = G (x k) ∧
          Module.finrank ℂ (G (x k)).toLinearMap.range =
            Module.finrank ℂ (F (x k)).toLinearMap.range := by
  let P := F ∘ x
  have hP : Continuous P := hF.continuousOn.comp_continuous hx hReal
  obtain ⟨W, hW, A, B, Q, hA, hB, _, _, hDefect, hExtend, hQ⟩ :=
    wannier_compact_hilbert_projector_finite_reduction P hP hIdem hHerm hFinite
  letI : FiniteDimensional ℂ W := hW
  let π := W.starProjection
  let D (z : X) := F z * (1 - π) * F z
  let t := s ∩ {z | ‖D z‖ < 1}
  let R (z : X) := π * F z * Ring.inverse (1 - D z) * F z * π
  obtain ⟨ht, hR⟩ := wannier_hilbert_compression_analytic F s hs hF W
  let C : (E →L[ℂ] E) →L[ℂ] (W →L[ℂ] W) :=
    (ContinuousLinearMap.compL ℂ W E W W.orthogonalProjectionOnto).comp
      ((ContinuousLinearMap.compL ℂ W E E).flip W.subtypeL)
  let G (z : X) := C (R z)
  have hG : AnalyticOnNhd ℂ G t := by
    intro z hz
    have hC : AnalyticAt ℂ (fun L : E →L[ℂ] E => C L) (R z) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := E →L[ℂ] E) (F := W →L[ℂ] W) C (R z)
    exact hC.comp (f := R) (hR z hz)
  have hGQ (k : K) : G (x k) = Q k := by
    apply ContinuousLinearMap.ext
    intro v
    change W.orthogonalProjectionOnto (R (x k) (W.subtypeL v)) = Q k v
    have hR' : R (x k) = W.subtypeL ∘L Q k ∘L W.orthogonalProjectionOnto := (hExtend k).symm
    rw [hR']
    change W.orthogonalProjectionOnto
      (W.subtypeL (Q k (W.orthogonalProjectionOnto (W.subtypeL v)))) = Q k v
    change W.orthogonalProjectionOnto
      (↑(Q k (W.orthogonalProjectionOnto (v : E))) : E) = Q k v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hGcongr (z w : X) (he : F z = F w) : G z = G w := by
    simp only [G, R, D, he]
  refine ⟨W, hW, A, B, G, t, hA, hB, ht, inter_subset_left,
    (fun k => ⟨hReal k, hDefect k⟩), hG, hGcongr, ?_⟩
  intro k
  have hk := hQ k
  rw [hGQ k]
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
    (wannier_compressed_ranges_finrank_eq (P k) (Q k) (A k) (B k)
      (hIdem k) hk.2.1 hk.2.2.1 hk.2.2.2.1).symm⟩

/-- The continuous compression maps give a homeomorphism of the total
spaces of the ranges, over the unchanged parameter space. -/
theorem wannier_compressed_range_bundle_homeomorphism
    {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : K → E →L[ℂ] E) (Q : K → F →L[ℂ] F)
    (A : K → E →L[ℂ] F) (B : K → F →L[ℂ] E)
    (hA : Continuous A) (hB : Continuous B)
    (hP : ∀ k, P k * P k = P k) (hQ : ∀ k, Q k * Q k = Q k)
    (hBA : ∀ k, B k ∘L A k = P k) (hAB : ∀ k, A k ∘L B k = Q k) :
    ∃ e : {kv : K × E // kv.2 ∈ (P kv.1).toLinearMap.range} ≃ₜ
        {kv : K × F // kv.2 ∈ (Q kv.1).toLinearMap.range},
      (∀ kv, (e kv).val = (kv.val.1, A kv.val.1 kv.val.2)) ∧
      (∀ kv, (e.symm kv).val = (kv.val.1, B kv.val.1 kv.val.2)) := by
  let S := {kv : K × E // kv.2 ∈ (P kv.1).toLinearMap.range}
  let T := {kv : K × F // kv.2 ∈ (Q kv.1).toLinearMap.range}
  have hAmap (kv : S) : A kv.val.1 kv.val.2 ∈ (Q kv.val.1).toLinearMap.range := by
    let k := kv.val.1
    let v := kv.val.2
    refine ⟨A k v, ?_⟩
    have hFix := compact_projection_range_fixed (P k) (hP k) kv.property
    change Q k (A k v) = A k v
    rw [← hAB]
    change A k (B k (A k v)) = A k v
    rw [show B k (A k v) = P k v from congrArg (fun L : E →L[ℂ] E => L v) (hBA k), hFix]
  have hBmap (kv : T) : B kv.val.1 kv.val.2 ∈ (P kv.val.1).toLinearMap.range := by
    let k := kv.val.1
    let v := kv.val.2
    refine ⟨B k v, ?_⟩
    have hFix := compact_projection_range_fixed (Q k) (hQ k) kv.property
    change P k (B k v) = B k v
    rw [← hBA]
    change B k (A k (B k v)) = B k v
    rw [show A k (B k v) = Q k v from congrArg (fun L : F →L[ℂ] F => L v) (hAB k), hFix]
  let a (kv : S) : T := ⟨(kv.val.1, A kv.val.1 kv.val.2), hAmap kv⟩
  let b (kv : T) : S := ⟨(kv.val.1, B kv.val.1 kv.val.2), hBmap kv⟩
  have ha : Continuous a :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hA.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
        (continuous_snd.comp continuous_subtype_val))).subtype_mk hAmap
  have hb : Continuous b :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hB.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
        (continuous_snd.comp continuous_subtype_val))).subtype_mk hBmap
  let e : S ≃ₜ T := {
    toFun := a
    invFun := b
    continuous_toFun := ha
    continuous_invFun := hb
    left_inv := by
      intro kv
      apply Subtype.ext
      apply Prod.ext
      · rfl
      exact (congrArg (fun L : E →L[ℂ] E => L kv.val.2) (hBA kv.val.1)).trans
        (compact_projection_range_fixed (P kv.val.1) (hP kv.val.1) kv.property)
    right_inv := by
      intro kv
      apply Subtype.ext
      apply Prod.ext
      · rfl
      exact (congrArg (fun L : F →L[ℂ] F => L kv.val.2) (hAB kv.val.1)).trans
        (compact_projection_range_fixed (Q kv.val.1) (hQ kv.val.1) kv.property) }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩

end Coelestis.SolidElectronic
