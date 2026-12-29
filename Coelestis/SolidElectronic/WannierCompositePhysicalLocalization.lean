import Coelestis.SolidElectronic.WannierFermiGapContours
import Coelestis.SolidElectronic.WannierLocalSpectralContours

/-!
# BS-15 · Localization of a composite periodic Schrödinger cluster

Two continuous reciprocal-periodic energy thresholds in fiber spectral gaps
select all bands between them. A circle with endpoints at the two thresholds
can be frozen locally. Local analytic projections agree on their real overlaps,
their common finite rank is constant, and the periodic Bloch trivialization
identifies translated contours. The resulting projection satisfies the intrinsic
three-face localization criterion.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

private abbrev RealMomentum := Fin 3 → ℝ
private abbrev ComplexMomentum := Fin 3 → ℂ

private def realMomentumEmbedding (x : RealMomentum) : ComplexMomentum := fun i => x i

private lemma composite_embed_add (x y : RealMomentum) :
    realMomentumEmbedding (x + y) = realMomentumEmbedding x + realMomentumEmbedding y := by
  funext i
  exact Complex.ofReal_add _ _

private lemma riesz_eq_real_occupied {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (C : Finset ι) (hC : ∀ i, i ∈ C ↔ (eig i : ℂ) ∈ ball c R) :
    wannierGraphRiesz J H c R = wannierRealOccupiedProjector b C := by
  let W := Submodule.span ℂ (range (fun i : C => b i))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let P := wannierGraphRiesz J H c R
  obtain ⟨hPP, hSelf, hRange, _⟩ :=
    wannier_graph_riesz_hilbert_eigencluster J H c hR hRes b u eig hJ hEig C hC
  change P * P = P at hPP
  change IsSelfAdjoint P at hSelf
  change P.toLinearMap.range = W at hRange
  have hCom := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSelf
  change P = W.starProjection
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hRange]
    exact ⟨v, rfl⟩
  · intro w hw
    rw [← hRange] at hw
    obtain ⟨a, rfl⟩ := hw
    have hFixed : P (P a) = P a := congrArg (fun L : E →L[ℂ] E => L a) hPP
    have h := hCom v (P a)
    change inner ℂ (P v) (P a) = inner ℂ v (P (P a)) at h
    change inner ℂ (v - P v) (P a) = 0
    rw [inner_sub_left, h, hFixed, sub_self]

private lemma conjugation_fiber {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P U : E →L[ℂ] E) (hP : P * P = P) (hHerm : IsSelfAdjoint P)
    (hU : IsUnit U) (hUStar : star U = Ring.inverse U) :
    let Q := U * P * Ring.inverse U
    Q * Q = Q ∧ IsSelfAdjoint Q ∧
      Module.finrank ℂ Q.toLinearMap.range = Module.finrank ℂ P.toLinearMap.range := by
  intro Q
  let B := Ring.inverse U
  have hBU : B * U = 1 := Ring.inverse_mul_cancel U hU
  have hQ : Q * Q = Q := by
    calc
      _ = U * P * (B * U) * P * B := by dsimp only [Q]; noncomm_ring
      _ = _ := by rw [hBU, mul_one, mul_assoc U P P, hP] <;> rfl
  have hBStar : star B = U := by
    change star (Ring.inverse U) = U
    rw [← hUStar, star_star]
  have hAdj : IsSelfAdjoint Q := by
    change star (U * P * B) = U * P * B
    simpa only [star_mul, hBStar, hHerm.star_eq, hUStar, mul_assoc, B]
  have hBack : (P * B).comp (U * P) = P := by
    change (P * B) * (U * P) = P
    calc
      _ = P * (B * U) * P := by noncomm_ring
      _ = _ := by rw [hBU, mul_one, hP]
  have hForward : (U * P).comp (P * B) = Q := by
    change (U * P) * (P * B) = Q
    calc
      _ = U * (P * P) * B := by noncomm_ring
      _ = _ := by rw [hP] <;> rfl
  exact ⟨hQ, hAdj,
    (wannier_compressed_ranges_finrank_eq P Q (U * P) (P * B) hP hQ hBack hForward).symm⟩

private lemma reciprocal_update_as_add (z : ComplexMomentum) (k : Fin 3) :
    Function.update z k (z k + 2 * Real.pi) =
      z + realMomentumEmbedding (Pi.single k (2 * Real.pi)) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [realMomentumEmbedding]
  · simp [realMomentumEmbedding, Function.update_of_ne hi, Pi.single_eq_of_ne hi]

private lemma close_projections_rank_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E →L[ℂ] E) (hP : P * P = P)
    [FiniteDimensional ℂ Q.toLinearMap.range] (hClose : ‖P - Q‖ < 1) :
    Module.finrank ℂ P.toLinearMap.range ≤ Module.finrank ℂ Q.toLinearMap.range := by
  let A := Q.toLinearMap.rangeRestrict.comp P.toLinearMap.range.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  apply (injective_iff_map_eq_zero A).mpr
  intro v hv
  have hQv : Q v.val = 0 := congrArg Subtype.val hv
  have hPv : P v.val = v.val := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw]
    exact DFunLike.congr_fun hP w
  have hOp := (P - Q).le_opNorm v.val
  change ‖P v.val - Q v.val‖ ≤ ‖P - Q‖ * ‖v.val‖ at hOp
  rw [hPv, hQv, sub_zero] at hOp
  apply Subtype.ext
  change v.val = 0
  by_contra hn
  have hp : 0 < ‖v.val‖ := norm_pos_iff.mpr hn
  have he := mul_lt_mul_of_pos_right hClose hp
  linarith

private lemma intrinsic_cell_phase_unit (μ : Measure (Fin 3 → unitInterval))
    (z : Fin 3 → ℂ) : IsUnit (wannierCellBlochPhase μ wannierUnitCubeCoordinates z) := by
  let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
  have hMul (w : Fin 3 → ℂ) : U w * U (-w) = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    change U w (U (-w) f) =ᵐ[μ] f
    filter_upwards [wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates w (U (-w) f),
      wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates (-w) f] with x h₁ h₂
    let a := ∑ k, w k * (I * (wannierUnitCubeCoordinates k x : ℂ))
    let b := ∑ k, (-w) k * (I * (wannierUnitCubeCoordinates k x : ℂ))
    have hab : b = -a := by simp [a, b, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    change U w (U (-w) f) x = f x
    rw [h₁, h₂]
    change Complex.exp a * (Complex.exp b * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, hab, add_neg_cancel, Complex.exp_zero, one_mul]
  exact ⟨⟨U z, U (-z), hMul z, by simpa only [neg_neg] using hMul (-z)⟩, rfl⟩

/-- Moving reciprocal-periodic endpoints identify the same Riesz cut at
translated momenta. Local resolvent circles glue and give a positive constant
cluster rank from nonemptiness at one real momentum. -/
theorem wannier_periodic_window_contours_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ z j v,
      H (Function.update z j (z j + 2 * Real.pi)) (S j v) = T j (H z v))
    (hTriv : ∀ z j, U (Function.update z j (z j + 2 * Real.pi)) *
      (T j).toContinuousLinearMap = U z)
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
      star (U z) = Ring.inverse (U z))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ) (C : (Fin 3 → ℝ) → Finset ι)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (α β : (Fin 3 → ℝ) → ℝ)
    (hαper : ∀ j, Function.Periodic α (Pi.single j (2 * Real.pi)))
    (hβper : ∀ j, Function.Periodic β (Pi.single j (2 * Real.pi)))
    (hOrder : ∀ x, α x < β x) (x₀ : Fin 3 → ℝ) (hNonempty : (C x₀).Nonempty)
    (hLocal : ∀ x : Fin 3 → ℝ,
      let c := wannierGapCircleCenter (α x) (β x)
      let R := wannierGapCircleRadius (α x) (β x)
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H (fun i => (y i : ℂ)))) ∧
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R) :
    let p (x : Fin 3 → ℝ) :=
      let z := fun i => (x i : ℂ)
      U z * wannierRealOccupiedProjector (b x) (C x) * Ring.inverse (U z)
    ∃ (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t ∧ Q (fun j => (x j : ℂ)) = p x) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro p
  let a (j : Fin 3) : Fin 3 → ℝ := Pi.single j (2 * Real.pi)
  have hPeriod (j : Fin 3) : Function.Periodic p (a j) := by
    intro x
    let y := x + a j
    let z := realMomentumEmbedding x
    let z' := realMomentumEmbedding y
    have hShift : Function.update z j (z j + 2 * Real.pi) = z' := by
      rw [reciprocal_update_as_add]
      exact (composite_embed_add x (a j)).symm
    let c := wannierGapCircleCenter (α x) (β x)
    let R := wannierGapCircleRadius (α x) (β x)
    have hR : 0 < R := half_pos (sub_pos.mpr (hOrder x))
    obtain ⟨hRes, hCX⟩ := (hLocal x).self_of_nhds
    obtain ⟨hResY, hCY⟩ := (hLocal y).self_of_nhds
    have ha : α y = α x := hαper j x
    have hb : β y = β x := hβper j x
    rw [ha, hb] at hResY hCY
    have hHCov (v : D) : H z' (S j v) = T j (H z v) := by
      rw [← hShift]
      exact hCov z j v
    have hPX := riesz_eq_real_occupied J (H z) c hR hRes (b x) (u x) (eig x)
      (hJ x) (hEig x) (C x) hCX
    have hPY := riesz_eq_real_occupied J (H z') c hR hResY (b y) (u y) (eig y)
      (hJ y) (hEig y) (C y) hCY
    let A := (T j).toContinuousLinearMap
    let B := (T j).symm.toContinuousLinearMap
    have hBA : B * A = 1 := by
      apply ContinuousLinearMap.ext
      exact (T j).symm_apply_apply
    have hConj : wannierGraphRiesz J (H z') c R =
        A * wannierGraphRiesz J (H z) c R * B := by
      rw [wannier_graph_riesz_covariance J (H z) (H z') (S j) (T j) (hInc j) hHCov c hR.le] <;> rfl
    have hTwist : U z' * A = U z := by
      rw [← hShift]
      exact hTriv z j
    have hRight : U z' * (A * Ring.inverse (U z)) = 1 := by
      rw [← mul_assoc, hTwist, Ring.mul_inverse_cancel _ (hUnit z)]
    have hInverse : Ring.inverse (U z') = A * Ring.inverse (U z) := by
      have h := congrArg (fun L : E →L[ℂ] E => Ring.inverse (U z') * L) hRight
      rw [← mul_assoc, Ring.inverse_mul_cancel _ (hUnit z'), one_mul, mul_one] at h
      exact h.symm
    change U z' * wannierRealOccupiedProjector (b y) (C y) * Ring.inverse (U z') =
      U z * wannierRealOccupiedProjector (b x) (C x) * Ring.inverse (U z)
    rw [← hPX, ← hPY, hConj, hInverse]
    calc
      _ = (U z' * A) * wannierGraphRiesz J (H z) c R * ((B * A) * Ring.inverse (U z)) := by
        noncomm_ring
      _ = _ := by rw [hBA, hTwist, one_mul]
  have hLocal' (x : RealMomentum) : ∃ δ : ℝ, 0 < δ ∧ ∃ f : ComplexMomentum → E →L[ℂ] E,
      AnalyticOnNhd ℂ f (ball (realMomentumEmbedding x) δ) ∧
      ∀ y : RealMomentum, realMomentumEmbedding y ∈ ball (realMomentumEmbedding x) δ →
        f (realMomentumEmbedding y) = p y := by
    let c := wannierGapCircleCenter (α x) (β x)
    let R := wannierGapCircleRadius (α x) (β x)
    have hR : 0 < R := half_pos (sub_pos.mpr (hOrder x))
    have hAt := hLocal x
    obtain ⟨δ, hδ, hWithin⟩ := Metric.mem_nhds_iff.mp hAt
    have hRes := ((hLocal x).self_of_nhds).1
    have hSelected (y : RealMomentum) (hy : realMomentumEmbedding y ∈
        ball (realMomentumEmbedding x) δ) :
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R := by
      apply (hWithin (show y ∈ ball x δ from ?_)).2
      rw [mem_ball, dist_pi_lt_iff hδ]
      rw [mem_ball, dist_pi_lt_iff hδ] at hy
      intro j
      simpa only [realMomentumEmbedding, Complex.isometry_ofReal.dist_eq] using hy j
    let V := {K : D →L[ℂ] E | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - K)}
    let S := H ⁻¹' V
    obtain ⟨hV, hProj⟩ := wannier_graph_riesz_analytic J c hR
    have hS : IsOpen S := hV.preimage (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt)
    obtain ⟨η, hη, hSmall⟩ := Metric.isOpen_iff.mp hS (realMomentumEmbedding x) hRes
    let G (z : ComplexMomentum) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    have hIn (z : ComplexMomentum) (hz : z ∈ ball (realMomentumEmbedding x) (min δ η)) :
        z ∈ S := hSmall ((ball_subset_ball (min_le_right δ η)) hz)
    refine ⟨min δ η, lt_min hδ hη, G, ?_, ?_⟩
    · intro z hz
      have hInv : AnalyticAt ℂ Ring.inverse (U z) := by
        simpa only [IsUnit.unit_spec] using
          (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) (hUnit z).unit)
      exact ((hU z).mul ((hProj (H z) (hIn _ hz)).comp (hH z))).mul (hInv.comp (hU z))
    · intro y hy
      have hEqual := riesz_eq_real_occupied J (H (realMomentumEmbedding y)) c hR (hIn _ hy)
        (b y) (u y) (eig y) (hJ y) (hEig y) (C y)
        (hSelected y ((ball_subset_ball (min_le_left δ η)) hy))
      change U (realMomentumEmbedding y) * wannierGraphRiesz J (H (realMomentumEmbedding y)) c R *
        Ring.inverse (U (realMomentumEmbedding y)) = p y
      rw [hEqual] <;> rfl
  obtain ⟨Q, t, ht, hReal, hQ, hPeriodic, hRealEq⟩ :=
    wannier_glue_periodic_analytic_real_balls p a hPeriod hLocal'
  have hPer (z : ComplexMomentum) (k : Fin 3) :
      Q (Function.update z k (z k + 2 * Real.pi)) = Q z := by
    rw [reciprocal_update_as_add]
    exact hPeriodic k z
  have hCount : IsLocallyConstant (fun x => (C x).card) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let c := wannierGapCircleCenter (α x) (β x)
    let R := wannierGapCircleRadius (α x) (β x)
    have hR : 0 < R := half_pos (sub_pos.mpr (hOrder x))
    let G (y : RealMomentum) := wannierGraphRiesz J (H (realMomentumEmbedding y)) c R
    obtain ⟨hResX, hCX⟩ := (hLocal x).self_of_nhds
    obtain ⟨_, hAn⟩ := wannier_graph_riesz_analytic J c hR
    have hEmbedding : Continuous realMomentumEmbedding :=
      continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
    have hChart : ContinuousAt (fun y : RealMomentum => H (realMomentumEmbedding y)) x :=
      (hH (realMomentumEmbedding x)).continuousAt.comp hEmbedding.continuousAt
    have hCont : ContinuousAt G x :=
      ContinuousAt.comp (f := fun y : RealMomentum => H (realMomentumEmbedding y)) (x := x)
        (hAn (H (realMomentumEmbedding x)) hResX).continuousAt hChart
    have hNear : ∀ᶠ y in 𝓝 x, G y ∈ ball (G x) 1 :=
      hCont (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    filter_upwards [hLocal x, hNear] with y hy hClose
    have hxData := wannier_graph_riesz_hilbert_eigencluster J (H (realMomentumEmbedding x)) c hR
      hResX (b x) (u x) (eig x) (hJ x) (hEig x) (C x) hCX
    have hyData := wannier_graph_riesz_hilbert_eigencluster J (H (realMomentumEmbedding y)) c hR
      hy.1 (b y) (u y) (eig y) (hJ y) (hEig y) (C y) hy.2
    letI : FiniteDimensional ℂ (G x).toLinearMap.range := by
      rw [hxData.2.2.1]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    letI : FiniteDimensional ℂ (G y).toLinearMap.range := by
      rw [hyData.2.2.1]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hd : ‖G y - G x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hClose
    have he : ‖G x - G y‖ < 1 := by rwa [norm_sub_rev]
    have h₁ := close_projections_rank_le (G y) (G x) hyData.1 hd
    have h₂ := close_projections_rank_le (G x) (G y) hxData.1 he
    exact (hyData.2.2.2.symm.trans (le_antisymm h₁ h₂)).trans hxData.2.2.2
  let r := (C x₀).card - 1
  have hRank (x : RealMomentum) : (C x).card = r + 1 := by
    have hPos := Finset.card_pos.mpr hNonempty
    have hEq := hCount.apply_eq_of_preconnectedSpace x x₀
    dsimp [r]
    omega
  have hFiber (x : Fin 3 → ℝ) : let z := fun i => (x i : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1 := by
    let z := realMomentumEmbedding x
    let c := wannierGapCircleCenter (α x) (β x)
    let R := wannierGapCircleRadius (α x) (β x)
    have hR : 0 < R := half_pos (sub_pos.mpr (hOrder x))
    obtain ⟨hRes, hC⟩ := (hLocal x).self_of_nhds
    have hSpectral := wannier_graph_riesz_hilbert_eigencluster J (H z) c hR hRes
      (b x) (u x) (eig x) (hJ x) (hEig x) (C x) hC
    have hEq := riesz_eq_real_occupied J (H z) c hR hRes (b x) (u x) (eig x)
      (hJ x) (hEig x) (C x) hC
    obtain ⟨hId, hAdj, hFin⟩ :=
      conjugation_fiber (wannierGraphRiesz J (H z) c R) (U z) hSpectral.1 hSpectral.2.1
        (hUnit z) (hUnitary x)
    change Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1
    have hQEq : Q z = U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z) := by
      rw [hEq]
      exact hRealEq x
    rw [hQEq]
    exact ⟨hId, hAdj, hFin.trans (hSpectral.2.2.2.trans (hRank x))⟩
  exact ⟨r, Q, t, ht, hQ, hPer, fun x => ⟨hReal x, hRealEq x⟩,
    fun x => (hFiber x).2.2,
    wannier_hilbert_intrinsic_localization_iff_flux_zero Q t ht hReal hQ hPer hFiber⟩


/-- For the actual three-dimensional periodic Schrödinger graph, the bands
strictly between two continuous reciprocal-periodic thresholds in spectral
gaps satisfy the intrinsic localization dichotomy. Nonemptiness is required
at one real fiber. The real projection is the gauged Riesz projection around
that fiber's interval. -/
theorem wannier_real_periodic_schrodinger_composite_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (α β : (Fin 3 → ℝ) → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hαper : ∀ j, Function.Periodic α (Pi.single j (2 * Real.pi)))
    (hβper : ∀ j, Function.Periodic β (Pi.single j (2 * Real.pi)))
    (hOrder : ∀ x, α x < β x) (x₀ : Fin 3 → ℝ) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hGap : ∀ x v, J v ≠ 0 →
          A x v ≠ (α x : ℂ) • J v ∧ A x v ≠ (β x : ℂ) • J v)
      (hOccupied : ∃ (e : ℝ) (v : D),
          α x₀ < e ∧ e < β x₀ ∧ J v ≠ 0 ∧ A x₀ v = (e : ℂ) • J v),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    ∃ (r : ℕ) (Q : (Fin 3 → ℂ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro μ V₀ hV₀ core D J H A hGap hOccupied U
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ core)).isComplete.completeSpace_coe
  obtain ⟨e, hCoord⟩ := wannier_physical_fiber_resolvent_coordinates V₀ hV₀
  let W := wannierFourierPhysicalPotential V₀ hV₀
  let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv W
  let m : ℝ := ‖Vc‖ + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hmV : ‖Vc‖ < m := by dsimp [m]; linarith
  let Jf (k : RealMomentum) := wannierPeriodicFreeInclusion k m hm
  let Af (k : RealMomentum) := 1 - (m : ℂ) • Jf k + Vc ∘L Jf k
  choose S hS using fun k => hCoord k m hm
  have hJ (k : RealMomentum) (v : D) : e (J v) = Jf k (S k v) := (hS k v).1
  have hH (k : RealMomentum) (v : D) : e (A k v) = Af k (S k v) := (hS k v).2
  have hVsym : Vc.IsSymmetric := by
    intro f g
    have hs := real_cell_potential_symmetric V hV
    change inner ℂ (e (W (e.symm f))) g = inner ℂ f (e (W (e.symm g)))
    have h₁ := e.inner_map_map (W (e.symm f)) (e.symm g)
    have h₂ := e.inner_map_map (e.symm f) (W (e.symm g))
    rw [e.apply_symm_apply] at h₁ h₂
    exact h₁.trans ((hs (e.symm f) (e.symm g)).trans h₂.symm)
  have hData (k : RealMomentum) := wannier_fourier_fiber_natural_spectral_data k m hm Vc hVsym hmV
  have hSym (k : RealMomentum) (v w : D) : inner ℂ (A k v) (J w) = inner ℂ (J v) (A k w) := by
    rw [← e.inner_map_map (A k v) (J w), ← e.inner_map_map (J v) (A k w)]
    rw [hH k v, hJ k w, hJ k v, hH k w]
    exact (hData k).1 (S k v) (S k w)
  have hPhys (k : RealMomentum) :
      ∃ B : Lp ℂ 2 μ →L[ℂ] D, B ∘L ((-(m : ℂ)) • J - A k) = 1 ∧
        ((-(m : ℂ)) • J - A k) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
        ∃ (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (u : ℕ → D) (eig : ℕ → ℝ),
          (∀ i, J (u i) = b i) ∧ (∀ i, A k (u i) = (eig i : ℂ) • b i) ∧
          ∀ i, -‖Vc‖ ≤ eig i := by
    obtain ⟨Bk, hLk, hRk, hCk, bk, uk, ek, hLift, hEig, hLow⟩ := (hData k).2
    obtain ⟨⟨B, hL, hR, hC⟩, b, u, hLb, hEb⟩ :=
      wannier_graph_spectral_data_transport J (A k) (Jf k) (Af k) (S k) e (hJ k) (hH k)
        (-(m : ℂ)) Bk hLk hRk hCk bk uk ek hLift hEig
    exact ⟨B, hL, hR, hC, b, u, ek, hLb, hEb, hLow⟩
  choose B hL hR hC b u eig hLift hEig hLow using hPhys
  have hInj : Function.Injective J := wannier_graph_inclusion_injective_of_eigenbasis J (A x₀)
    (-(m : ℂ)) ⟨B x₀, hL x₀, hR x₀⟩ (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀)
  have hInvertible (k : RealMomentum) (w : ℂ) (hAway : ∀ i, w ≠ (eig k i : ℂ)) :
      WannierGraphInvertible (w • J - A k) :=
    wannier_graph_invertible_off_complete_eigenvalues J (A k) hInj (hSym k) (-(m : ℂ)) w
      (B k) (hL k) (hR k) (hC k) (b k) (u k) (eig k) (hLift k) (hEig k) hAway
  let C (k : RealMomentum) : Finset ℕ :=
    ((wannier_fermi_occupied_finite J (A k) (-(m : ℂ)) (B k) (hL k) (hC k)
      (b k) (u k) (eig k) (hLift k) (hEig k) (-‖Vc‖) (β k) (hLow k)).subset
      (show {i | α k < eig k i ∧ eig k i < β k} ⊆ {i | eig k i < β k} from fun _ hi => hi.2)).toFinset
  have hMem (k : RealMomentum) (i : ℕ) : i ∈ C k ↔ α k < eig k i ∧ eig k i < β k :=
    Set.Finite.mem_toFinset _
  have hNonempty : (C x₀).Nonempty := by
    obtain ⟨d, v, hαd, hdβ, hv, hEv⟩ := hOccupied
    suffices he : ∃ i, eig x₀ i = d by
      obtain ⟨i, hi⟩ := he
      exact ⟨i, (hMem x₀ i).mpr (by rw [hi]; exact ⟨hαd, hdβ⟩)⟩
    by_contra! hAway
    obtain ⟨Bd, hBd, _⟩ := hInvertible x₀ (d : ℂ) (fun i he =>
      hAway i (Complex.ofReal_injective he).symm)
    have hz : ((d : ℂ) • J - A x₀) v = 0 := by
      change (d : ℂ) • J v - A x₀ v = 0
      rw [hEv, sub_self]
    have he := DFunLike.congr_fun hBd v
    change Bd (((d : ℂ) • J - A x₀) v) = v at he
    rw [hz, map_zero] at he
    exact hv (by rw [← he, map_zero])
  have hAnalytic : ∀ z, AnalyticAt ℂ H z :=
    wannier_bloch_graph_polynomial_analytic J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
  have hCont : Continuous A :=
    (continuous_iff_continuousAt.mpr fun z => (hAnalytic z).continuousAt).comp
      (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  have hLocal (x : RealMomentum) :
      let c := wannierGapCircleCenter (α x) (β x)
      let R := wannierGapCircleRadius (α x) (β x)
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - A y)) ∧
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R := by
    let G (d : ℝ) := (d : ℂ) • J - A x
    let O := {d : ℝ | WannierGraphInvertible (G d)}
    have hO : IsOpen O := graph_resolvent_locus_open.preimage
      ((Complex.continuous_ofReal.smul continuous_const).sub continuous_const)
    have hGapAt (d : ℝ) (hd : d = α x ∨ d = β x) : d ∈ O := by
      apply hInvertible x (d : ℂ)
      intro i he
      have hne : J (u x i) ≠ 0 := by rw [hLift]; exact (b x).orthonormal.ne_zero i
      have hEquation : A x (u x i) = (d : ℂ) • J (u x i) := by rw [hEig, hLift, he]
      rcases hd with rfl | rfl
      · exact (hGap x (u x i) hne).1 hEquation
      · exact (hGap x (u x i) hne).2 hEquation
    obtain ⟨a, ha, hA⟩ := Metric.isOpen_iff.mp hO (α x) (hGapAt _ (Or.inl rfl))
    obtain ⟨b', hb, hB⟩ := Metric.isOpen_iff.mp hO (β x) (hGapAt _ (Or.inr rfl))
    let δ := min a b' / 2
    have hδ : 0 < δ := half_pos (lt_min ha hb)
    have hδa : δ < a := by dsimp [δ]; linarith [min_le_left a b', lt_min ha hb]
    have hδb : δ < b' := by dsimp [δ]; linarith [min_le_right a b', lt_min ha hb]
    have hAvoid (i : ℕ) : eig x i ∉ Icc (α x - δ) (α x + δ) ∪ Icc (β x - δ) (β x + δ) := by
      intro hi
      have hInv : eig x i ∈ O := by
        rcases hi with hi | hi
        · apply hA
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
        · apply hB
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      obtain ⟨M, hM, _⟩ := hInv
      have hz : ((eig x i : ℂ) • J - A x) (u x i) = 0 := by
        change (eig x i : ℂ) • J (u x i) - A x (u x i) = 0
        rw [hLift, hEig, sub_self]
      have he := DFunLike.congr_fun hM (u x i)
      change M (((eig x i : ℂ) • J - A x) (u x i)) = u x i at he
      rw [hz, map_zero] at he
      exact (b x).orthonormal.ne_zero i (by rw [← hLift, ← he, map_zero])
    have hFrozen := (wannier_moving_gap_local_fixed_contour J A hCont hInj hSym (fun _ => -(m : ℂ))
      B hL hR hC b u eig hLift hEig α β x hα.continuousAt hβ.continuousAt (hOrder x) δ hδ hAvoid).2
    filter_upwards [hFrozen] with y hy
    exact ⟨hy.1, fun i => (hMem y i).trans (hy.2 i)⟩
  let P := wannierSchrodingerMomentum core
  let H₀ := wannierSchrodingerHamiltonian core
  let T := wannierCellBlochTranslation μ wannierUnitCubeCoordinates
  have hCore (k : Fin 3) : wannierSchrodingerShift k (2 * Real.pi) (T k) '' core = core :=
    wannier_periodic_schrodinger_core_shift μ V₀ hV₀ k
  choose Sshift hSshift using fun k => wannier_schrodinger_shift_closure core k (2 * Real.pi) (T k) (hCore k)
  have hInc (k : Fin 3) (v : D) : J (Sshift k v) = T k (J v) :=
    congrArg Prod.fst (hSshift k v)
  have hP (k j : Fin 3) (v : D) : P j (Sshift k v) = T k
      (P j v - if j = k then (2 * (Real.pi : ℂ)) • J v else 0) := by
    have he := congrArg (fun y : WannierSchrodingerGraph (Lp ℂ 2 μ) => y.2.1 j) (hSshift k v)
    change P j (Sshift k v) = T k (P j v - (if j = k then (2 * (Real.pi : ℂ)) else 0) • J v) at he
    split_ifs at he ⊢ <;> simpa only [zero_smul] using he
  have hH₀ (k : Fin 3) (v : D) : H₀ (Sshift k v) = T k
      (H₀ v - (4 * (Real.pi : ℂ)) • P k v + (2 * (Real.pi : ℂ))^2 • J v) := by
    have he := congrArg (fun y : WannierSchrodingerGraph (Lp ℂ 2 μ) => y.2.2) (hSshift k v)
    change H₀ (Sshift k v) = T k
      (H₀ v - (2 * (2 * (Real.pi : ℂ))) • P k v + (2 * (Real.pi : ℂ))^2 • J v) at he
    rw [show (2 : ℂ) * (2 * (Real.pi : ℂ)) = 4 * (Real.pi : ℂ) by ring] at he
    exact he
  obtain ⟨r, Q, t, ht, hQ, hPeriod, hReal, hRank, hLoc⟩ :=
    wannier_periodic_window_contours_intrinsic_localization J H U Sshift T hInc
      (wannier_bloch_graph_polynomial_covariant J H₀ P Sshift T hInc hP hH₀)
      (wannier_cell_bloch_phase_trivializes μ wannierUnitCubeCoordinates)
      hAnalytic (wannier_cell_bloch_phase_analytic μ wannierUnitCubeCoordinates)
      (intrinsic_cell_phase_unit μ) (wannier_cell_bloch_phase_unitary μ wannierUnitCubeCoordinates)
      b u eig C hLift hEig α β hαper hβper hOrder x₀ hNonempty hLocal
  refine ⟨r, Q, t, ht, hQ, hPeriod, fun x => ?_, hRank, hLoc⟩
  have hR : 0 < wannierGapCircleRadius (α x) (β x) := half_pos (sub_pos.mpr (hOrder x))
  obtain ⟨hRes, hSelected⟩ := (hLocal x).self_of_nhds
  have hProj := riesz_eq_real_occupied J (A x) _ hR hRes (b x) (u x) (eig x)
    (hLift x) (hEig x) (C x) hSelected
  refine ⟨(hReal x).1, ?_⟩
  change Q (realMomentumEmbedding x) =
    U (realMomentumEmbedding x) *
      wannierGraphRiesz J (A x) (wannierGapCircleCenter (α x) (β x))
        (wannierGapCircleRadius (α x) (β x)) * Ring.inverse (U (realMomentumEmbedding x))
  exact (hReal x).2.trans
    (congrArg (fun P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ =>
      U (realMomentumEmbedding x) * P * Ring.inverse (U (realMomentumEmbedding x))) hProj).symm

end Coelestis.SolidElectronic
