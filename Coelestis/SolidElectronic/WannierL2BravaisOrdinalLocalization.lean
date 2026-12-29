import Coelestis.SolidElectronic.WannierL2BlochSpectralData
import Coelestis.SolidElectronic.WannierPlanarOrdinalLocalization
import Coelestis.SolidElectronic.WannierCompositePhysicalLocalization

/-!
# BS-15 · Ordinal-gap localization for L² Bravais potentials

The common weighted Fourier chart supplies the graph required by local
Riesz contours. The angular reparametrization fixes the reciprocal periods,
and the physical Bloch phase supplies the periodic gauge.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, Eqs. (1) and (4)–(6). Catalogue
parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Classical InnerProduct Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance l2OrdinalCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance l2OrdinalCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance l2OrdinalCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private lemma l2_ordinal_unitary_fiber {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U R : E →L[ℂ] E) (hU : IsUnit U) (hStar : star U = Ring.inverse U)
    (hIdem : R * R = R) (hSelf : IsSelfAdjoint R) :
    let Q := U * R * Ring.inverse U
    Q * Q = Q ∧ IsSelfAdjoint Q ∧
      Module.finrank ℂ Q.toLinearMap.range = Module.finrank ℂ R.toLinearMap.range := by
  let W := Ring.inverse U
  let Q := U * R * W
  have hWU : W * U = 1 := Ring.inverse_mul_cancel U hU
  have hQ : Q * Q = Q := by
    calc
      _ = U * R * (W * U) * R * W := by dsimp [Q]; noncomm_ring
      _ = _ := by rw [hWU, mul_one, mul_assoc U R R, hIdem] <;> rfl
  have hS : IsSelfAdjoint Q := by
    have hW : star W = U := by dsimp [W]; rw [← hStar, star_star]
    change star (U * R * W) = U * R * W
    simp only [star_mul, hW, hSelf.star_eq, hStar, ← mul_assoc, W]
  have hBack : (R * W) ∘L (U * R) = R := by
    change (R * W) * (U * R) = R
    calc
      _ = R * (W * U) * R := by noncomm_ring
      _ = R := by rw [hWU, mul_one, hIdem]
  have hForward : (U * R) ∘L (R * W) = Q := by
    change (U * R) * (R * W) = Q
    calc
      _ = U * (R * R) * W := by noncomm_ring
      _ = Q := by rw [hIdem] <;> rfl
  exact ⟨hQ, hS,
    (wannier_compressed_ranges_finrank_eq R Q (U * R) (R * W) hIdem hQ hBack hForward).symm⟩


/-- The actual planar Bravais Schrödinger graph with an L² real potential
and an isolated ordinal cluster has the intrinsic localization dichotomy. -/
theorem wannier_l2_bravais_planar_ordinal_localization_with_rank
    (B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (V : WannierL2BlochCell 2)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 2
    let hd : 2 ≤ 3 := by norm_num
    let C := (2 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : ℂ × ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B ![z.1,z.2])
    ∀ (hGap : ∀ x : ℝ × ℝ, (∃ a, WannierOrdinalGap J (H (x.1,x.2)) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (H (x.1,x.2)) n₂ b)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ) (Q : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ))
      (U : ℂ × ℂ → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1,x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1,x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ (z : Fin 3 → ℂ) j, let y := Function.update z j (z j + 2 * Real.pi)
        U (y 0,y 1) * (T j).toContinuousLinearMap = U (z 0,z 1)) ∧
      (∀ x y : ℝ, Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
        Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        star (U z) = Ring.inverse (U z)) ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        Module.finrank ℂ (wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))).toLinearMap.range = n₂ - n₁) ∧
      n₂ - n₁ = r + 1 ∧
      (∀ (x : ℝ × ℝ) (u : E), let z : ℂ × ℂ := (x.1,x.2)
        U z u =ᵐ[volume] fun t => Complex.exp (Complex.I * ∑ j : Fin 2, ((![x.1, x.2] : Fin 2 → ℝ) j : ℂ) *
          (((UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q s) := by
  intro E hd C hC J H hGap
  obtain ⟨m, U₂, S₂, T₂, _, hInj, hH₂, hU₂, hUnit, hUnitary, hInc₂, hCov₂, hTriv₂,
    hSym₂, hPhase₂, hSpec₂⟩ := wannier_l2_bloch_angular_spectral_data_with_phase (by norm_num) hd B V hV
  let U (z : ℂ × ℂ) := U₂ ![z.1,z.2]
  let S (j : Fin 3) := if h : j.val < 2 then S₂ ⟨j.val,h⟩ else ContinuousLinearEquiv.refl ℂ _
  let T (j : Fin 3) := if h : j.val < 2 then T₂ ⟨j.val,h⟩ else ContinuousLinearEquiv.refl ℂ E
  let L : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun j => if j = 0 then ContinuousLinearMap.fst ℂ ℂ ℂ
      else ContinuousLinearMap.snd ℂ ℂ ℂ
  have hL z : L z = ![z.1,z.2] := by
    funext j
    fin_cases j <;> simp [L]
  have hH (z : ℂ × ℂ) : AnalyticAt ℂ H z := by
    simpa only [H, C, Nat.cast_ofNat, Function.comp_def, hL] using (hH₂ (L z)).comp (L.analyticAt z)
  have hU (z : ℂ × ℂ) : AnalyticAt ℂ U z := by
    simpa only [U, Function.comp_def, hL] using (hU₂ (L z)).comp (L.analyticAt z)
  have hUpdate₀ (a b c : ℂ) : Function.update (![a,b] : Fin 2 → ℂ) 0 c = ![c,b] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have hUpdate₁ (a b c : ℂ) : Function.update (![a,b] : Fin 2 → ℂ) 1 c = ![a,c] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have hInc (j : Fin 3) (f : WannierL2BlochDomain 2) : J (S j f) = T j (J f) := by
    fin_cases j
    · simpa [S,T] using hInc₂ 0 f
    · simpa [S,T] using hInc₂ 1 f
    · simp [S,T] <;> rfl
  have hCov (z : Fin 3 → ℂ) (j : Fin 3) (f : WannierL2BlochDomain 2) :
      let y := Function.update z j (z j + 2 * Real.pi)
      H (y 0,y 1) (S j f) = T j (H (z 0,z 1) f) := by
    fin_cases j
    · have hc := hCov₂ ![z 0,z 1] 0 f
      simp only [hUpdate₀] at hc
      simpa [H,C,S,T,Function.update] using hc
    · have hc := hCov₂ ![z 0,z 1] 1 f
      simp only [hUpdate₁] at hc
      simpa [H,C,S,T,Function.update] using hc
    · simp [S,T,Function.update] <;> rfl
  have hTriv (z : Fin 3 → ℂ) (j : Fin 3) :
      let y := Function.update z j (z j + 2 * Real.pi)
      U (y 0,y 1) * (T j).toContinuousLinearMap = U (z 0,z 1) := by
    fin_cases j
    · have hc := hTriv₂ ![z 0,z 1] 0
      simp only [hUpdate₀] at hc
      simpa [U,T,Function.update] using hc
    · have hc := hTriv₂ ![z 0,z 1] 1
      simp only [hUpdate₁] at hc
      simpa [U,T,Function.update] using hc
    · simp [U,T,Function.update]
      change U₂ ![z 0,z 1] * 1 = U₂ ![z 0,z 1]
      exact mul_one _
  have hUnitary (x y : ℝ) : star (U (x,y)) = Ring.inverse (U (x,y)) := by
    have he : (fun j => ((![(x : ℝ),y] j : ℝ) : ℂ)) = ![(x : ℂ),(y : ℂ)] := by
      funext j
      fin_cases j <;> rfl
    simpa only [U, he] using hUnitary ![x,y]
  have hSym (x : ℝ × ℝ) (f g : WannierL2BlochDomain 2) :
      inner ℂ (H (x.1,x.2) f) (J g) = inner ℂ (J f) (H (x.1,x.2) g) := by
    have he : (fun j => ((![(x.1 : ℝ),x.2] j : ℝ) : ℂ)) = ![(x.1 : ℂ),(x.2 : ℂ)] := by
      funext j
      fin_cases j <;> rfl
    simpa only [H, J, C, he, Nat.cast_ofNat] using hSym₂ ![x.1,x.2] f g
  have hData (x : ℝ × ℝ) : ∃ R : E →L[ℂ] WannierL2BlochDomain 2,
      R ∘L ((-(m : ℂ)) • J - H (x.1,x.2)) = 1 ∧ ((-(m : ℂ)) • J - H (x.1,x.2)) ∘L R = 1 ∧
      IsCompactOperator (J ∘L R) ∧
      ∃ (b : HilbertBasis ℕ ℂ E) (u : ℕ → WannierL2BlochDomain 2) (eig : ℕ → ℝ),
        (∀ i, J (u i) = b i) ∧ (∀ i, H (x.1,x.2) (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
    have he : (fun j => ((![(x.1 : ℝ),x.2] j : ℝ) : ℂ)) = ![(x.1 : ℂ),(x.2 : ℂ)] := by
      funext j
      fin_cases j <;> rfl
    obtain ⟨R,b,u,eig,hL,hR,hC',hJ',hE',hLow⟩ := hSpec₂ ![x.1,x.2]
    exact ⟨R, by simpa only [H, J, C, he, Nat.cast_ofNat] using hL, by simpa only [H, J, C, he, Nat.cast_ofNat] using hR, hC', b,u,eig,
      hJ', by simpa only [H, J, C, he, Nat.cast_ofNat] using hE', hLow⟩
  choose R hLeft hRight hCompact b u eig hJ' hEig hLower using hData
  obtain ⟨α, β, Cset, _, Q, s, hα, hβ, hGaps, hCset, hs, hHol, hQx, hQy, hReal, _⟩ :=
    wannier_planar_graph_ordinal_intrinsic_localization J H U S T hInc hCov hTriv hH hU
      (fun z => hUnit ![z.1,z.2]) hUnitary hInj hSym (-(m : ℂ)) R hLeft hRight hCompact b u eig
      hJ' hEig (-m) hLower n₁ n₂ hn hGap
  have hCont : Continuous (fun x : ℝ × ℝ => H (x.1,x.2)) :=
    (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd))
  let A (x : ℝ × ℝ) := H (x.1,x.2)
  obtain ⟨hCount, _, _⟩ := wannier_ordinal_gap_geometry J A hCont hInj hSym (-(m : ℂ)) R hLeft hRight hCompact
    b u eig hJ' hEig (-m) hLower
  let r := n₂ - n₁ - 1
  have hr : n₂ - n₁ = r + 1 := by dsimp [r]; omega
  have hFiberData (x y : ℝ) :
      (Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
        Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) ∧
      Module.finrank ℂ (wannierGraphRiesz J (H (x,y))
        (wannierGapCircleCenter (α (x,y)) (β (x,y)))
        (wannierGapCircleRadius (α (x,y)) (β (x,y)))).toLinearMap.range = n₂ - n₁ := by
    let p : ℝ × ℝ := (x,y)
    let K (c : ℝ) := (wannier_fermi_occupied_finite J (A p) (-(m : ℂ)) (R p) (hLeft p) (hCompact p)
      (b p) (u p) (eig p) (hJ' p) (hEig p) (-m) c (hLower p)).toFinset
    have hK (c : ℝ) (i : ℕ) : i ∈ K c ↔ eig p i < c := Set.Finite.mem_toFinset _
    have hNo (i : ℕ) : eig p i ≠ α p ∧ eig p i ≠ β p := by
      have hne : J (u p i) ≠ 0 := by rw [hJ']; exact (b p).orthonormal.ne_zero i
      exact ⟨fun h => (hGaps p).1.1 (u p i) hne (by rw [hEig, hJ', h]),
        fun h => (hGaps p).2.1.1 (u p i) hne (by rw [hEig, hJ', h])⟩
    have hCeq : Cset p = K (β p) \ K (α p) := by
      ext i
      rw [hCset, Finset.mem_sdiff, hK, hK, not_lt]
      exact ⟨fun h => ⟨h.2,h.1.le⟩, fun h => ⟨lt_of_le_of_ne h.2 (hNo i).1.symm,h.1⟩⟩
    have hCard : (Cset p).card = n₂ - n₁ := by
      rw [hCeq, Finset.card_sdiff_of_subset (show K (α p) ⊆ K (β p) from fun i hi =>
        (hK _ i).mpr (((hK _ i).mp hi).trans (hGaps p).2.2))]
      exact congrArg₂ Nat.sub ((hCount p (β p)).symm.trans (hGaps p).2.1.2)
        ((hCount p (α p)).symm.trans (hGaps p).1.2)
    have hRes z (hz : z ∈ sphere (wannierGapCircleCenter (α p) (β p))
        (wannierGapCircleRadius (α p) (β p))) : WannierGraphInvertible (z • J - A p) := by
      apply wannier_graph_invertible_off_complete_eigenvalues J (A p) hInj (hSym p) (-(m : ℂ)) z
        (R p) (hLeft p) (hRight p) (hCompact p) (b p) (u p) (eig p) (hJ' p) (hEig p)
      intro i hi
      rw [hi, (wannier_gap_circle_real_axis _ _ _ (hGaps p).2.2).2] at hz
      exact hz.elim (hNo i).1 (hNo i).2
    obtain ⟨hI, hS', _, hRank⟩ := wannier_graph_riesz_hilbert_eigencluster J (A p) _
      (half_pos (sub_pos.mpr (hGaps p).2.2)) hRes (b p) (u p) (eig p) (hJ' p) (hEig p) (Cset p)
      (fun i => (hCset p i).trans (wannier_gap_circle_real_axis _ _ _ (hGaps p).2.2).1.symm)
    have h := l2_ordinal_unitary_fiber (U (x,y)) _ (hUnit ![(x : ℂ),(y : ℂ)])
      (hUnitary x y) hI hS'
    have hEq : Q (x,y) = U (x,y) * wannierGraphRiesz J (A p)
        (wannierGapCircleCenter (α p) (β p)) (wannierGapCircleRadius (α p) (β p)) *
          Ring.inverse (U (x,y)) := (hReal p).2
    let F (P : E →L[ℂ] E) : Prop := P * P = P ∧ IsSelfAdjoint P ∧
      Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ
        (wannierGraphRiesz J (A p) (wannierGapCircleCenter (α p) (β p))
          (wannierGapCircleRadius (α p) (β p))).toLinearMap.range
    have hQ : F (Q (x,y)) := (congrArg F hEq).mpr h
    have hRieszRank := hRank.trans hCard
    exact ⟨⟨hQ.1, hQ.2.1, hQ.2.2.trans (hRieszRank.trans hr)⟩, hRieszRank⟩
  have hPhase (x : ℝ × ℝ) (u : E) :
      U (x.1,x.2) u =ᵐ[volume] fun t => Complex.exp (Complex.I * ∑ j : Fin 2,
        ((![x.1, x.2] : Fin 2 → ℝ) j : ℂ) * (((UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t).val j : ℝ) : ℂ)) * u t := by
    have he : (fun j => (((![x.1, x.2] : Fin 2 → ℝ) j : ℝ) : ℂ)) = ![(x.1 : ℂ), (x.2 : ℂ)] := by
      funext j
      fin_cases j <;> rfl
    simpa only [U, he] using hPhase₂ ![x.1, x.2] u
  have hFiber (x y : ℝ) := (hFiberData x y).1
  exact ⟨α, β, r, Q, s, U, T, hα, hβ, hGaps, hs, hHol, hReal, hQx, hQy,
    hU, (fun z => hUnit ![z.1,z.2]), hTriv, hFiber,
    (fun x => hUnitary x.1 x.2), (fun x => (hFiberData x.1 x.2).2), hr, hPhase,
    wannier_hilbert_two_dimensional_intrinsic_localization Q s hs (fun x y => (hReal (x,y)).1)
      hHol hQx hQy hFiber⟩

/-- The ordinal localization criterion with an existential generator count. -/
theorem wannier_l2_bravais_planar_ordinal_localization
    (B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (V : WannierL2BlochCell 2)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 2
    let hd : 2 ≤ 3 := by norm_num
    let C := (2 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : ℂ × ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B ![z.1,z.2])
    ∀ (hGap : ∀ x : ℝ × ℝ, (∃ a, WannierOrdinalGap J (H (x.1,x.2)) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (H (x.1,x.2)) n₂ b)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ) (Q : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ))
      (U : ℂ × ℂ → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1,x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1,x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ (z : Fin 3 → ℂ) j, let y := Function.update z j (z j + 2 * Real.pi)
        U (y 0,y 1) * (T j).toContinuousLinearMap = U (z 0,z 1)) ∧
      (∀ x y : ℝ, Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
        Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q s) := by
  intro E hd C hC J H hGap
  obtain ⟨α, β, r, Q, s, U, T, hα, hβ, hGap, hs, hHol, hReal, hX, hY, hU, hUnit,
    hTriv, hFiber, _, _, _, _, hLoc⟩ :=
    wannier_l2_bravais_planar_ordinal_localization_with_rank B V hV n₁ n₂ hn hGap
  exact ⟨α, β, r, Q, s, U, T, hα, hβ, hGap, hs, hHol, hReal, hX, hY, hU, hUnit,
    hTriv, hFiber, hLoc⟩

private lemma l2_graph_resolvent_locus_open {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    IsOpen {A : D →L[ℂ] E | WannierGraphInvertible A} := by
  refine isOpen_iff_mem_nhds.mpr fun G hG => ?_
  obtain ⟨B, hL, hR⟩ := hG
  have hCont : Continuous (fun A : D →L[ℂ] E => A ∘L B) :=
    continuous_id.clm_comp continuous_const
  have hU : IsUnit (G ∘L B) := by rw [hR]; exact isUnit_one
  have hNear : ∀ᶠ A : D →L[ℂ] E in 𝓝 G, IsUnit (A ∘L B) :=
    hCont.continuousAt (Units.isOpen.mem_nhds hU)
  filter_upwards [hNear] with F hF
  let C := F ∘L B
  let I := Ring.inverse C
  have hC : C ∘L G = F := by
    dsimp only [C]
    rw [ContinuousLinearMap.comp_assoc, hL] <;> rfl
  refine ⟨B ∘L I, ?_, ?_⟩
  · rw [← hC, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc I C]
    have hi : I ∘L C = 1 := Ring.inverse_mul_cancel C hF
    rw [hi, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hL]
  · rw [← ContinuousLinearMap.comp_assoc]
    exact Ring.mul_inverse_cancel C hF

private lemma eigenvalue_not_graph_resolvent {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i) (i : ι) :
    ¬WannierGraphInvertible ((eig i : ℂ) • J - H) := by
  rintro ⟨B, hL, _⟩
  have hZero : ((eig i : ℂ) • J - H) (u i) = 0 := by
    change (eig i : ℂ) • J (u i) - H (u i) = 0
    rw [hLift, hEig, sub_self]
  have he := DFunLike.congr_fun hL (u i)
  change B (((eig i : ℂ) • J - H) (u i)) = u i at he
  rw [hZero, map_zero] at he
  exact b.orthonormal.ne_zero i (by rw [← hLift, ← he, map_zero])


/-- Three-dimensional Bravais Schrödinger fibers with real L² potential
and an isolated ordinal cluster admit periodic analytic Riesz projections.
Their intrinsic three-face fluxes classify analytic Wannier localization. -/
theorem wannier_l2_bravais_three_ordinal_localization_with_rank
    (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (V : WannierL2BlochCell 3)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 3
    let hd : 3 ≤ 3 := le_rfl
    let C := (3 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : Fin 3 → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin 3 → ℝ) := H (fun j => (x j : ℂ))
    ∀ (hGap : ∀ x : Fin 3 → ℝ, (∃ a, WannierOrdinalGap J (A x) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (A x) n₂ b)),
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
      (U : (Fin 3 → ℂ) → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧
        WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ z j, Q (Function.update z j (z j + 2 * Real.pi)) = Q z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        star (U z) = Ring.inverse (U z)) ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        Module.finrank ℂ (wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))).toLinearMap.range = n₂ - n₁) ∧
      n₂ - n₁ = r + 1 ∧
      (∀ (x : Fin 3 → ℝ) (u : E), let z : Fin 3 → ℂ := fun j => (x j : ℂ)
        U z u =ᵐ[volume] fun t => Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) *
          (((UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q s) := by
  intro E hd C₀ hC₀ J H A hGap
  obtain ⟨m, U, S, T, _, hInj, hH, hU, hUnit, hUnitary, hInc, hCov, hTriv, hSym, hPhase, hSpec⟩ :=
    wannier_l2_bloch_angular_spectral_data_with_phase (by norm_num) hd B V hV
  choose R b u eig hL hR hCompact hJ hEig hLower using hSpec
  have hCont : Continuous A :=
    (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt).comp
      (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  let w : ℂ := -(m : ℂ)
  let L : ℝ := -m
  obtain ⟨hCount, hConvex, hStable⟩ := wannier_ordinal_gap_geometry J A hCont hInj hSym w R hL hR
    hCompact b u eig hJ hEig L hLower
  let G (n : ℕ) (x : Fin 3 → ℝ) := {c | WannierOrdinalGap J (A x) n c}
  have hPeriodic (n : ℕ) (j : Fin 3) : Function.Periodic (G n) (Pi.single j (2 * Real.pi)) := by
    intro x
    let y := x + Pi.single j (2 * Real.pi)
    let z : Fin 3 → ℂ := fun i => x i
    have hShift : Function.update z j (z j + 2 * Real.pi) = fun i => (y i : ℂ) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [z,y,Complex.ofReal_add,Complex.ofReal_mul]
      · simp [z,y,Function.update_of_ne hi,Pi.single_eq_of_ne hi]
    have hCov' (f : WannierL2BlochDomain 3) : A y (S j f) = T j (A x f) := by
      change H (fun i => (y i : ℂ)) (S j f) = T j (H z f)
      rw [← hShift]
      exact hCov z j f
    ext c
    exact wannier_ordinal_gap_iff_of_covariance J (A x) (A y) (S j) (T j) (hInc j) hCov' n c
  obtain ⟨α, hα, hαper, hαGap⟩ := wannier_periodic_convex_gap_selection (G n₁)
    (fun x => hConvex x n₁) (hPeriodic n₁) (fun x => by
      obtain ⟨c, hc⟩ := (hGap x).1
      exact ⟨c, hStable x n₁ c hc⟩)
  obtain ⟨β, hβ, hβper, hβGap⟩ := wannier_periodic_convex_gap_selection (G n₂)
    (fun x => hConvex x n₂) (hPeriodic n₂) (fun x => by
      obtain ⟨c, hc⟩ := (hGap x).2
      exact ⟨c, hStable x n₂ c hc⟩)
  let K (x : Fin 3 → ℝ) (c : ℝ) :=
    (wannier_fermi_occupied_finite J (A x) w (R x) (hL x) (hCompact x)
      (b x) (u x) (eig x) (hJ x) (hEig x) L c (hLower x)).toFinset
  have hMem (x : Fin 3 → ℝ) (c : ℝ) (i : ℕ) : i ∈ K x c ↔ eig x i < c := Set.Finite.mem_toFinset _
  have hCardα (x : Fin 3 → ℝ) : (K x (α x)).card = n₁ :=
    (hCount x (α x)).symm.trans (hαGap x).2
  have hCardβ (x : Fin 3 → ℝ) : (K x (β x)).card = n₂ :=
    (hCount x (β x)).symm.trans (hβGap x).2
  have hOrder (x : Fin 3 → ℝ) : α x < β x := by
    by_contra! h
    have hSub : K x (β x) ⊆ K x (α x) := fun i hi => (hMem x (α x) i).mpr
      (((hMem x (β x) i).mp hi).trans_le h)
    have hCard := Finset.card_le_card hSub
    rw [hCardα, hCardβ] at hCard
    exact (not_le_of_gt hn) hCard
  let C (x : Fin 3 → ℝ) := (K x (β x)).filter fun i => α x < eig x i
  have hC (x : Fin 3 → ℝ) (i : ℕ) : i ∈ C x ↔ α x < eig x i ∧ eig x i < β x := by
    change (i ∈ (K x (β x)).filter fun j => α x < eig x j) ↔ _
    rw [Finset.mem_filter, hMem, and_comm]
  have hEigA (x : Fin 3 → ℝ) (i : ℕ) : A x (u x i) = (eig x i : ℂ) • b x i := hEig x i
  have hNoEig (x : Fin 3 → ℝ) (t : ℝ) (n : ℕ) (hGap : WannierOrdinalGap J (A x) n t) (i : ℕ) :
      eig x i ≠ t := by
    intro he
    have hne : J (u x i) ≠ 0 := by rw [hJ]; exact (b x).orthonormal.ne_zero i
    exact hGap.1 (u x i) hne (by rw [hEigA, hJ, he])
  have hCard (x : Fin 3 → ℝ) : (C x).card = n₂ - n₁ := by
    have hCeq : C x = K x (β x) \ K x (α x) := by
      ext i
      rw [hC, Finset.mem_sdiff, hMem, hMem, not_lt]
      exact ⟨fun h => ⟨h.2, h.1.le⟩, fun h =>
        ⟨lt_of_le_of_ne h.2 (hNoEig x (α x) n₁ (hαGap x) i).symm, h.1⟩⟩
    have hSub : K x (α x) ⊆ K x (β x) := fun i hi =>
      (hMem x (β x) i).mpr (((hMem x (α x) i).mp hi).trans (hOrder x))
    rw [hCeq, Finset.card_sdiff_of_subset hSub, hCardβ, hCardα]
  let x₀ : Fin 3 → ℝ := 0
  have hNonempty : (C x₀).Nonempty := by
    have hns : ¬ K x₀ (β x₀) ⊆ K x₀ (α x₀) := by
      intro h
      have hh := Finset.card_le_card h
      rw [hCardα, hCardβ] at hh
      exact (not_le_of_gt hn) hh
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hns
    refine ⟨i, (hC x₀ i).mpr ⟨?_, (hMem x₀ (β x₀) i).mp hi⟩⟩
    exact lt_of_le_of_ne (le_of_not_gt fun h => hni ((hMem x₀ (α x₀) i).mpr h))
      (hNoEig x₀ (α x₀) n₁ (hαGap x₀) i).symm
  have hInvertible (k : Fin 3 → ℝ) (ζ : ℂ) (hAway : ∀ i, ζ ≠ (eig k i : ℂ)) :
      WannierGraphInvertible (ζ • J - A k) :=
    wannier_graph_invertible_off_complete_eigenvalues J (A k) hInj (hSym k) w ζ
      (R k) (hL k) (hR k) (hCompact k) (b k) (u k) (eig k) (hJ k) (hEig k) hAway
  have hLocal (x : Fin 3 → ℝ) :
      let c := wannierGapCircleCenter (α x) (β x)
      let R := wannierGapCircleRadius (α x) (β x)
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - A y)) ∧
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R := by
    let G (d : ℝ) := (d : ℂ) • J - A x
    let O := {d : ℝ | WannierGraphInvertible (G d)}
    have hO : IsOpen O := l2_graph_resolvent_locus_open.preimage
      ((Complex.continuous_ofReal.smul continuous_const).sub continuous_const)
    have hGapAt (d : ℝ) (hd : d = α x ∨ d = β x) : d ∈ O := by
      apply hInvertible x (d : ℂ)
      intro i he
      have he' := Complex.ofReal_injective he
      rcases hd with rfl | rfl
      · exact hNoEig x (α x) n₁ (hαGap x) i he'.symm
      · exact hNoEig x (β x) n₂ (hβGap x) i he'.symm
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
        rw [hJ, hEigA, sub_self]
      have he := DFunLike.congr_fun hM (u x i)
      change M (((eig x i : ℂ) • J - A x) (u x i)) = u x i at he
      rw [hz, map_zero] at he
      exact (b x).orthonormal.ne_zero i (by rw [← hJ, ← he, map_zero])
    have hFrozen := (wannier_moving_gap_local_fixed_contour J A hCont hInj hSym (fun _ => w)
      R hL hR hCompact b u eig hJ hEig α β x hα.continuousAt hβ.continuousAt (hOrder x) δ hδ hAvoid).2
    filter_upwards [hFrozen] with y hy
    exact ⟨hy.1, fun i => (hC y i).trans (hy.2 i)⟩
  obtain ⟨r, Q, s, hs, hQ, hPer, hReal, hRank, hLoc⟩ :=
    wannier_periodic_window_contours_intrinsic_localization J H U S T hInc hCov hTriv
      hH hU hUnit hUnitary b u eig C hJ hEig α β hαper hβper hOrder x₀ hNonempty hLocal
  have hRealRiesz (x : Fin 3 → ℝ) : let z : Fin 3 → ℂ := fun j => x j
      z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
        (wannierGapCircleRadius (α x) (β x)) * Ring.inverse (U z) := by
    obtain ⟨hRes, hSel⟩ := (hLocal x).self_of_nhds
    have hPos : 0 < wannierGapCircleRadius (α x) (β x) := half_pos (sub_pos.mpr (hOrder x))
    have hEq := wannier_graph_riesz_eq_real_occupied_projector J (A x) _ hPos hRes (b x) (u x) (eig x) (hJ x) (hEig x) (C x) hSel
    refine ⟨(hReal x).1, ?_⟩
    change Q (fun j => (x j : ℂ)) = U (fun j => (x j : ℂ)) *
      wannierGraphRiesz J (A x) _ _ * Ring.inverse (U (fun j => (x j : ℂ)))
    exact (hReal x).2.trans (congrArg (fun P : E →L[ℂ] E =>
      U (fun j => (x j : ℂ)) * P * Ring.inverse (U (fun j => (x j : ℂ)))) hEq).symm
  have hFiberData (x : Fin 3 → ℝ) : let z : Fin 3 → ℂ := fun j => x j
      (Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (Module.finrank ℂ (Q z).toLinearMap.range =
        Module.finrank ℂ (wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))).toLinearMap.range) ∧
      Module.finrank ℂ (wannierGraphRiesz J (H z)
        (wannierGapCircleCenter (α x) (β x))
        (wannierGapCircleRadius (α x) (β x))).toLinearMap.range = n₂ - n₁ := by
    obtain ⟨hRes, hSel⟩ := (hLocal x).self_of_nhds
    have hPos : 0 < wannierGapCircleRadius (α x) (β x) := half_pos (sub_pos.mpr (hOrder x))
    obtain ⟨hI, hS', _, hRieszRank⟩ := wannier_graph_riesz_hilbert_eigencluster J (A x) _ hPos hRes
      (b x) (u x) (eig x) (hJ x) (hEig x) (C x) hSel
    have h := l2_ordinal_unitary_fiber (U (fun j => (x j : ℂ))) _ (hUnit _) (hUnitary x) hI hS'
    have hEq : Q (fun j => (x j : ℂ)) = U (fun j => (x j : ℂ)) * wannierGraphRiesz J (A x)
        (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U (fun j => (x j : ℂ))) := (hRealRiesz x).2
    let Rank (P : E →L[ℂ] E) := Module.finrank ℂ P.toLinearMap.range
    let IsProjection (P : E →L[ℂ] E) : Prop := P * P = P ∧ IsSelfAdjoint P
    have hQ : IsProjection (Q (fun j => (x j : ℂ))) :=
      (congrArg IsProjection hEq).mpr ⟨h.1, h.2.1⟩
    exact ⟨⟨hQ.1, hQ.2, hRank x⟩, (congrArg Rank hEq).trans h.2.2, hRieszRank.trans (hCard x)⟩
  have hr : n₂ - n₁ = r + 1 :=
    (hFiberData x₀).2.2.symm.trans ((hFiberData x₀).2.1.symm.trans (hRank x₀))
  exact ⟨α, β, r, Q, s, U, T, hα, hβ, fun x => ⟨hαGap x,hβGap x,hOrder x⟩,
    hs, hQ, hRealRiesz, hPer, hU, hUnit, hTriv, (fun x => (hFiberData x).1), hUnitary,
    (fun x => (hFiberData x).2.2), hr, hPhase, hLoc⟩

/-- The ordinal localization criterion with an existential generator count. -/
theorem wannier_l2_bravais_three_ordinal_localization
    (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (V : WannierL2BlochCell 3)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 3
    let hd : 3 ≤ 3 := le_rfl
    let C := (3 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : Fin 3 → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin 3 → ℝ) := H (fun j => (x j : ℂ))
    ∀ (hGap : ∀ x : Fin 3 → ℝ, (∃ a, WannierOrdinalGap J (A x) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (A x) n₂ b)),
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
      (U : (Fin 3 → ℂ) → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧
        WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ z j, Q (Function.update z j (z j + 2 * Real.pi)) = Q z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q s) := by
  intro E hd C hC J H A hGap
  obtain ⟨α, β, r, Q, s, U, T, hα, hβ, hGap, hs, hHol, hReal, hPer, hU, hUnit,
    hTriv, hFiber, _, _, _, _, hLoc⟩ :=
    wannier_l2_bravais_three_ordinal_localization_with_rank B V hV n₁ n₂ hn hGap
  exact ⟨α, β, r, Q, s, U, T, hα, hβ, hGap, hs, hHol, hReal, hPer, hU, hUnit,
    hTriv, hFiber, hLoc⟩

end Coelestis.SolidElectronic
