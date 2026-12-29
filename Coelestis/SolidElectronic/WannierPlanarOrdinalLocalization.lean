import Coelestis.SolidElectronic.WannierCompositeGapSelection
import Coelestis.SolidElectronic.WannierTwoDimensionalPhysicalLocalization

/-!
# BS-15 · Ordinal windows for planar fibers

Pointwise gaps at two fixed spectral ordinals yield continuous periodic cuts
and the intrinsic two-dimensional Wannier criterion for a covariant planar
graph family with compact resolvents. The hypotheses on the graph and its real
spectral data are the interface to the periodic Schrödinger realization.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

/-- Intertwining equivalences preserve the rank below the cut and exclusion of the cut eigenvalue. -/
lemma wannier_ordinal_gap_iff_of_covariance {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A A' : D →L[ℂ] E) (S : D ≃L[ℂ] D) (T : E ≃L[ℂ] E)
    (hJ : ∀ v, J (S v) = T (J v)) (hA : ∀ v, A' (S v) = T (A v))
    (n : ℕ) (c : ℝ) :
    WannierOrdinalGap J A' n c ↔ WannierOrdinalGap J A n c := by
  have hCarry (v : D) (d : ℝ) : A' (S v) = (d : ℂ) • J (S v) ↔ A v = (d : ℂ) • J v := by
    rw [hA, hJ, ← map_smul]
    exact T.injective.eq_iff
  have hMap : (wannierBelowFiber J A c).map T.toLinearEquiv.toLinearMap =
      wannierBelowFiber J A' c := by
    rw [wannierBelowFiber, Submodule.map_span, wannierBelowFiber]
    congr 1
    ext f
    constructor
    · rintro ⟨_, ⟨d, v, hd, rfl, he⟩, rfl⟩
      exact ⟨d, S v, hd, hJ v, (hCarry v d).mpr he⟩
    · rintro ⟨d, v, hd, rfl, he⟩
      obtain ⟨u, rfl⟩ := S.surjective v
      exact ⟨J u, ⟨d, u, hd, rfl, (hCarry u d).mp he⟩, (hJ u).symm⟩
  have hRank : Module.finrank ℂ (wannierBelowFiber J A' c) =
      Module.finrank ℂ (wannierBelowFiber J A c) := by
    rw [← hMap]
    exact (Submodule.equivMapOfInjective _ T.injective _).finrank_eq.symm
  have hNo :
      (∀ v, J v ≠ 0 → A' v ≠ (c : ℂ) • J v) ↔
        (∀ v, J v ≠ 0 → A v ≠ (c : ℂ) • J v) := by
    constructor
    · intro h v hn he
      apply h (S v) _ ((hCarry v c).mpr he)
      rw [hJ]
      exact fun hz => hn (T.injective (hz.trans (map_zero T).symm))
    · intro h v hn he
      obtain ⟨u, rfl⟩ := S.surjective v
      apply h u _ ((hCarry u c).mp he)
      exact fun hz => hn (by rw [hJ, hz, map_zero])
  unfold WannierOrdinalGap
  rw [hRank, hNo]

/-- The graph Riesz projection for a real eigencluster is its occupied-space orthogonal projection. -/
lemma wannier_graph_riesz_eq_real_occupied_projector {D E ι : Type*}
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

/-- Two pointwise ordinal gaps suffice to obtain the planar analytic
projector and its intrinsic Chern-flux localization criterion. -/
theorem wannier_planar_graph_ordinal_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : ℂ × ℂ → D →L[ℂ] E) (U : ℂ × ℂ → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ (z : Fin 3 → ℂ) j v,
      let y := Function.update z j (z j + 2 * Real.pi)
      H (y 0, y 1) (S j v) = T j (H (z 0, z 1) v))
    (hTriv : ∀ (z : Fin 3 → ℂ) j,
      let y := Function.update z j (z j + 2 * Real.pi)
      U (y 0, y 1) * (T j).toContinuousLinearMap = U (z 0, z 1))
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z) (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x y : ℝ, star (U (x, y)) = Ring.inverse (U (x, y)))
    (hInj : Function.Injective J)
    (hSym : ∀ (x : ℝ × ℝ) v w, inner ℂ (H (x.1, x.2) v) (J w) =
      inner ℂ (J v) (H (x.1, x.2) w))
    (w : ℂ) (B : ℝ × ℝ → E →L[ℂ] D)
    (hL : ∀ x : ℝ × ℝ, B x ∘L (w • J - H (x.1, x.2)) = 1)
    (hR : ∀ x : ℝ × ℝ, (w • J - H (x.1, x.2)) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : ℝ × ℝ → HilbertBasis ι ℂ E) (u : ℝ × ℝ → ι → D)
    (eig : ℝ × ℝ → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ (x : ℝ × ℝ) i, H (x.1, x.2) (u x i) = (eig x i : ℂ) • b x i)
    (L : ℝ) (hLower : ∀ x i, L ≤ eig x i)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂)
    (hIsolated : ∀ x : ℝ × ℝ, (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₂ c)) :
    ∃ (α β : ℝ × ℝ → ℝ) (C : ℝ × ℝ → Finset ι) (r : ℕ)
      (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1, x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1, x.2)) n₂ (β x) ∧ α x < β x) ∧
      (∀ x i, i ∈ C x ↔ α x < eig x i ∧ eig x i < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ (x : ℝ × ℝ), ((x.1 : ℂ), (x.2 : ℂ)) ∈ t ∧
        Q (x.1, x.2) = U (x.1, x.2) * wannierGraphRiesz J (H (x.1, x.2))
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U (x.1, x.2))) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := by
  let A (x : ℝ × ℝ) := H (x.1, x.2)
  have hCont : Continuous A :=
    (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd))
  obtain ⟨hCount, hConvex, hStable⟩ :=
    wannier_ordinal_gap_geometry J A hCont hInj hSym w B hL hR hCompact
      b u eig hJ hEig L hLower
  let d (x : Fin 3 → ℝ) : ℝ × ℝ := (x 0, x 1)
  let s (x : ℝ × ℝ) : Fin 3 → ℝ := ![x.1, x.2, 0]
  have hd : Continuous d := (continuous_apply 0).prodMk (continuous_apply 1)
  have hs : Continuous s := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hds (x : ℝ × ℝ) : d (s x) = x := by simp [d, s]
  have hSelect (n : ℕ) (hPoint : ∀ x, ∃ c, WannierOrdinalGap J (A x) n c) :
      ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
        (∀ j : Fin 3, Function.Periodic (f ∘ d) (Pi.single j (2 * Real.pi))) ∧
        ∀ x, WannierOrdinalGap J (A x) n (f x) := by
    let G (x : Fin 3 → ℝ) : Set ℝ := {c | WannierOrdinalGap J (A (d x)) n c}
    have hPer (j : Fin 3) : Function.Periodic G (Pi.single j (2 * Real.pi)) := by
      intro x
      let y := x + Pi.single j (2 * Real.pi)
      let z : Fin 3 → ℂ := fun i => (x i : ℂ)
      have hz : Function.update z j (z j + 2 * Real.pi) = fun i => (y i : ℂ) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [z, y, Complex.ofReal_add, Complex.ofReal_mul]
        · simp [z, y, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      have hA (v : D) : A (d y) (S j v) = T j (A (d x) v) := by
        have he := hCov z j v
        dsimp only at he
        rw [hz] at he
        exact he
      ext c
      exact wannier_ordinal_gap_iff_of_covariance J (A (d x)) (A (d y)) (S j) (T j) (hInc j) hA n c
    obtain ⟨f, hf, hfper, hfg⟩ := wannier_periodic_convex_gap_selection G
      (fun x => hConvex (d x) n) hPer fun x => by
        obtain ⟨c, hcut⟩ := hPoint (d x)
        exact ⟨c, hd.continuousAt (hStable (d x) n c hcut)⟩
    refine ⟨f ∘ s, hf.comp hs, ?_, fun x => ?_⟩
    · intro j x
      change f (s (d (x + Pi.single j (2 * Real.pi)))) = f (s (d x))
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
        have hval : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hval with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hj with rfl | rfl | rfl
      · have he : s (d (x + Pi.single (0 : Fin 3) (2 * Real.pi))) =
            s (d x) + Pi.single (0 : Fin 3) (2 * Real.pi) := by
          funext i
          fin_cases i <;> simp [s, d, Pi.single_apply, Pi.add_apply]
        rw [he]
        exact hfper 0 (s (d x))
      · have he : s (d (x + Pi.single (1 : Fin 3) (2 * Real.pi))) =
            s (d x) + Pi.single (1 : Fin 3) (2 * Real.pi) := by
          funext i
          fin_cases i <;> simp [s, d, Pi.single_apply, Pi.add_apply]
        rw [he]
        exact hfper 1 (s (d x))
      · have he : d (x + Pi.single (2 : Fin 3) (2 * Real.pi)) = d x := by
          simp [d, Pi.single_apply, Pi.add_apply]
        rw [he]
    · have he := hfg (s x)
      change WannierOrdinalGap J (A (d (s x))) n (f (s x)) at he
      rwa [hds] at he
  obtain ⟨α, hα, hαper, hαGap⟩ := hSelect n₁ (fun x => (hIsolated x).1)
  obtain ⟨β, hβ, hβper, hβGap⟩ := hSelect n₂ (fun x => (hIsolated x).2)
  let K (x : ℝ × ℝ) (c : ℝ) :=
    (wannier_fermi_occupied_finite J (A x) w (B x) (hL x) (hCompact x)
      (b x) (u x) (eig x) (hJ x) (hEig x) L c (hLower x)).toFinset
  have hMem (x : ℝ × ℝ) (c : ℝ) (i : ι) : i ∈ K x c ↔ eig x i < c := Set.Finite.mem_toFinset _
  have hCardα (x : ℝ × ℝ) : (K x (α x)).card = n₁ :=
    (hCount x (α x)).symm.trans (hαGap x).2
  have hCardβ (x : ℝ × ℝ) : (K x (β x)).card = n₂ :=
    (hCount x (β x)).symm.trans (hβGap x).2
  have hOrder (x : ℝ × ℝ) : α x < β x := by
    by_contra! h
    have hSub : K x (β x) ⊆ K x (α x) := fun i hi => (hMem x (α x) i).mpr
      (((hMem x (β x) i).mp hi).trans_le h)
    have hCard := Finset.card_le_card hSub
    rw [hCardα, hCardβ] at hCard
    exact (not_le_of_gt hn) hCard
  let C (x : ℝ × ℝ) := (K x (β x)).filter fun i => α x < eig x i
  have hC (x : ℝ × ℝ) (i : ι) : i ∈ C x ↔ α x < eig x i ∧ eig x i < β x := by
    change (i ∈ (K x (β x)).filter fun j => α x < eig x j) ↔ _
    rw [Finset.mem_filter, hMem, and_comm]
  have hNoEig (x : ℝ × ℝ) (t : ℝ) (n : ℕ) (hGap : WannierOrdinalGap J (A x) n t) (i : ι) :
      eig x i ≠ t := by
    intro he
    have hne : J (u x i) ≠ 0 := by rw [hJ]; exact (b x).orthonormal.ne_zero i
    exact hGap.1 (u x i) hne (by rw [hEig, hJ, he])
  let x₀ : ℝ × ℝ := (0, 0)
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
  have hInvertible (k : ℝ × ℝ) (ζ : ℂ) (hAway : ∀ i, ζ ≠ (eig k i : ℂ)) :
      WannierGraphInvertible (ζ • J - A k) :=
    wannier_graph_invertible_off_complete_eigenvalues J (A k) hInj (hSym k) w ζ
      (B k) (hL k) (hR k) (hCompact k) (b k) (u k) (eig k) (hJ k) (hEig k) hAway
  have hLocal (x : ℝ × ℝ) :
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
    have hAvoid (i : ι) : eig x i ∉ Icc (α x - δ) (α x + δ) ∪ Icc (β x - δ) (β x + δ) := by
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
        rw [hJ, hEig, sub_self]
      have he := DFunLike.congr_fun hM (u x i)
      change M (((eig x i : ℂ) • J - A x) (u x i)) = u x i at he
      rw [hz, map_zero] at he
      exact (b x).orthonormal.ne_zero i (by rw [← hJ, ← he, map_zero])
    have hFrozen := (wannier_moving_gap_local_fixed_contour J A hCont hInj hSym (fun _ => w)
      B hL hR hCompact b u eig hJ hEig α β x hα.continuousAt hβ.continuousAt (hOrder x) δ hδ hAvoid).2
    filter_upwards [hFrozen] with y hy
    exact ⟨hy.1, fun i => (hC y i).trans (hy.2 i)⟩
  obtain ⟨r, Q, t, ht, hQ, hX, hY, hReal, hLoc⟩ :=
    wannier_planar_graph_window_intrinsic_localization J H U S T hInc hCov hTriv
      hH hU hUnit hUnitary b u eig C hJ hEig α β hαper hβper hOrder x₀ hNonempty hLocal
  refine ⟨α, β, C, r, Q, t, hα, hβ, fun x => ⟨hαGap x, hβGap x, hOrder x⟩,
    hC, ht, hQ, hX, hY, fun x => ?_, hLoc⟩
  obtain ⟨hRes, hSel⟩ := (hLocal x).self_of_nhds
  have hPos : 0 < wannierGapCircleRadius (α x) (β x) := half_pos (sub_pos.mpr (hOrder x))
  have hEq := wannier_graph_riesz_eq_real_occupied_projector J (A x) _ hPos hRes (b x) (u x) (eig x)
    (hJ x) (hEig x) (C x) hSel
  refine ⟨(hReal x).1, ?_⟩
  change Q (x.1, x.2) = U (x.1, x.2) * wannierGraphRiesz J (A x) _ _ * Ring.inverse (U (x.1, x.2))
  rw [hEq]
  exact (hReal x).2

/-- The physical planar Schrödinger graph with two isolated ordinals has
an intrinsic localization criterion, with the entire planar Bloch phase
acting in Fourier coordinates. -/
theorem wannier_planar_schrodinger_ordinal_cluster_localization
    (V : C(UnitAddTorus (Fin 2), ℝ)) (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierPlanarFourierCoefficients
    let m : ℝ := ‖wannierPlanarFourierPotential V‖ + 1
    let hm : 0 < m := by dsimp [m]; positivity
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm
    let U := wannierPlanarFourierPhase
    ∀ (hIsolated : ∀ x : ℝ × ℝ, (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₂ c)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ)
      (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1, x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1, x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ (x : ℝ × ℝ), let z : ℂ × ℂ := (x.1, x.2)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := by
  intro E m hm J H U hIsolated
  have hmV : ‖wannierPlanarFourierPotential V‖ < m := by dsimp [m]; linarith
  have hData (k : ℝ × ℝ) := wannier_planar_schrodinger_spectral_data V m hm hmV k
  have hInj := (hData (0, 0)).1
  have hSym := fun k => (hData k).2.1
  choose B hL hR hCompact b u eig hJ hEig hLower using fun k => (hData k).2.2
  obtain ⟨S, T, hInc, hCov, hTriv, hU, hUnit, hUnitary⟩ :=
    wannier_planar_schrodinger_bloch_covariance V m hm
  obtain ⟨α, β, C, r, Q, t, hα, hβ, hGaps, hC, ht, hHol, hX, hY, hReal, hLoc⟩ :=
    wannier_planar_graph_ordinal_intrinsic_localization J H U S T hInc hCov hTriv
      (wannier_planar_schrodinger_graph_analytic V m hm) hU hUnit hUnitary
      hInj hSym (-(m : ℂ)) B hL hR hCompact
      b u eig hJ hEig (-‖wannierPlanarFourierPotential V‖) hLower n₁ n₂ hn hIsolated
  exact ⟨α, β, r, Q, t, hα, hβ, hGaps, ht, hHol, hReal, hX, hY, hLoc⟩

end Coelestis.SolidElectronic
