import Coelestis.SolidElectronic.WannierL2BravaisOrdinalLocalization
import Coelestis.SolidElectronic.WannierBravaisDifferentialIdentity
import Coelestis.SolidElectronic.WannierBravaisPhysicalBand
import Coelestis.SolidElectronic.WannierBlochGaugeFlux

/-!
# BS-15 · Bravais localization dichotomy for real L² cell potentials

An isolated ordinal band cluster yields the original covariant Riesz
projector in the normalized reciprocal coordinates. Its curvature flux
agrees on every fundamental face with the flux in the periodic phase
convention. The inverse Bloch transform and direct-cell Jacobian then
produce orthonormal basis generators with actual Bravais translates.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, Eqs. (1), (2), and (4)–(6).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set UnitAddTorus
open scoped Classical Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance bravaisParentCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance bravaisParentCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance bravaisParentCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- For a planar Bravais crystal with a real square-integrable periodic
potential, the original Riesz curvature flux vanishes exactly when the
isolated ordinal cluster has exponentially localized orthonormal Wannier
basis generators on physical space. -/
theorem wannier_bravais_planar_l2_localization_dichotomy
    (A B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (hAB : WannierBravaisDualPair A B)
    (V : WannierL2BlochCell 2)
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
      (U : ℂ × ℂ → E →L[ℂ] E)
      (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2))
      (P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2))),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1,x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1,x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ (k : Fin 2 → ℂ) (n : Fin 2 → ℤ) (x : Fin 2 → ℝ),
        wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (wannierBravaisPlaneWave n) x =
          wannierBravaisSymbol B k n * wannierBravaisPlaneWave n x) ∧
      (∀ u, e u =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict (wannierPhysicalCell 0)]
        fun x => u (fun j => (x j : UnitAddCircle))) ∧
      (∀ x y : ℝ, P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (x,y))) ∧
      (let a (p : ℝ × ℝ) := (2 * Real.pi * p.1, 2 * Real.pi * p.2)
       let R (p : ℝ × ℝ) := wannierGraphRiesz J (H ((a p).1,(a p).2))
         (wannierGapCircleCenter (α (a p)) (β (a p))) (wannierGapCircleRadius (α (a p)) (β (a p)))
       (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature R (1,0) (0,1) p) = 0 ↔
        WannierBravaisPhysicalBandLocalization A (r + 1) P) := by
  intro E hd C hC J H hGap
  obtain ⟨α, β, r, Q, s, U, T, hα, hβ, hGaps, hs, hHol, hReal, hX, hY, hU, hUnit, hTriv, hFiber, _⟩ :=
    wannier_l2_bravais_planar_ordinal_localization B V hV n₁ n₂ hn hGap
  obtain ⟨Etor, _, hEtor⟩ := wannier_reference_cell_position_torus (d := Fin 2)
  let e := Etor.symm
  obtain ⟨P, hP, hLoc⟩ := wannier_two_dimensional_intrinsic_physical_localization e Q s hs
    (fun x y => (hReal (x,y)).1) hHol hX hY hFiber
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((2 * Real.pi * p.1 : ℝ), (2 * Real.pi * p.2 : ℝ))
  let R (p : ℝ × ℝ) := wannierGraphRiesz J (H (f p))
    (wannierGapCircleCenter (α (2 * Real.pi * p.1, 2 * Real.pi * p.2))
      (β (2 * Real.pi * p.1, 2 * Real.pi * p.2)))
    (wannierGapCircleRadius (α (2 * Real.pi * p.1, 2 * Real.pi * p.2))
      (β (2 * Real.pi * p.1, 2 * Real.pi * p.2)))
  have hf : ContDiff ℝ 2 f :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))
  have hQdiff : ContDiff ℝ 2 (Q ∘ f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hHol (f p) (hReal (2 * Real.pi * p.1, 2 * Real.pi * p.2)).1).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  have hUdiff : ContDiff ℝ 2 (U ∘ f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hU (f p)).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  have hx (p : ℝ × ℝ) : f (p + (1,0)) = ((f p).1 + 2 * Real.pi, (f p).2) := by
    apply Prod.ext <;> simp [f, Complex.ofReal_mul, Complex.ofReal_add, mul_add]
  have hy (p : ℝ × ℝ) : f (p + (0,1)) = ((f p).1, (f p).2 + 2 * Real.pi) := by
    apply Prod.ext <;> simp [f, Complex.ofReal_mul, Complex.ofReal_add, mul_add]
  have hFlux := wannier_bloch_phase_face_flux R (Q ∘ f) (U ∘ f) hQdiff hUdiff
    (fun p => hUnit (f p)) (fun p => (hReal (2 * Real.pi * p.1, 2 * Real.pi * p.2)).2)
    (fun d hd => by
      rcases hd with rfl | rfl
      · refine ⟨T 0, fun p => ?_⟩
        rw [Function.comp_apply, hx]
        simpa [Function.update] using hTriv ![(f p).1,(f p).2,0] 0
      · refine ⟨T 1, fun p => ?_⟩
        rw [Function.comp_apply, hy]
        simpa [Function.update] using hTriv ![(f p).1,(f p).2,0] 1)
    (fun p => (hFiber (2 * Real.pi * p.1) (2 * Real.pi * p.2)).1)
    (fun p => (hFiber (2 * Real.pi * p.1) (2 * Real.pi * p.2)).2.1)
    (fun p => by simp only [Function.comp_apply, hx]; exact hX (f p).2 (f p).1)
    (fun p => by simp only [Function.comp_apply, hy]; exact hY (f p).1 (f p).2)
    (fun p => Module.finite_of_finrank_pos (by
      change 0 < Module.finrank ℂ (Q (f p)).toLinearMap.range
      have hRank : Module.finrank ℂ (Q (f p)).toLinearMap.range = r + 1 :=
        (hFiber (2 * Real.pi * p.1) (2 * Real.pi * p.2)).2.2
      rw [hRank]
      positivity))
  refine ⟨α, β, r, Q, s, U, e, P, hα, hβ, hGaps, hs, hHol, hReal,
    wannier_bravais_kinetic_plane_wave A B hAB, hEtor, hP, ?_⟩
  change (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature R (1,0) (0,1) p) = 0 ↔ _
  rw [hFlux]
  exact hLoc.trans (wannier_bravais_physical_band_localization_iff A (r+1) P).symm

private theorem bravais_parent_face_flux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R Q U : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (hHol : AnalyticOnNhd ℂ Q s) (hU : ∀ z, AnalyticAt ℂ U z)
    (hUnit : ∀ z, IsUnit (U z)) (T : Fin 3 → E ≃L[ℂ] E)
    (hTriv : ∀ z j, U (Function.update z j (z j + 2 * Real.pi)) *
      (T j).toContinuousLinearMap = U z)
    (hPer : ∀ z j, Q (Function.update z j (z j + 2 * Real.pi)) = Q z)
    (f : ℝ × ℝ → (Fin 3 → ℂ)) (hf : ContDiff ℝ 2 f) (i j : Fin 3)
    (hX : ∀ p, f (p + (1,0)) = Function.update (f p) i (f p i + 2 * Real.pi))
    (hY : ∀ p, f (p + (0,1)) = Function.update (f p) j (f p j + 2 * Real.pi))
    (hFace : ∀ p, f p ∈ s ∧ Q (f p) = U (f p) * R (f p) * Ring.inverse (U (f p)) ∧
      Q (f p) * Q (f p) = Q (f p) ∧ IsSelfAdjoint (Q (f p)) ∧
      FiniteDimensional ℂ (Q (f p)).toLinearMap.range) :
    (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature
      (fun x => R (f x)) (1,0) (0,1) p) =
    ∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature
      (fun x => Q (f x)) (1,0) (0,1) p := by
  have hQdiff : ContDiff ℝ 2 (fun p => Q (f p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hHol (f p) (hFace p).1).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  have hUdiff : ContDiff ℝ 2 (fun p => U (f p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hU (f p)).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  apply wannier_bloch_phase_face_flux _ _ _ hQdiff hUdiff (fun p => hUnit (f p))
    (fun p => (hFace p).2.1) ?_ (fun p => (hFace p).2.2.1) (fun p => (hFace p).2.2.2.1)
    ?_ ?_ (fun p => (hFace p).2.2.2.2)
  · rintro _ (rfl | rfl)
    · exact ⟨T i, fun p => by rw [hX, hTriv]⟩
    · exact ⟨T j, fun p => by rw [hY, hTriv]⟩
  · intro p
    change Q (f (p + (1,0))) = Q (f p)
    rw [hX, hPer]
  · intro p
    change Q (f (p + (0,1))) = Q (f p)
    rw [hY, hPer]

/-- The three original Riesz face fluxes classify exponential
localization of orthonormal Wannier basis generators in the direct
Bravais lattice with an L² real cell potential. -/
theorem wannier_bravais_three_l2_localization_dichotomy
    (A B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hAB : WannierBravaisDualPair A B)
    (V : WannierL2BlochCell 3)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 3
    let hd : 3 ≤ 3 := le_rfl
    let C := (3 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : Fin 3 → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let Hreal (x : Fin 3 → ℝ) := H (fun j => (x j : ℂ))
    ∀ (hGap : ∀ x : Fin 3 → ℝ, (∃ a, WannierOrdinalGap J (Hreal x) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (Hreal x) n₂ b)),
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
      (U : (Fin 3 → ℂ) → E →L[ℂ] E)
      (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3))
      (P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3))),
      Continuous α ∧ Continuous β ∧
      (∀ x, WannierOrdinalGap J (Hreal x) n₁ (α x) ∧
        WannierOrdinalGap J (Hreal x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ (k : Fin 3 → ℂ) (n : Fin 3 → ℤ) (x : Fin 3 → ℝ),
        wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (wannierBravaisPlaneWave n) x =
          wannierBravaisSymbol B k n * wannierBravaisPlaneWave n x) ∧
      (∀ u, e u =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (wannierPhysicalCell 0)]
        fun x => u (fun j => (x j : UnitAddCircle))) ∧
      (∀ x : Fin 3 → ℝ, P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (fun j => (x j : ℂ)))) ∧
      (let R (p : ℝ × (ℝ × ℝ)) :=
        let z := wannierGappedMomentum p
        let x := fun j => (z j).re
        wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))
       WannierHilbertThreeFaceFluxZero R ↔ WannierBravaisPhysicalBandLocalization A (r + 1) P) := by
  intro E hd C hC J H Hreal hGap
  obtain ⟨α, β, r, Q, s, U, T, hα, hβ, hGaps, hs, hHol, hReal, hPer, hU, hUnit,
    hTriv, hFiber, _⟩ := wannier_l2_bravais_three_ordinal_localization B V hV n₁ n₂ hn hGap
  obtain ⟨Etor, _, hEtor⟩ := wannier_reference_cell_position_torus (d := Fin 3)
  let e := Etor.symm
  obtain ⟨P, hP, hLoc⟩ := wannier_three_dimensional_intrinsic_physical_localization e Q s hs
    (fun x => (hReal x).1) hHol hPer hFiber
  let R (z : Fin 3 → ℂ) :=
    let x := fun j => (z j).re
    wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
      (wannierGapCircleRadius (α x) (β x))
  have hFace (x : Fin 3 → ℝ) : let z : Fin 3 → ℂ := fun j => x j
      z ∈ s ∧ Q z = U z * R z * Ring.inverse (U z) ∧
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ FiniteDimensional ℂ (Q z).toLinearMap.range := by
    refine ⟨(hReal x).1, ?_, (hFiber x).1, (hFiber x).2.1, ?_⟩
    · simpa [R] using (hReal x).2
    · exact Module.finite_of_finrank_pos (by rw [(hFiber x).2.2]; positivity)
  let f₁ (p : ℝ × ℝ) := wannierGappedMomentum (0,p)
  let f₂ (p : ℝ × ℝ) := wannierGappedMomentum (p.1,p.2,0)
  let f₃ (p : ℝ × ℝ) := wannierGappedMomentum (p.1,0,p.2)
  have hShift₁x (p : ℝ × ℝ) : f₁ (p+(1,0)) = Function.update (f₁ p) 1 (f₁ p 1+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₁, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₁y (p : ℝ × ℝ) : f₁ (p+(0,1)) = Function.update (f₁ p) 2 (f₁ p 2+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₁, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₂x (p : ℝ × ℝ) : f₂ (p+(1,0)) = Function.update (f₂ p) 0 (f₂ p 0+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₂, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₂y (p : ℝ × ℝ) : f₂ (p+(0,1)) = Function.update (f₂ p) 1 (f₂ p 1+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₂, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₃x (p : ℝ × ℝ) : f₃ (p+(1,0)) = Function.update (f₃ p) 0 (f₃ p 0+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₃, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₃y (p : ℝ × ℝ) : f₃ (p+(0,1)) = Function.update (f₃ p) 2 (f₃ p 2+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₃, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hDiffMomentum : ContDiff ℝ 2 wannierGappedMomentum := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hRealMomentum (p : ℝ × (ℝ × ℝ)) :
      (fun j => (((wannierGappedMomentum p j).re : ℝ) : ℂ)) = wannierGappedMomentum p := by
    funext j
    fin_cases j <;> simp [wannierGappedMomentum]
  have hFaceMomentum (p : ℝ × (ℝ × ℝ)) : let z := wannierGappedMomentum p
      z ∈ s ∧ Q z = U z * R z * Ring.inverse (U z) ∧
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ FiniteDimensional ℂ (Q z).toLinearMap.range := by
    let F (z : Fin 3 → ℂ) : Prop := z ∈ s ∧ Q z = U z * R z * Ring.inverse (U z) ∧
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ FiniteDimensional ℂ (Q z).toLinearMap.range
    exact (congrArg F (hRealMomentum p)).mp (hFace (fun j => (wannierGappedMomentum p j).re))
  have hGauge := bravais_parent_face_flux R Q U s hHol hU hUnit T hTriv hPer
  have hDiff₁ : ContDiff ℝ 2 f₁ := hDiffMomentum.comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => ((0 : ℝ), p)) by fun_prop)
  have hDiff₂ : ContDiff ℝ 2 f₂ := hDiffMomentum.comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) by fun_prop)
  have hDiff₃ : ContDiff ℝ 2 f₃ := hDiffMomentum.comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) by fun_prop)
  have hFlux₁ := hGauge f₁ hDiff₁ 1 2 hShift₁x hShift₁y (fun p => hFaceMomentum (0,p))
  have hFlux₂ := hGauge f₂ hDiff₂ 0 1 hShift₂x hShift₂y (fun p => hFaceMomentum (p.1,p.2,0))
  have hFlux₃ := hGauge f₃ hDiff₃ 0 2 hShift₃x hShift₃y (fun p => hFaceMomentum (p.1,0,p.2))
  refine ⟨α, β, r, Q, s, U, e, P, hα, hβ, hGaps, hs, hHol, hReal,
    wannier_bravais_kinetic_plane_wave A B hAB, hEtor, hP, ?_⟩
  have hRaw : WannierHilbertThreeFaceFluxZero (fun p => R (wannierGappedMomentum p)) ↔
      WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) := by
    unfold WannierHilbertThreeFaceFluxZero
    rw [hFlux₁, hFlux₂, hFlux₃]
  exact hRaw.trans (hLoc.trans (wannier_bravais_physical_band_localization_iff A (r+1) P).symm)

end Coelestis.SolidElectronic
