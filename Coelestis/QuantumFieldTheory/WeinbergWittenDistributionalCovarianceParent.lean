import Coelestis.QuantumFieldTheory.WeinbergWittenBochnerPacketsParent
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# QF-22 · From smooth double-packet covariance to a spacelike rank bound

A continuous kernel difference on an open momentum-pair region is
determined by its smooth compactly supported product tests. This
identifies a regular representative of a smeared covariance identity
pointwise on the spacelike region. The axial selection rule and the
transverse boost then give the rank bound from a nonzero continuous
forward component. The momentum arguments label a distribution kernel
on a spectral chart. The construction does not introduce sharp
Hilbert-space momentum eigenvectors.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- The defect of a weak identity vanishes on smooth product tests
whose compact product support lies in the prescribed region. -/
def weinbergWittenZeroOnProductTests {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] (μ : Measure V) (D : Set (V × V))
    (K : V × V → ℂ) : Prop :=
  ∀ φ ψ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
    HasCompactSupport φ → HasCompactSupport ψ → (∀ x, 0 ≤ φ x) → (∀ x, 0 ≤ ψ x) →
    tsupport φ ×ˢ tsupport ψ ⊆ D →
    Integrable (fun z => (φ z.1 * ψ z.2) • K z) (μ.prod μ) ∧
      (∫ z, (φ z.1 * ψ z.2) • K z ∂μ.prod μ) = 0

/-- Covariance difference in ket-first, bra-second coordinates.
The bra contributes the complex conjugate of its spectral multiplier,
and the tensor arguments transform by the inverse Lorentz matrix. -/
def weinbergWittenSmearedCovarianceDefect
    {V G : Type*} [Group G] {r : ℕ}
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (act : G → V → V) (χ : G → V → ℂ)
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (g : G) (w : Fin r → P) (z : V × V) : ℂ :=
  (conj (χ g z.2) * χ g z.1) * A (act g z.1, act g z.2) w -
    A z (fun j => Λ (g⁻¹) *ᵥ w j)

/-- Smooth compactly supported product tests determine the pointwise
value of a continuous defect at an interior momentum pair. -/
theorem weinberg_witten_pointwise_of_smooth_double_packets
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (D : Set (V × V)) (hOpen : IsOpen D) (K : V × V → ℂ) (z : V × V)
    (hz : z ∈ D) (hCont : ContinuousAt K z)
    (hTest : weinbergWittenZeroOnProductTests μ D K) :
    K z = 0 := by
  rcases z with ⟨p, q⟩
  obtain ⟨η, hη, hSmall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hz)
  have hEqual := kernel_value_of_localized_double_packets K (fun _ => 0) p q (by simpa using hCont)
  apply hEqual
  intro ε hε
  let δ := min (ε / 2) (η / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hη)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδη : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  let u : ContDiffBump p := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let v : ContDiffBump q := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ := u.normed μ
  let ψ := v.normed μ
  let α := μ.withDensity (fun x => ENNReal.ofReal (φ x))
  let β := μ.withDensity (fun x => ENNReal.ofReal (ψ x))
  have hφ : Measurable (fun x => ENNReal.ofReal (φ x)) :=
    u.continuous_normed.measurable.ennreal_ofReal
  have hψ : Measurable (fun x => ENNReal.ofReal (ψ x)) :=
    v.continuous_normed.measurable.ennreal_ofReal
  have hα : IsProbabilityMeasure α := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal u.integrable_normed
        (ae_of_all μ u.nonneg_normed), u.integral_normed]
    exact ENNReal.ofReal_one⟩
  have hβ : IsProbabilityMeasure β := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal v.integrable_normed
        (ae_of_all μ v.nonneg_normed), v.integral_normed]
    exact ENNReal.ofReal_one⟩
  have hp : ∀ᵐ x ∂α, dist x p < ε := by
    apply (ae_withDensity_iff hφ).2
    refine ae_of_all μ fun x hx => ?_
    have hx' : x ∈ Function.support φ := fun h => hx (by rw [h, ENNReal.ofReal_zero])
    rw [u.support_normed_eq] at hx'
    exact (Metric.mem_ball.mp hx').trans hδε
  have hq : ∀ᵐ x ∂β, dist x q < ε := by
    apply (ae_withDensity_iff hψ).2
    refine ae_of_all μ fun x hx => ?_
    have hx' : x ∈ Function.support ψ := fun h => hx (by rw [h, ENNReal.ofReal_zero])
    rw [v.support_normed_eq] at hx'
    exact (Metric.mem_ball.mp hx').trans hδε
  have hSupport : tsupport φ ×ˢ tsupport ψ ⊆ D := by
    intro xy hxy
    obtain ⟨hx, hy⟩ := hxy
    rw [u.tsupport_normed_eq] at hx
    rw [v.tsupport_normed_eq] at hy
    apply hSmall
    change max (dist xy.1 p) (dist xy.2 q) < η
    exact max_lt (hx.trans_lt hδη) (hy.trans_lt hδη)
  obtain ⟨hInt, hZero⟩ := hTest φ ψ u.contDiff_normed v.contDiff_normed
    u.hasCompactSupport_normed v.hasCompactSupport_normed
    u.nonneg_normed v.nonneg_normed hSupport
  let w (z : V × V) := ENNReal.ofReal (φ z.1) * ENNReal.ofReal (ψ z.2)
  have hProd : α.prod β = (μ.prod μ).withDensity w := prod_withDensity hφ hψ
  have hW : Measurable w := (hφ.comp measurable_fst).mul (hψ.comp measurable_snd)
  have hWFinite (z : V × V) : w z < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hWeight (z : V × V) : (w z).toReal = φ z.1 * ψ z.2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (u.nonneg_normed z.1),
      ENNReal.toReal_ofReal (v.nonneg_normed z.2)]
  refine ⟨α, β, hα, hβ, hp, hq, ?_, integrable_zero _ _ _, ?_⟩
  · rw [hProd, integrable_withDensity_iff_integrable_smul' hW (ae_of_all _ hWFinite)]
    simpa only [hWeight] using hInt
  · rw [hProd, integral_withDensity_eq_integral_toReal_smul hW (ae_of_all _ hWFinite),
      integral_zero]
    simpa only [hWeight] using hZero

/-- If the regular two-momentum kernel satisfies covariance after
smearing away from zero transfer, a nonzero continuous forward
component forces the Weinberg–Witten helicity cutoff. -/
theorem weinberg_witten_rank_bound_of_distributional_covariance
    {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {r : ℕ}
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (m : ℤ) (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ)) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (mom : V → P) (coord : P → V)
    (hMom : Continuous mom) (hCoord : Function.LeftInverse coord mom)
    (hCoordCont : ContinuousAt coord (weinbergWittenTransverseMomentum 0 1))
    (hRest : ∀ E : ℝ, 0 < E → mom (coord (weinbergWittenAxialMomentum E)) =
      weinbergWittenAxialMomentum E)
    (act : G → V → V) (hAct : ∀ g x, mom (act g x) = Λ g *ᵥ mom x)
    (χ : G → V → ℂ) (hχ : ∀ g x, χ g x ≠ 0)
    (hPolar : ∀ (E : ℝ), 0 < E → ∀ θ,
      χ (R θ) (coord (weinbergWittenAxialMomentum E)) = axialRotationPhase m (θ / 2) ∧
      χ (R θ) (act F (coord (weinbergWittenAxialMomentum E))) =
        axialRotationPhase m (-θ / 2))
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (hRegular : ∀ g w (z : V × V), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ act χ A g w) z)
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests μ
      {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g w))
    (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
    (hForward : let x := coord (weinbergWittenTransverseMomentum 0 1)
      A (x, x) (fun j => axialCircularVector (a j)) = q)
    (hCont : let x := coord (weinbergWittenTransverseMomentum 0 1)
      ContinuousAt (fun z => A z (fun j => axialCircularVector (a j))) (x, x)) :
    (∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => A (coord (weinbergWittenTransverseMomentum (E n) (v n)),
        coord (weinbergWittenTransverseMomentum (-E n) (v n)))
          (fun j => axialCircularVector (a j))) atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  obtain ⟨E, v, hPath, hKinematics, hApproach⟩ := weinberg_witten_punctured_spacelike_path
  choose g hg using fun n : ℕ => hBoost (E n) (v n) (hPath n).1 (hPath n).2.1 (hPath n).2.2
  let D : Set (V × V) := {z | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
  have hOpen : IsOpen D := by
    have hDiff : Continuous (fun z : V × V => mom z.2 - mom z.1) :=
      (hMom.comp continuous_snd).sub (hMom.comp continuous_fst)
    have hSquare : Continuous weinbergWittenMinkowskiSquare := by
      unfold weinbergWittenMinkowskiSquare
      fun_prop
    exact isOpen_lt (hSquare.comp hDiff) continuous_const
  have hCov (g' : G) (w : Fin r → P) (z : V × V) (hz : z ∈ D) :
      (conj (χ g' z.2) * χ g' z.1) * A (act g' z.1, act g' z.2) w =
        A z (fun j => Λ (g'⁻¹) *ᵥ w j) :=
    sub_eq_zero.mp (weinberg_witten_pointwise_of_smooth_double_packets μ D hOpen
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g' w) z hz
      (hRegular g' w z hz) (hSmeared g' w))
  let p (n : ℕ) := coord (weinbergWittenAxialMomentum (E n))
  let k (n : ℕ) := act F (p n)
  let rest (n : ℕ) := (p n, k n)
  let lab (n : ℕ) := (coord (weinbergWittenTransverseMomentum (E n) (v n)),
    coord (weinbergWittenTransverseMomentum (-E n) (v n)))
  have hPlus (n : ℕ) :
      mom (p n) = ![(E n : ℂ), E n, 0, 0] :=
    hRest (E n) (hPath n).1
  have hMinus (n : ℕ) :
      mom (k n) = ![(E n : ℂ), -(E n : ℂ), 0, 0] := by
    change mom (act F (p n)) = _
    rw [hAct, hFlip, hPlus]
    ext i
    fin_cases i <;> simp [axialFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hRestSpace (n : ℕ) : rest n ∈ D := by
    change weinbergWittenMinkowskiSquare (mom (k n) - mom (p n)) < 0
    rw [hMinus, hPlus]
    have he : 0 < E n := (hPath n).1
    norm_num [weinbergWittenMinkowskiSquare]
    nlinarith
  have hFixedP (n : ℕ) (θ : ℝ) : act (R θ) (p n) = p n := by
    apply hCoord.injective
    rw [hAct, hR, hPlus]
    ext i
    fin_cases i <;> simp [axialPhysicalRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hFixedK (n : ℕ) (θ : ℝ) : act (R θ) (k n) = k n := by
    apply hCoord.injective
    rw [hAct, hR, hMinus]
    ext i
    fin_cases i <;> simp [axialPhysicalRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hLab (n : ℕ) : (act (g n) (p n), act (g n) (k n)) = lab n := by
    have hp : mom (act (g n) (p n)) = weinbergWittenTransverseMomentum (E n) (v n) := by
      rw [hAct, hg, hRest (E n) (hPath n).1]
      exact (hKinematics n).1
    have hk : mom (act (g n) (k n)) = weinbergWittenTransverseMomentum (-E n) (v n) := by
      change mom (act (g n) (act F (p n))) = _
      rw [hAct, hAct, hFlip, hg, hRest (E n) (hPath n).1]
      exact (hKinematics n).2.1
    apply Prod.ext
    · change act (g n) (p n) = coord (weinbergWittenTransverseMomentum (E n) (v n))
      rw [← hp, hCoord _]
    · change act (g n) (k n) = coord (weinbergWittenTransverseMomentum (-E n) (v n))
      rw [← hk, hCoord _]
  let w (a' : Fin r → Fin 4) (j : Fin r) := axialCircularVector (a' j)
  let restA (n : ℕ) (a' : Fin r → Fin 4) := A (rest n) (w a')
  have hAxial (n : ℕ) (θ : ℝ) (a' : Fin r → Fin 4) :
      axialRotationPhase (-m) θ * restA n a' =
        axialRotationPhase (axialTensorWeight a') θ * restA n a' := by
    have h := hCov (R (-θ)) (w a') (rest n) (hRestSpace n)
    change (conj (χ (R (-θ)) (k n)) * χ (R (-θ)) (p n)) *
      A (act (R (-θ)) (p n), act (R (-θ)) (k n)) (w a') =
        A (rest n) (fun j => Λ ((R (-θ))⁻¹) *ᵥ w a' j) at h
    rw [hFixedP, hFixedK, hRInv, neg_neg, hR,
      (hPolar (E n) (hPath n).1 (-θ)).1, (hPolar (E n) (hPath n).1 (-θ)).2,
      axial_back_to_back_bra_ket_phase] at h
    have hNeg : axialRotationPhase m (-θ) = axialRotationPhase (-m) θ := by
      unfold axialRotationPhase
      push_cast
      congr 1
      ring
    rw [hNeg] at h
    simp_rw [w, axial_physical_rotation_character] at h
    rw [(A (rest n)).map_smul_univ] at h
    simp only [RingHom.id_apply, smul_eq_mul, axial_tensor_character_product] at h
    exact h
  let phase (n : ℕ) := conj (χ (g n) (k n)) * χ (g n) (p n)
  have hPhase (n : ℕ) : phase n ≠ 0 :=
    mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 (hχ (g n) (k n))) (hχ (g n) (p n))
  let coeff (n : ℕ) (b : Fin r → Fin 4) :=
    ∏ j, axialCircularCoeff (Λ ((g n)⁻¹) *ᵥ w a j) (b j)
  let transport (n : ℕ) : ((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ((Fin r → Fin 4) → ℂ) :=
    { toFun := fun f _ => (phase n)⁻¹ * ∑ b, coeff n b * f b
      map_add' := by
        intro u v'
        funext a'
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        funext a'
        simp [Finset.mul_sum, mul_left_comm] }
  have hTransport (n : ℕ) :
      transport n (restA n) = fun _ => A (lab n) (w a) := by
    have h := hCov (g n) (w a) (rest n) (hRestSpace n)
    change phase n * A (act (g n) (p n), act (g n) (k n)) (w a) =
      A (rest n) (fun j => Λ ((g n)⁻¹) *ᵥ w a j) at h
    rw [hLab] at h
    have hExpand : (fun j => Λ ((g n)⁻¹) *ᵥ w a j) = fun j =>
        ∑ b, axialCircularCoeff (Λ ((g n)⁻¹) *ᵥ w a j) b • axialCircularVector b := by
      funext j
      exact (axial_circular_expand _).symm
    rw [hExpand, (A (rest n)).map_sum] at h
    simp_rw [(A (rest n)).map_smul_univ, RingHom.id_apply, smul_eq_mul] at h
    funext a'
    change (phase n)⁻¹ * (∑ b, coeff n b * restA n b) = A (lab n) (w a)
    rw [← show phase n * A (lab n) (w a) = ∑ b, coeff n b * restA n b from h,
      ← mul_assoc, inv_mul_cancel₀ (hPhase n), one_mul]
  have hLim : Tendsto (fun n => A (lab n) (w a)) atTop (𝓝 q) := by
    rw [← hForward]
    have hChart := hCoordCont.prodMap' hCoordCont
    exact hCont.tendsto.comp (hChart.tendsto.comp hApproach)
  have hT : Tendsto (fun n => transport n (restA n)) atTop
      (𝓝 (fun _ : Fin r → Fin 4 => q)) := by
    rw [show (fun n => transport n (restA n)) = fun n _ => A (lab n) (w a) from funext hTransport]
    exact (tendsto_pi_nhds.mpr fun _ => hLim)
  have hRank := weinberg_witten_forward_weight_bound (-m) restA transport
    (fun _ => q) hAxial hT (fun h => hq (congrFun h (fun _ => 0)))
  exact ⟨⟨E, v, hPath, fun n => (hKinematics n).2.2.2.2.2, hLim⟩,
    by simpa only [abs_neg] using hRank⟩

end Coelestis.QuantumFieldTheory
