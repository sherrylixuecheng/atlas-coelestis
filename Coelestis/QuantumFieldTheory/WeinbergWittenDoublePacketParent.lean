import Coelestis.QuantumFieldTheory.WeinbergWittenWeakWardParent

/-!
# QF-22 · Identification of the diagonal from double-packet readouts

Independent normalized probes concentrated in two momentum variables
identify the difference of regular kernels at the pair of centers.
Lebesgue ball probes give a concrete measure construction. For
Weinberg–Witten, agreement of the double-packet current readouts fixes
the diagonal that enters the Ward charge and spacelike helicity bound.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- Independent probes supported arbitrarily close to two prescribed
momenta identify the point value of the difference of two regular
kernels from equality of the double averages. -/
theorem kernel_value_of_localized_double_packets
    {V W : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [PseudoMetricSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    [OpensMeasurableSpace (V × W)]
    (K L : V × W → ℂ) (p : V) (q : W)
    (hCont : ContinuousAt (fun z => K z - L z) (p, q))
    (hRead : ∀ ε : ℝ, 0 < ε → ∃ (μ : Measure V) (ν : Measure W),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, dist x p < ε) ∧ (∀ᵐ y ∂ν, dist y q < ε) ∧
      Integrable K (μ.prod ν) ∧ Integrable L (μ.prod ν) ∧
      (∫ z, K z ∂μ.prod ν) = ∫ z, L z ∂μ.prod ν) :
    K (p, q) = L (p, q) := by
  let D (z : V × W) := K z - L z
  by_contra hNe
  have hPos : 0 < ‖D (p, q)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  have hHalf : 0 < ‖D (p, q)‖ / 2 := by positivity
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.1 hCont (‖D (p, q)‖ / 2) hHalf
  obtain ⟨μ, ν, hμ, hν, hp, hq, hK, hL, hObs⟩ := hRead δ hδ
  let := hμ
  let := hν
  have hNear : ∀ᵐ z ∂μ.prod ν, dist z (p, q) < δ := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z => dist z (p, q) < δ)
      Metric.isOpen_ball.measurableSet).2 ?_
    filter_upwards [hp] with x hx
    filter_upwards [hq] with y hy
    change max (dist x p) (dist y q) < δ
    exact max_lt hx hy
  have hBound : ∀ᵐ z ∂μ.prod ν, ‖D z - D (p, q)‖ ≤ ‖D (p, q)‖ / 2 := by
    filter_upwards [hNear] with z hz
    exact le_of_lt (by simpa only [dist_eq_norm] using hClose hz)
  have hInt : Integrable D (μ.prod ν) := hK.sub hL
  have hZero : (∫ z, D z ∂μ.prod ν) = 0 := by
    change (∫ z, K z - L z ∂μ.prod ν) = 0
    rw [integral_sub hK hL, hObs, sub_self]
  have hNorm := norm_integral_le_of_norm_le_const hBound
  rw [integral_sub hInt (integrable_const _), hZero, integral_const, probReal_univ, one_smul,
    zero_sub, norm_neg] at hNorm
  linarith only [hPos, hNorm]

private theorem normalized_ball_probability
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (p : V) {ε : ℝ} (hε : 0 < ε) :
    let s := Metric.ball p ε
    let μ := ((volume : Measure V) s)⁻¹ • (volume : Measure V).restrict s
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, dist x p < ε) := by
  let s := Metric.ball p ε
  let weight := ((volume : Measure V) s)⁻¹
  have hPos : (volume : Measure V) s ≠ 0 := (Metric.measure_ball_pos volume p hε).ne'
  have hFin : (volume : Measure V) s ≠ ∞ := measure_ball_ne_top
  change IsProbabilityMeasure (weight • (volume : Measure V).restrict s) ∧
    (∀ᵐ x ∂weight • (volume : Measure V).restrict s, dist x p < ε)
  have hLocal : ∀ᵐ x ∂(volume : Measure V).restrict s, x ∈ s :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  refine ⟨⟨?_⟩, Measure.ae_smul_measure hLocal weight⟩
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hPos hFin

/-- Integrals over arbitrarily small products of balls determine the
common value of continuous kernels at the two ball centers. -/
theorem kernel_value_of_ball_pair_readouts
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (K L : V × V → ℂ) (p q : V)
    (hCont : ContinuousAt (fun z => K z - L z) (p, q))
    (hRead : ∀ ε : ℝ, 0 < ε →
      let μ := (volume : Measure V).restrict (Metric.ball p ε)
      let ν := (volume : Measure V).restrict (Metric.ball q ε)
      Integrable K (μ.prod ν) ∧ Integrable L (μ.prod ν) ∧
        (∫ z, K z ∂μ.prod ν) = ∫ z, L z ∂μ.prod ν) :
    K (p, q) = L (p, q) := by
  apply kernel_value_of_localized_double_packets K L p q hCont
  intro ε hε
  let μ₀ := (volume : Measure V).restrict (Metric.ball p ε)
  let ν₀ := (volume : Measure V).restrict (Metric.ball q ε)
  let c := ((volume : Measure V) (Metric.ball p ε))⁻¹
  let d := ((volume : Measure V) (Metric.ball q ε))⁻¹
  let μ := c • μ₀
  let ν := d • ν₀
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume p hε).ne'
  have hd : d ≠ ∞ := ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume q hε).ne'
  obtain ⟨hμ, hp⟩ := normalized_ball_probability p hε
  obtain ⟨hν, hq⟩ := normalized_ball_probability q hε
  obtain ⟨hK, hL, hEq⟩ := hRead ε hε
  have hProd : μ.prod ν = c • (d • (μ₀.prod ν₀)) := by
    change (c • μ₀).prod (d • ν₀) = _
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
  refine ⟨μ, ν, hμ, hν, hp, hq, ?_, ?_, ?_⟩
  · rw [hProd]
    exact (hK.smul_measure hd).smul_measure hc
  · rw [hProd]
    exact (hL.smul_measure hd).smul_measure hc
  · rw [hProd]
    simp only [integral_smul_measure]
    change (∫ z, K z ∂μ₀.prod ν₀) = (∫ z, L z ∂μ₀.prod ν₀) at hEq
    rw [hEq]

/-- A common double-packet readout of the regular origin kernel and the
momentum-labelled matrix element supplies the diagonal matching needed
for the weak-Ward spacelike rank bound. -/
theorem weinberg_witten_rank_bound_of_double_packet_readouts
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type*} [Group G] {r : ℕ}
    (m : ℤ) (U : G →* (H →ₗ[ℂ] H)) (hUnitary : ∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ))
    (hF : ∀ θ, F * R θ = R (-θ) * F) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (state : P → H)
    (hState : ∀ g p, ∃ c : ℂ, c ≠ 0 ∧ U g (state p) = c • state (Λ g *ᵥ p))
    (hHelicity : ∀ E : ℝ, 0 < E → ∀ θ,
      U (R θ) (state (weinbergWittenAxialMomentum E)) =
        axialRotationPhase m (θ / 2) • state (weinbergWittenAxialMomentum E))
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (hOp : ∀ g (v : Fin r → P) x, O v (U g x) = U g (O (fun j => Λ (g⁻¹) *ᵥ v j) x))
    (a : Fin r → Fin 4)
    (hCont : ContinuousAt (weinbergWittenForwardComponent state O a)
      (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1))
    (hDMeas : Measurable (fun p => weinbergWittenForwardComponent state O a (p, p)))
    (vacuum : H) (create : ℕ → H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (hComm : ∀ n, Integrable (fun x => J x (create n vacuum) - create n (J x vacuum)))
    (hWard : ∀ n, (∫ x, J x (create n vacuum) - create n (J x vacuum)) =
      Gen (create n vacuum) - create n (Gen vacuum))
    (hInt : ∀ n, ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create n vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hWeakVacuum : ∀ n, Tendsto (fun R : ℝ => ⟪create n vacuum,
      create n (∫ x, Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum)⟫_ℂ) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ n x, T (Multiplicative.ofAdd x) (J x (create n vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum)))
    (f : ℕ → V → ℂ) (translated : ℕ → V → V → ℂ)
    (hWave : ∀ n, ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated n x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f n p)
    (K : V → V → ℂ)
    (hOrigin : ∀ n x, ⟪T (Multiplicative.ofAdd x) (create n vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum))⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated n x) p' p)
    (hK : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (f n) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (f n) (w + p) p) 0)
    (mom : V → P) (hMom : Measurable mom)
    (hPairCont : ∀ p, ContinuousAt (fun z : V × V => K z.1 z.2 -
      weinbergWittenForwardComponent state O a (mom z.2, mom z.1)) (p, p))
    (hReadout : ∀ (p : V) (ε : ℝ), 0 < ε →
      let ν := (volume : Measure V).restrict (Metric.ball p ε)
      ∃ bra ket : H,
        Integrable (fun z : V × V => K z.1 z.2) (ν.prod ν) ∧
        Integrable (fun z : V × V =>
          weinbergWittenForwardComponent state O a (mom z.2, mom z.1)) (ν.prod ν) ∧
        (∫ z, K z.1 z.2 ∂ν.prod ν) = ⟪bra, J 0 ket⟫_ℂ ∧
        (∫ z, weinbergWittenForwardComponent state O a (mom z.2, mom z.1) ∂ν.prod ν) =
          ⟪bra, J 0 ket⟫_ℂ)
    (hStateNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (f n))
    (hWaveInt : ∀ n, Integrable (fun p => ‖f n p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖f n p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (f n) p p))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), f n p ≠ 0 →
      dist (mom p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (q : ℂ) (hq : q ≠ 0)
    (hExpectation : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ) atTop (𝓝 q)) :
    (let p₀ := weinbergWittenTransverseMomentum 0 1
     weinbergWittenForwardComponent state O a (p₀, p₀) = q) ∧
    (∃ E v : ℕ → ℝ, (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => weinbergWittenForwardComponent state O a
        (weinbergWittenTransverseMomentum (E n) (v n), weinbergWittenTransverseMomentum (-E n) (v n)))
        atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  have hMatch (p : V) : K p p = weinbergWittenForwardComponent state O a (mom p, mom p) := by
    apply kernel_value_of_ball_pair_readouts (fun z : V × V => K z.1 z.2)
      (fun z : V × V => weinbergWittenForwardComponent state O a (mom z.2, mom z.1))
      p p (hPairCont p)
    intro ε hε
    obtain ⟨_, _, hIntK, hIntForm, hKRead, hFormRead⟩ := hReadout p ε hε
    exact ⟨hIntK, hIntForm, hKRead.trans hFormRead.symm⟩
  exact weinberg_witten_rank_bound_of_weak_ward_packets m U hUnitary Λ R F hR hRInv hF hFlip
    hBoost state hState hHelicity O hOp a hCont hDMeas vacuum create J Gen hVacuum hComm hWard hInt
    hWeakVacuum T hU hCov f translated hWave K hOrigin hK hContinuous mom hMom hMatch
    hStateNorm hWaveMeas hWaveInt hParseval hDiagInt ρ hρ hSupport q hq hExpectation

end Coelestis.QuantumFieldTheory
