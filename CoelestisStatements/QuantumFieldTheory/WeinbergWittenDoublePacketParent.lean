import CoelestisStatements.QuantumFieldTheory.WeinbergWittenWeakWardParent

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
  sorry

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
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
