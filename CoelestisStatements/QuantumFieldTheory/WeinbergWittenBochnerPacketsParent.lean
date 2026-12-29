import CoelestisStatements.QuantumFieldTheory.WeinbergWittenConservedWardParent

/-!
# QF-22 · Double-packet readouts from Bochner smearing

The product integral of a scalar Hilbert pairing between two integrable
sections equals the pairing of the two integrated vectors. A bounded
component representative can therefore act on an actual ball packet
before or after Bochner integration. A separate spectral representation
of the regular origin-current kernel on those same packets then
supplies both readouts used by the diagonal localization argument.

The sections in this construction are regular Hilbert-space-valued
profiles. In an atomic spectral model they can describe ordinary
vectors. Sharp continuum momentum eigenstates and distribution-valued
creation fields are outside the Bochner construction.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- A double-packet matrix element of a bounded operator is the
product integral of its pointwise Hilbert-space matrix element. -/
theorem weinberg_witten_bochner_packet_pairing
    {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A : H →L[ℂ] H) (u : X → H) (v : Y → H)
    (hu : Integrable u μ) (hv : Integrable v ν) :
    Integrable (fun z : X × Y => ⟪u z.1, A (v z.2)⟫_ℂ) (μ.prod ν) ∧
      (∫ z : X × Y, ⟪u z.1, A (v z.2)⟫_ℂ ∂μ.prod ν) =
        ⟪∫ x, u x ∂μ, A (∫ y, v y ∂ν)⟫_ℂ := by
  sorry

/-- Integrating regular mode profiles on a ball gives actual bra
and ket packet vectors. A bounded representative acting correctly
on the mode profiles and on the prepared packet gives the
momentum-labelled readout from Fubini. The kernel readout is the
supplied independent spectral representation of the same pairing. -/
theorem weinberg_witten_ball_readouts_of_bochner_smearing
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : ℕ}
    (state : P → H)
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (a : Fin r → Fin 4) (J₀ : H →ₗ[ℂ] H) (K : V → V → ℂ) (mom : V → P)
    (p : V) (ε : ℝ) (A : H →L[ℂ] H)
    (hMode : IntegrableOn (fun x => state (mom x)) (Metric.ball p ε))
    (hModeAct : ∀ᵐ x ∂(volume : Measure V).restrict (Metric.ball p ε),
      A (state (mom x)) = O (fun j => axialCircularVector (a j)) (state (mom x)))
    (hPacketAct : A (∫ x in Metric.ball p ε, state (mom x)) =
      J₀ (∫ x in Metric.ball p ε, state (mom x)))
    (hKernelInt : Integrable (fun z : V × V => K z.1 z.2)
      (((volume : Measure V).restrict (Metric.ball p ε)).prod
        ((volume : Measure V).restrict (Metric.ball p ε))))
    (hKernelRead : (∫ z : V × V, K z.1 z.2
      ∂((volume : Measure V).restrict (Metric.ball p ε)).prod
        ((volume : Measure V).restrict (Metric.ball p ε))) =
      ⟪∫ x in Metric.ball p ε, state (mom x),
        J₀ (∫ x in Metric.ball p ε, state (mom x))⟫_ℂ) :
    let ν := (volume : Measure V).restrict (Metric.ball p ε)
    ∃ bra ket : H,
      Integrable (fun z : V × V => K z.1 z.2) (ν.prod ν) ∧
      Integrable (fun z : V × V =>
        weinbergWittenForwardComponent state O a (mom z.2, mom z.1)) (ν.prod ν) ∧
      (∫ z, K z.1 z.2 ∂ν.prod ν) = ⟪bra, J₀ ket⟫_ℂ ∧
      (∫ z, weinbergWittenForwardComponent state O a (mom z.2, mom z.1) ∂ν.prod ν) =
        ⟪bra, J₀ ket⟫_ℂ := by
  sorry

/-- A regular Bochner smearing model derives the momentum-labelled
side of the double-packet readout, leaving the origin current kernel
represented on the same prepared packets. The localization and
weak-Ward argument then gives the spacelike rank bound. -/
theorem weinberg_witten_rank_bound_of_bochner_packets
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
    (hSmearing : ∀ (p : V) (ε : ℝ), 0 < ε →
      let ν := (volume : Measure V).restrict (Metric.ball p ε)
      let packet := ∫ x, state (mom x) ∂ν
      ∃ A : H →L[ℂ] H,
        Integrable (fun x => state (mom x)) ν ∧
        (∀ᵐ x ∂ν, A (state (mom x)) =
          O (fun j => axialCircularVector (a j)) (state (mom x))) ∧
        A packet = J 0 packet ∧
        Integrable (fun z : V × V => K z.1 z.2) (ν.prod ν) ∧
        (∫ z, K z.1 z.2 ∂ν.prod ν) = ⟪packet, J 0 packet⟫_ℂ)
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
