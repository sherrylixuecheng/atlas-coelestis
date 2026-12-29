import CoelestisStatements.QuantumFieldTheory.WeinbergWittenInternalChargeParent

/-!
# QF-22 · Ward packets with an orbit kernel and a weak vacuum cutoff

The regular Fourier kernel is needed on the translated orbit of a tested
packet. The vacuum cutoff contributes through the single matrix element
selected by that packet's creation operator. These two local conditions
suffice for the Gaussian Ward comparison and forward rank bound.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate FourierTransform

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- A vacuum cutoff remainder need only vanish in the matrix element
selected by the packet creation operator. -/
theorem weinberg_witten_cutoff_expectation_of_weak_vacuum
    {X H I : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure X) (l : Filter I) [l.IsCountablyGenerated]
    (vacuum : H) (create : H →L[ℂ] H) (J : X → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)) ν)
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum) ∂ν) =
      Gen (create vacuum) - create (Gen vacuum))
    (w : I → X → ℂ)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (w i) ν)
    (hBound : ∀ᶠ i in l, ∀ᵐ x ∂ν, ‖w i x‖ ≤ 1)
    (hPoint : ∀ᵐ x ∂ν, Tendsto (fun i => w i x) l (𝓝 1))
    (hIntegrable : ∀ᶠ i in l, Integrable (fun x => w i x • J x (create vacuum)) ν ∧
      Integrable (fun x => w i x • J x vacuum) ν)
    (hWeak : Tendsto (fun i => ⟪create vacuum, create (∫ x, w i x • J x vacuum ∂ν)⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J x (create vacuum) ∂ν⟫_ℂ) l
      (𝓝 ⟪create vacuum, Gen (create vacuum)⟫_ℂ) := by
  sorry

/-- The two-momentum formula for one packet follows from its translation
orbit. The representative on that orbit may be specified almost
everywhere separately for each translation. -/
theorem weinberg_witten_current_translation_on_packet_orbit
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (J : V → H →ₗ[ℂ] H) (ψ : H)
    (hCov : ∀ x, T (Multiplicative.ofAdd x) (J x ψ) = J 0 (T (Multiplicative.ofAdd x) ψ))
    (f : V → ℂ) (translated : V → V → ℂ)
    (hWave : ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f p)
    (K : V → V → ℂ)
    (hOrigin : ∀ x, ⟪T (Multiplicative.ofAdd x) ψ, J 0 (T (Multiplicative.ofAdd x) ψ)⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated x) p' p)
    (x : V) :
    ⟪ψ, J x ψ⟫_ℂ = ∫ p : V, ∫ p' : V,
      Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) *
        weinbergWittenRegularPacketKernel K f p' p := by
  sorry

/-- The integrated diagonal of a regular packet equals its generator
expectation when the origin kernel is known along the packet's
translation orbit and only the selected vacuum matrix element vanishes. -/
theorem weinberg_witten_gaussian_diagonal_expectation_of_weak_ward
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (vacuum : H) (create : H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)))
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum)) =
      Gen (create vacuum) - create (Gen vacuum))
    (hInt : ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hWeakVacuum : Tendsto (fun R : ℝ => ⟪create vacuum,
      create (∫ x, Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum)⟫_ℂ) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x, T (Multiplicative.ofAdd x) (J x (create vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create vacuum)))
    (f : V → ℂ) (translated : V → V → ℂ)
    (hWave : ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f p)
    (K : V → V → ℂ)
    (hOrigin : ∀ x, ⟪T (Multiplicative.ofAdd x) (create vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create vacuum))⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated x) p' p)
    (hK : Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      f (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K f (w + p) p) 0) :
    (∫ p : V, weinbergWittenRegularPacketKernel K f p p) = ⟪create vacuum, Gen (create vacuum)⟫_ℂ := by
  sorry

/-- Localized regular packets with orbit kernels and weak vacuum cutoff
remainders identify the forward component. Convergence of the generator
expectations to a nonzero limit gives the spacelike rank bound. -/
theorem weinberg_witten_rank_bound_of_weak_ward_packets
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
    (hMatch : ∀ p, K p p = weinbergWittenForwardComponent state O a (mom p, mom p))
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
