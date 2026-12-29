import CoelestisStatements.QuantumFieldTheory.WeinbergWittenDistributionalCovarianceParent

/-!
# QF-22 · Forward charge from spectral Ward packets

The weak vacuum cutoff identifies a packet's diagonal kernel integral
with its actual generator expectation. Localized normalized packet
laws recover the forward diagonal value from the expectation limit.
If the Ward and Lorentz-covariant kernels are presented separately,
smooth product tests compare them at nonzero spacelike transfers.
Their continuous extensions give the same forward value after taking
the spacelike limit, which supplies the input to the spectral rank bound.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- Actual normalized spectral Ward packets with convergent generator
expectations determine the forward value of their regular origin kernel. -/
theorem weinberg_witten_spectral_forward_value_of_weak_ward
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (mom : V → P) (coord : P → V) (p₀ : P)
    (hMom : Measurable mom) (hCoord : Function.LeftInverse coord mom)
    (hCoordCont : ContinuousAt coord p₀)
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
    (hTranslationCov : ∀ n x, T (Multiplicative.ofAdd x) (J x (create n vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum)))
    (f : ℕ → V → ℂ) (translated : ℕ → V → V → ℂ)
    (hWave : ∀ n, ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated n x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f n p)
    (K : V → V → ℂ)
    (hOrigin : ∀ n x, ⟪T (Multiplicative.ofAdd x) (create n vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum))⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated n x) p' p)
    (hKernelInt : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (f n) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hKernelCont : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (f n) (w + p) p) 0)
    (hPacketNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (f n))
    (hWaveInt : ∀ n, Integrable (fun p => ‖f n p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖f n p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (f n) p p))
    (hDiagMeas : Measurable (fun p : P => K (coord p) (coord p)))
    (hWardCont : ContinuousAt (fun z : V × V => K z.2 z.1) (coord p₀, coord p₀))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), f n p ≠ 0 → dist (mom p) p₀ < ρ n)
    (q : ℂ)
    (hExpectation : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ) atTop (𝓝 q)) :
    K (coord p₀) (coord p₀) = q := by
  sorry

/-- Weak Ward localization supplies the nonzero forward input of the
spectral rank bound. The regular Ward and Lorentz-covariant
representatives need only agree under smooth tests at nonzero
spacelike transfer. Their forward agreement follows by a limit. -/
theorem weinberg_witten_spectral_rank_bound_of_weak_ward
    {V H G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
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
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests volume
      {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g w))
    (a : Fin r → Fin 4)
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
    (hTranslationCov : ∀ n x, T (Multiplicative.ofAdd x) (J x (create n vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum)))
    (f : ℕ → V → ℂ) (translated : ℕ → V → V → ℂ)
    (hWave : ∀ n, ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated n x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f n p)
    (K : V → V → ℂ)
    (hOrigin : ∀ n x, ⟪T (Multiplicative.ofAdd x) (create n vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum))⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated n x) p' p)
    (hKernelInt : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (f n) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hKernelCont : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (f n) (w + p) p) 0)
    (hPacketNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (f n))
    (hWaveInt : ∀ n, Integrable (fun p => ‖f n p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖f n p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (f n) p p))
    (hDiagMeas : Measurable (fun p : P => K (coord p) (coord p)))
    (hWardCont : ContinuousAt (fun z : V × V => K z.2 z.1) (coord (weinbergWittenTransverseMomentum 0 1), coord (weinbergWittenTransverseMomentum 0 1)))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), f n p ≠ 0 → dist (mom p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (q : ℂ)
    (hExpectation : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ) atTop (𝓝 q))
    (hq : q ≠ 0)
    (hCompareRegular : ∀ z : V × V,
      weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      ContinuousAt (fun z => K z.2 z.1 - A z (fun j => axialCircularVector (a j))) z)
    (hCompare : weinbergWittenZeroOnProductTests volume
      {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
      (fun z => K z.2 z.1 - A z (fun j => axialCircularVector (a j))))
    (hCont : let x := coord (weinbergWittenTransverseMomentum 0 1)
      ContinuousAt (fun z => A z (fun j => axialCircularVector (a j))) (x, x)) :
    (let x := coord (weinbergWittenTransverseMomentum 0 1)
     A (x, x) (fun j => axialCircularVector (a j)) = q) ∧
    (∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => A (coord (weinbergWittenTransverseMomentum (E n) (v n)),
        coord (weinbergWittenTransverseMomentum (-E n) (v n)))
          (fun j => axialCircularVector (a j))) atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
