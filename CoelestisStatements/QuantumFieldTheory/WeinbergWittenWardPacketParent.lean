import CoelestisStatements.QuantumFieldTheory.WeinbergWittenForwardParent

/-!
# QF-22 · From regular Ward packets to the Weinberg–Witten bound

The Ward commutator fixes the integrated diagonal kernel of a regular
packet through its actual generator expectation. Normalized squared
momentum wave functions yield probability measures on the physical
momentum chart. Concentration and convergence of the generator expectations
identify the forward operator component and give the spacelike rank bound.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace FourierTransform ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- The Ward commutator of a spatially covariant current with a regular
kernel at the origin identifies the integrated packet diagonal with the
actual generator expectation. The packet need only lie in the domain of
the generator on the regular state space. -/
theorem weinberg_witten_gaussian_diagonal_expectation_of_ward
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
    (hVacuumCutoff : Tendsto (fun R : ℝ => ∫ x,
      Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V,
      weinbergWittenRegularPacketKernel K (wave u) p' p)
    (hK : Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (wave (create vacuum)) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (wave (create vacuum)) (w + p) p) 0) :
    (∫ p : V, weinbergWittenRegularPacketKernel K (wave (create vacuum)) p p) = ⟪create vacuum, Gen (create vacuum)⟫_ℂ := by
  sorry

/-- Push a packet's spatial momentum probability measure to the
four-momentum chart. -/
noncomputable def weinbergWittenPacketLaw
    {V Q : Type*} [MeasurableSpace V] [MeasurableSpace Q]
    (ν : Measure V) (mom : V → Q) (f : V → ℂ) : Measure Q :=
  (ν.withDensity fun p => ENNReal.ofReal (‖f p‖ ^ 2)).map mom

/-- The normalized squared wave function yields the packet law. Its
expectation of the diagonal component is the weighted kernel diagonal,
and concentration on its momentum chart transfers to the packet law. -/
theorem weinberg_witten_packet_law_diagonal
    {V Q : Type*} [MeasurableSpace V] [MeasurableSpace Q]
    (ν : Measure V) (mom : V → Q) (hMom : Measurable mom)
    (f : V → ℂ) (hWave : Measurable f)
    (hNormInt : Integrable (fun p => ‖f p‖ ^ 2) ν)
    (hNorm : (∫ p, ‖f p‖ ^ 2 ∂ν) = 1)
    (K : V → V → ℂ) (D : Q → ℂ) (hD : Measurable D)
    (hMatch : ∀ p, K p p = D (mom p))
    (hInt : Integrable (fun p => weinbergWittenRegularPacketKernel K f p p) ν) :
    let μ := weinbergWittenPacketLaw ν mom f
    IsProbabilityMeasure μ ∧ Integrable D μ ∧
      (∫ x, D x ∂μ) = (∫ p, weinbergWittenRegularPacketKernel K f p p ∂ν) ∧
      ∀ s : Set Q, MeasurableSet s →
        (∀ᵐ p ∂ν, f p ≠ 0 → mom p ∈ s) → ∀ᵐ x ∂μ, x ∈ s := by
  sorry

/-- Regular localized Ward packets identify the forward component and
imply the Weinberg–Witten rank bound. The generator expectations may vary
from packet to packet and need only converge to a nonzero value. -/
theorem weinberg_witten_rank_bound_of_localized_ward_packets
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
    (hVacuumCutoff : Tendsto (fun R : ℝ => ∫ x,
      Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V,
      weinbergWittenRegularPacketKernel K (wave u) p' p)
    (hK : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (wave (create n vacuum)) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (wave (create n vacuum)) (w + p) p) 0)
    (mom : V → P) (hMom : Measurable mom)
    (hMatch : ∀ p, K p p = weinbergWittenForwardComponent state O a (mom p, mom p))
    (hStateNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (wave (create n vacuum)))
    (hWaveInt : ∀ n, Integrable (fun p => ‖wave (create n vacuum) p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖wave (create n vacuum) p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (wave (create n vacuum)) p p))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), wave (create n vacuum) p ≠ 0 →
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
