import CoelestisStatements.QuantumFieldTheory.WeinbergWittenMomentumLimitParent

/-!
# QF-22 · The internal-charge branch of the Weinberg–Witten bound

The internal symmetry fixes the vacuum. An operator transforming by an
internal character creates a packet with that character. Differentiating
identifies its charge under the internal generator, and Ward packet
localization supplies the forward limit for the current.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- The character of an internal one-parameter symmetry at charge `q`. -/
noncomputable def internalChargePhase (q θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * (q : ℂ) * Complex.I)

/-- The invariant vacuum has zero differentiated internal charge. A
creation operator of internal character `q` produces a charge eigenvector
on the domain of the internal generator. -/
theorem internal_charge_of_covariant_creation
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Multiplicative ℝ →* (H →ₗ[ℂ] H))
    (Q : H →ₗ[ℂ] H) (vacuum : H) (create : H →L[ℂ] H) (q : ℝ)
    (hInvariant : ∀ θ : ℝ, A (Multiplicative.ofAdd θ) vacuum = vacuum)
    (hCov : ∀ θ : ℝ, ∀ u : H,
      A (Multiplicative.ofAdd θ) (create u) =
        internalChargePhase q θ • create (A (Multiplicative.ofAdd θ) u))
    (hVacuumDerivative : HasDerivAt (fun θ : ℝ => A (Multiplicative.ofAdd θ) vacuum)
      (Complex.I • Q vacuum) 0)
    (hPacketDerivative : HasDerivAt (fun θ : ℝ => A (Multiplicative.ofAdd θ) (create vacuum))
      (Complex.I • Q (create vacuum)) 0) :
    Q vacuum = 0 ∧ Q (create vacuum) = (q : ℂ) • create vacuum := by
  sorry

/-- For a covariant current, an internal symmetry acting by a nonzero
character on the packet creation operators fixes the packet charge and
gives the Weinberg–Witten current helicity bound. -/
theorem weinberg_witten_current_rank_bound_of_internal_charge_packets
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type*} [Group G]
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
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 => P) (H →ₗ[ℂ] H))
    (hOp : ∀ g (v : Fin 1 → P) x, O v (U g x) = U g (O (fun j => Λ (g⁻¹) *ᵥ v j) x))
    (hCont : ContinuousAt (weinbergWittenForwardComponent state O (fun _ => 0))
      (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1))
    (hDMeas : Measurable (fun p => weinbergWittenForwardComponent state O (fun _ => 0) (p, p)))
    (vacuum : H) (create : ℕ → H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H)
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
    (hMatch : ∀ p, K p p = weinbergWittenForwardComponent state O (fun _ => 0) (mom p, mom p))
    (hStateNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (wave (create n vacuum)))
    (hWaveInt : ∀ n, Integrable (fun p => ‖wave (create n vacuum) p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖wave (create n vacuum) p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (wave (create n vacuum)) p p))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), wave (create n vacuum) p ≠ 0 →
      dist (mom p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (A : Multiplicative ℝ →* (H →ₗ[ℂ] H)) (q : ℝ) (hq : q ≠ 0)
    (hInvariant : ∀ θ : ℝ, A (Multiplicative.ofAdd θ) vacuum = vacuum)
    (hCreation : ∀ n, ∀ θ : ℝ, ∀ u : H,
      A (Multiplicative.ofAdd θ) (create n u) =
        internalChargePhase q θ • create n (A (Multiplicative.ofAdd θ) u))
    (hVacuumDerivative : HasDerivAt (fun θ : ℝ => A (Multiplicative.ofAdd θ) vacuum)
      (Complex.I • Gen vacuum) 0)
    (hPacketDerivative : ∀ n, HasDerivAt (fun θ : ℝ => A (Multiplicative.ofAdd θ) (create n vacuum))
      (Complex.I • Gen (create n vacuum)) 0) :
    (let p₀ := weinbergWittenTransverseMomentum 0 1
     weinbergWittenForwardComponent state O (fun _ => 0) (p₀, p₀) = (q : ℂ)) ∧ |m| ≤ (1 : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
