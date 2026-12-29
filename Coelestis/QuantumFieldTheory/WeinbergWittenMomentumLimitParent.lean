import Coelestis.QuantumFieldTheory.WeinbergWittenWardPacketParent

/-!
# QF-22 · The translation expectation of a localized momentum packet

In a regular momentum realization preserving the inner product, the
spectral generator formula identifies the actual packet expectation
with the momentum average. Concentration of the squared wave function
then determines its limit for an energy or momentum component.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

open private tendsto_ward_packet_expectations from Coelestis.QuantumFieldTheory.WeinbergWittenWardPacketParent

/-- In an inner-product-preserving regular momentum realization, the
expectation of the translation generator is the squared-wave-function
average of its spectral multiplier. Hölder's inequality supplies
integrability from the two L² wave functions. -/
theorem weinberg_witten_translation_expectation_spectral_average
    {A Y H : Type*} [AddCommGroup A] [Module ℝ A] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ν : Measure Y) (T : Multiplicative A →* (H →ₗ[ℂ] H))
    (B : A →ₗ[ℝ] (Y → ℝ)) (wave : H → Y → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun (x : A) (p : Y) => 2 * Real.pi * B x p) x p * wave u p)
    (Gen : H →ₗ[ℂ] H) (a : A) (u : H)
    (hInner : ⟪u, Gen u⟫_ℂ = ∫ p, conj (wave u p) * wave (Gen u) p ∂ν)
    (hSelf : ⟪u, u⟫_ℂ = ∫ p, conj (wave u p) * wave u p ∂ν)
    (hLp : MemLp (wave u) 2 ν) (hGenLp : MemLp (wave (Gen u)) 2 ν)
    (hDerivative : ∀ᵐ p ∂ν, HasDerivAt
      (fun t : ℝ => wave (T (Multiplicative.ofAdd (t • a)) u) p)
      ((↑(2 * Real.pi) : ℂ) * Complex.I * wave (Gen u) p) 0) :
    Integrable (fun p => (‖wave u p‖ ^ 2 : ℝ) * B a p) ν ∧
    ⟪u, Gen u⟫_ℂ = (∫ p, ((‖wave u p‖ ^ 2 * B a p : ℝ) : ℂ) ∂ν) ∧
    (∫ p, ‖wave u p‖ ^ 2 ∂ν) = ‖u‖ ^ 2 := by
  have hSpectral : ∀ᵐ p ∂ν, wave (Gen u) p = (B a p : ℂ) * wave u p :=
    hDerivative.mono fun p hp => wigner_translation_generator_spectral_component T B wave hWave Gen a p u hp
  have hStarNorm (p : Y) : conj (wave u p) * wave u p = ((‖wave u p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hWeighted : (fun p => conj (wave u p) * wave (Gen u) p) =ᵐ[ν]
      (fun p => ((‖wave u p‖ ^ 2 * B a p : ℝ) : ℂ)) := by
    filter_upwards [hSpectral] with p hp
    rw [hp, Complex.ofReal_mul, ← hStarNorm]
    ring
  have hConj : MemLp (fun p => conj (wave u p)) 2 ν := hLp.star
  have hIntC : Integrable (fun p => ((‖wave u p‖ ^ 2 * B a p : ℝ) : ℂ)) ν :=
    (hConj.integrable_mul hGenLp).congr hWeighted
  have hInt : Integrable (fun p => ‖wave u p‖ ^ 2 * B a p) ν := hIntC.re
  refine ⟨hInt, hInner.trans (integral_congr_ae hWeighted), ?_⟩
  apply Complex.ofReal_injective
  calc
    (↑(∫ p, ‖wave u p‖ ^ 2 ∂ν) : ℂ) = ∫ p, ((‖wave u p‖ ^ 2 : ℝ) : ℂ) ∂ν :=
      (integral_ofReal (𝕜 := ℂ)).symm
    _ = ∫ p, conj (wave u p) * wave u p ∂ν := integral_congr_ae (ae_of_all _ fun p => (hStarNorm p).symm)
    _ = ⟪u, u⟫_ℂ := hSelf.symm
    _ = (↑(‖u‖ ^ 2) : ℂ) := by
      calc
        ⟪u, u⟫_ℂ = (RCLike.ofReal (RCLike.re ⟪u, u⟫_ℂ) : ℂ) :=
          (inner_self_ofReal_re (𝕜 := ℂ) u).symm
        _ = (↑(‖u‖ ^ 2) : ℂ) := by
          rw [inner_self_eq_norm_sq, RCLike.ofReal_eq_complex_ofReal]

/-- If regular packets concentrate at a four-momentum, the expectations
of a translation generator for one coordinate converge to that coordinate.
The coordinate may be energy or spatial momentum. -/
theorem weinberg_witten_localized_translation_expectation
    {A V H : Type*} [AddCommGroup A] [Module ℝ A] [MeasurableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ν : Measure V) (T : Multiplicative A →* (H →ₗ[ℂ] H))
    (B : A →ₗ[ℝ] (V → ℝ)) (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun (x : A) (p : V) => 2 * Real.pi * B x p) x p * wave u p)
    (Gen : H →ₗ[ℂ] H) (a : A) (ψ : ℕ → H) (hNorm : ∀ n, ‖ψ n‖ = 1)
    (hInner : ∀ n, ⟪ψ n, Gen (ψ n)⟫_ℂ = ∫ p, conj (wave (ψ n) p) * wave (Gen (ψ n)) p ∂ν)
    (hSelf : ∀ n, ⟪ψ n, ψ n⟫_ℂ = ∫ p, conj (wave (ψ n) p) * wave (ψ n) p ∂ν)
    (hLp : ∀ n, MemLp (wave (ψ n)) 2 ν) (hGenLp : ∀ n, MemLp (wave (Gen (ψ n))) 2 ν)
    (hMeas : ∀ n, Measurable (wave (ψ n)))
    (hDerivative : ∀ n, ∀ᵐ p ∂ν, HasDerivAt
      (fun t : ℝ => wave (T (Multiplicative.ofAdd (t • a)) (ψ n)) p)
      ((↑(2 * Real.pi) : ℂ) * Complex.I * wave (Gen (ψ n)) p) 0)
    (p₀ : P) (mom : V → P) (hMom : Measurable mom) (i : Fin 4)
    (hPair : ∀ p, B a p = (mom p i).re)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂ν, wave (ψ n) p ≠ 0 → dist (mom p) p₀ < ρ n) :
    Tendsto (fun n => ⟪ψ n, Gen (ψ n)⟫_ℂ) atTop (𝓝 ((p₀ i).re : ℂ)) := by
  let D (p : P) : ℂ := (p i).re
  let K (_ p : V) := D (mom p)
  let μ (n : ℕ) := weinbergWittenPacketLaw ν mom (wave (ψ n))
  have hD : Continuous D :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply i))
  have hSpec (n : ℕ) := weinberg_witten_translation_expectation_spectral_average ν T B wave hWave
    Gen a (ψ n) (hInner n) (hSelf n) (hLp n) (hGenLp n) (hDerivative n)
  have hKernel (n : ℕ) (p : V) : weinbergWittenRegularPacketKernel K (wave (ψ n)) p p =
      ((‖wave (ψ n) p‖ ^ 2 * B a p : ℝ) : ℂ) := by
    change conj (wave (ψ n) p) * ((mom p i).re : ℂ) * wave (ψ n) p = _
    rw [← hPair, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hInt (n : ℕ) : Integrable (fun p => weinbergWittenRegularPacketKernel K (wave (ψ n)) p p) ν :=
    (hSpec n).1.ofReal.congr (ae_of_all _ fun p => (hKernel n p).symm)
  have hLaw (n : ℕ) := weinberg_witten_packet_law_diagonal ν mom hMom (wave (ψ n))
    (hMeas n) ((hLp n).integrable_norm_pow (p := 2) (by decide))
    (by rw [(hSpec n).2.2, hNorm n, one_pow]) K D hD.measurable (fun _ => rfl) (hInt n)
  have hLocal (n : ℕ) : ∀ᵐ p ∂μ n, dist p p₀ < ρ n :=
    (hLaw n).2.2.2 (Metric.ball p₀ (ρ n)) Metric.isOpen_ball.measurableSet (hSupport n)
  have hEq (n : ℕ) : (∫ p, D p ∂μ n) = ⟪ψ n, Gen (ψ n)⟫_ℂ := by
    rw [(hLaw n).2.2.1, (hSpec n).2.1]
    exact integral_congr_ae (ae_of_all _ (hKernel n))
  simpa only [hEq] using tendsto_ward_packet_expectations μ (fun n => (hLaw n).1) p₀ ρ hρ
    hLocal D hD.continuousAt (fun n => (hLaw n).2.1)

/-- For the energy-density component of a covariant rank-two stress
operator, regular Ward packets localized at a unit-energy null
momentum give the helicity bound. The energy expectation limit follows
from the translation representation on these packets. -/
theorem weinberg_witten_stress_tensor_rank_bound_of_energy_packets
    {A V H : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => P) (H →ₗ[ℂ] H))
    (hOp : ∀ g (v : Fin 2 → P) x, O v (U g x) = U g (O (fun j => Λ (g⁻¹) *ᵥ v j) x))
    (hCont : ContinuousAt (weinbergWittenForwardComponent state O (fun _ => 0))
      (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1))
    (hDMeas : Measurable (fun p => weinbergWittenForwardComponent state O (fun _ => 0) (p, p)))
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
    (translations : Multiplicative A →* (H →ₗ[ℂ] H))
    (spatial : V →ₗ[ℝ] A)
    (hSpatial : ∀ x, T (Multiplicative.ofAdd x) = translations (Multiplicative.ofAdd (spatial x)))
    (B : A →ₗ[ℝ] (V → ℝ)) (aTime : A)
    (hSpatialPair : ∀ x p, B (spatial x) p = ⟪p, x⟫_ℝ)
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (translations (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun (x : A) (p : V) => 2 * Real.pi * B x p) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V,
      weinbergWittenRegularPacketKernel K (wave u) p' p)
    (hK : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (wave (create n vacuum)) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (wave (create n vacuum)) (w + p) p) 0)
    (mom : V → P) (hMom : Measurable mom)
    (hEnergy : ∀ p, B aTime p = (mom p 0).re)
    (hMatch : ∀ p, K p p = weinbergWittenForwardComponent state O (fun _ => 0) (mom p, mom p))
    (hStateNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hInner : ∀ n, ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ =
      ∫ p, conj (wave (create n vacuum) p) * wave (Gen (create n vacuum)) p)
    (hSelf : ∀ n, ⟪create n vacuum, create n vacuum⟫_ℂ =
      ∫ p, conj (wave (create n vacuum) p) * wave (create n vacuum) p)
    (hLp : ∀ n, MemLp (wave (create n vacuum)) 2 volume)
    (hGenLp : ∀ n, MemLp (wave (Gen (create n vacuum))) 2 volume)
    (hMeas : ∀ n, Measurable (wave (create n vacuum)))
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (wave (create n vacuum)) p p))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), wave (create n vacuum) p ≠ 0 →
      dist (mom p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (hDerivative : ∀ n, ∀ᵐ p ∂(volume : Measure V), HasDerivAt
      (fun t : ℝ => wave (translations (Multiplicative.ofAdd (t • aTime)) (create n vacuum)) p)
      ((↑(2 * Real.pi) : ℂ) * Complex.I * wave (Gen (create n vacuum)) p) 0) :
    (let p₀ := weinbergWittenTransverseMomentum 0 1
     weinbergWittenForwardComponent state O (fun _ => 0) (p₀, p₀) = 1) ∧ |m| ≤ (2 : ℤ) := by
  have hWaveSpatial (x : V) (u : H) (p : V) :
      wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p := by
    rw [hSpatial, hWave, wignerTranslationPhase, wignerTranslationPhase, hSpatialPair]
  have hSpec (n : ℕ) :=
    weinberg_witten_translation_expectation_spectral_average (volume : Measure V)
      translations B wave hWave Gen aTime (create n vacuum) (hInner n) (hSelf n) (hLp n)
      (hGenLp n) (hDerivative n)
  have hExpectation : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ) atTop (𝓝 1) := by
    have h := weinberg_witten_localized_translation_expectation (volume : Measure V)
      translations B wave hWave Gen aTime (fun n => create n vacuum) hStateNorm
      hInner hSelf hLp hGenLp hMeas hDerivative (weinbergWittenTransverseMomentum 0 1) mom hMom 0 hEnergy ρ hρ hSupport
    simpa [weinbergWittenTransverseMomentum] using h
  have h := weinberg_witten_rank_bound_of_localized_ward_packets m U hUnitary Λ R F hR hRInv
    hF hFlip hBoost state hState hHelicity O hOp (fun _ => 0) hCont hDMeas
    vacuum create J Gen hVacuum hComm hWard hInt hVacuumCutoff T hU hCov wave hWaveSpatial
    K hOrigin hK hContinuous mom hMom hMatch hStateNorm hMeas
    (fun n => (hLp n).integrable_norm_pow (p := 2) (by decide))
    (fun n => (hSpec n).2.2) hDiagInt ρ hρ hSupport 1 one_ne_zero hExpectation
  exact ⟨h.1, h.2.2⟩

end Coelestis.QuantumFieldTheory
