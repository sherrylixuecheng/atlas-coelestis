import Coelestis.QuantumFieldTheory.WeinbergWittenSpectralWardParent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QF-22 · Internal charge and energy on the same spectral Ward packets

Both branches use spatial Lebesgue coordinates on the positive
massless shell, and the Lorentz-covariant kernel's time component is
the actual weak-Ward kernel. The internal character fixes the charge
on the prepared packet. In the stress-tensor branch time translations
act by the shell energy multiplier, and packet localization gives the
unit-energy limit. Both results feed those generator expectations to
the continuous-spectrum rank bound.

The wave map represents the one-particle spectral component and is
not required to preserve the vacuum norm. The stipulated generator
action and differentiation concern the vacuum and prepared packets.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The massless shell graph in time, z, x, y coordinate order. -/
noncomputable def weinbergWittenMasslessShell (k : EuclideanSpace ℝ (Fin 3)) :
    Fin 4 → ℂ :=
  ![‖k‖, k 0, k 1, k 2]

/-- The real spatial coordinates of a four-momentum in the massless chart. -/
noncomputable def weinbergWittenSpatialChart (p : Fin 4 → ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 => (p j.succ).re)

/-- The current or stress tensor's all-time component, in bra-first
order for the Ward convolution. -/
def weinbergWittenTemporalKernel {r : ℕ}
    (A : (V3 × V3) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (bra ket : V3) : ℂ :=
  A (ket, bra) (fun _ => axialCircularVector 0)

private theorem masslessShell_continuous : Continuous weinbergWittenMasslessShell := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [weinbergWittenMasslessShell] <;> fun_prop

private theorem spatialChart_continuous : Continuous weinbergWittenSpatialChart := by
  unfold weinbergWittenSpatialChart
  fun_prop

private theorem spatialChart_leftInverse :
    Function.LeftInverse weinbergWittenSpatialChart weinbergWittenMasslessShell := by
  intro k
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;> simp [weinbergWittenSpatialChart, weinbergWittenMasslessShell]

private theorem masslessShell_rest (E : ℝ) (hE : 0 < E) :
    weinbergWittenMasslessShell (weinbergWittenSpatialChart (weinbergWittenAxialMomentum E)) =
      weinbergWittenAxialMomentum E := by
  let k := weinbergWittenSpatialChart (weinbergWittenAxialMomentum E)
  have hNorm : ‖k‖ = E := by
    rw [EuclideanSpace.norm_eq]
    simp [k, weinbergWittenSpatialChart, weinbergWittenAxialMomentum, Fin.sum_univ_succ,
      Real.sqrt_sq_eq_abs, abs_of_pos hE]
  ext j
  change weinbergWittenMasslessShell k j = _
  fin_cases j
  · exact congrArg (fun e : ℝ => (e : ℂ)) hNorm
  all_goals simp [weinbergWittenMasslessShell, k, weinbergWittenSpatialChart,
    weinbergWittenAxialMomentum]

private theorem temporalKernel_smooth_readout {r : ℕ}
    (A : V3 × V3 → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (D : Set (V3 × V3)) :
    weinbergWittenZeroOnProductTests volume D
      (fun z => weinbergWittenTemporalKernel A z.2 z.1 -
        A z (fun _ => axialCircularVector 0)) := by
  intro φ ψ _ _ _ _ _ _ _
  have hZero (z : V3 × V3) :
      (φ z.1 * ψ z.2) • (weinbergWittenTemporalKernel A z.2 z.1 -
        A z (fun _ => axialCircularVector 0)) = 0 := by
    simp [weinbergWittenTemporalKernel]
  simp only [hZero, integral_zero]
  exact ⟨integrable_zero _ _ _, trivial⟩

/-- Internal symmetry fixes the charge of the same prepared packets used
by the continuous-spectrum Ward rank bound for the time component
of a Lorentz-covariant current. -/
theorem weinberg_witten_spectral_internal_ward_bound
    {H G : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℤ) (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ)) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (act : G → V3 → V3)
    (hAct : ∀ g x, weinbergWittenMasslessShell (act g x) = Λ g *ᵥ weinbergWittenMasslessShell x)
    (χ : G → V3 → ℂ) (hχ : ∀ g x, χ g x ≠ 0)
    (hPolar : ∀ (E : ℝ), 0 < E → ∀ θ,
      χ (R θ) (weinbergWittenSpatialChart (weinbergWittenAxialMomentum E)) = axialRotationPhase m (θ / 2) ∧
      χ (R θ) (act F (weinbergWittenSpatialChart (weinbergWittenAxialMomentum E))) =
        axialRotationPhase m (-θ / 2))
    (A : V3 × V3 → MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 => P) ℂ)
    (hRegular : ∀ g w (z : V3 × V3),
      weinbergWittenMinkowskiSquare (weinbergWittenMasslessShell z.2 - weinbergWittenMasslessShell z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ act χ A g w) z)
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests volume
      {z : V3 × V3 | weinbergWittenMinkowskiSquare (weinbergWittenMasslessShell z.2 - weinbergWittenMasslessShell z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g w))
    (vacuum : H) (create : ℕ → H →L[ℂ] H) (J : V3 → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H)
    (hComm : ∀ n, Integrable (fun x => J x (create n vacuum) - create n (J x vacuum)))
    (hWard : ∀ n, (∫ x, J x (create n vacuum) - create n (J x vacuum)) =
      Gen (create n vacuum) - create n (Gen vacuum))
    (hInt : ∀ n, ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create n vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hWeakVacuum : ∀ n, Tendsto (fun R : ℝ => ⟪create n vacuum,
      create n (∫ x, Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum)⟫_ℂ) atTop (𝓝 0))
    (T : Multiplicative V3 →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hTranslationCov : ∀ n x, T (Multiplicative.ofAdd x) (J x (create n vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum)))
    (wave : H → V3 → ℂ) (translated : ℕ → V3 → V3 → ℂ)
    (hWave : ∀ n, ∀ x : V3, ∀ᵐ p ∂(volume : Measure V3), translated n x p =
      wignerTranslationPhase (fun x p : V3 => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave (create n vacuum) p)
    (hOrigin : ∀ n x, ⟪T (Multiplicative.ofAdd x) (create n vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum))⟫_ℂ =
      ∫ p : V3, ∫ p' : V3,
        weinbergWittenRegularPacketKernel (weinbergWittenTemporalKernel A) (translated n x) p' p)
    (hKernelInt : ∀ n, Integrable (fun z : V3 × V3 => weinbergWittenRegularPacketKernel
      (weinbergWittenTemporalKernel A) (wave (create n vacuum)) (z.1 + z.2) z.2) (volume.prod volume))
    (hKernelCont : ∀ n, ContinuousAt (fun w : V3 => ∫ p : V3,
      weinbergWittenRegularPacketKernel (weinbergWittenTemporalKernel A) (wave (create n vacuum)) (w + p) p) 0)
    (hPacketNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (wave (create n vacuum)))
    (hWaveInt : ∀ n, Integrable (fun p => ‖wave (create n vacuum) p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖wave (create n vacuum) p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel
      (weinbergWittenTemporalKernel A) (wave (create n vacuum)) p p))
    (hDiagMeas : Measurable (fun p : P =>
      weinbergWittenTemporalKernel A (weinbergWittenSpatialChart p) (weinbergWittenSpatialChart p)))
    (hWardCont : let x := weinbergWittenSpatialChart (weinbergWittenTransverseMomentum 0 1)
      ContinuousAt (fun z : V3 × V3 => weinbergWittenTemporalKernel A z.2 z.1) (x, x))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V3), wave (create n vacuum) p ≠ 0 →
      dist (weinbergWittenMasslessShell p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (S : Multiplicative ℝ →* (H →ₗ[ℂ] H)) (charge : ℝ) (hCharge : charge ≠ 0)
    (hInvariant : ∀ θ : ℝ, S (Multiplicative.ofAdd θ) vacuum = vacuum)
    (hCharacter : ∀ n (θ : ℝ) (u : H),
      S (Multiplicative.ofAdd θ) (create n u) =
        internalChargePhase charge θ • create n (S (Multiplicative.ofAdd θ) u))
    (hVacuumDerivative : HasDerivAt (fun θ : ℝ => S (Multiplicative.ofAdd θ) vacuum)
      (Complex.I • Gen vacuum) 0)
    (hPacketDerivative : ∀ n, HasDerivAt
      (fun θ : ℝ => S (Multiplicative.ofAdd θ) (create n vacuum))
      (Complex.I • Gen (create n vacuum)) 0) :
    (let x := weinbergWittenSpatialChart (weinbergWittenTransverseMomentum 0 1)
     A (x, x) (fun _ => axialCircularVector 0) = (charge : ℂ)) ∧
    (∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => A (weinbergWittenSpatialChart (weinbergWittenTransverseMomentum (E n) (v n)),
        weinbergWittenSpatialChart (weinbergWittenTransverseMomentum (-E n) (v n)))
          (fun _ => axialCircularVector 0)) atTop (𝓝 (charge : ℂ))) ∧ |m| ≤ 1 := by
  have hGen (n : ℕ) := internal_charge_of_covariant_creation S Gen vacuum (create n) charge
    hInvariant (hCharacter n) hVacuumDerivative (hPacketDerivative n)
  have hEq (n : ℕ) : ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ = (charge : ℂ) := by
    rw [(hGen n).2, inner_smul_right, inner_self_eq_norm_sq_to_K, hPacketNorm n]
    simp
  have hExpectation : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ)
      atTop (𝓝 (charge : ℂ)) := by
    simpa only [hEq] using tendsto_const_nhds
      (f := (atTop : Filter ℕ)) (x := (charge : ℂ))
  have hVacuum := (hGen 0).1
  have hq : (charge : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCharge
  have hCompare (z : V3 × V3) :
      ContinuousAt (fun z => weinbergWittenTemporalKernel A z.2 z.1 -
        A z (fun _ => axialCircularVector 0)) z := by
    simpa [weinbergWittenTemporalKernel] using
      (continuousAt_const : ContinuousAt (fun _ : V3 × V3 => (0 : ℂ)) z)
  exact weinberg_witten_spectral_rank_bound_of_weak_ward m Λ R F hR hRInv hFlip hBoost
    weinbergWittenMasslessShell weinbergWittenSpatialChart masslessShell_continuous
    spatialChart_leftInverse spatialChart_continuous.continuousAt masslessShell_rest
    act hAct χ hχ hPolar A hRegular hSmeared (fun _ => 0) vacuum create J Gen hVacuum
    hComm hWard hInt hWeakVacuum T hU hTranslationCov (fun n => wave (create n vacuum))
    translated hWave (weinbergWittenTemporalKernel A) hOrigin hKernelInt hKernelCont hPacketNorm
    hWaveMeas hWaveInt hParseval hDiagInt hDiagMeas hWardCont ρ hρ hSupport
    (charge : ℂ) hExpectation hq (fun z _ => hCompare z) (temporalKernel_smooth_readout A _) hWardCont

/-- The spectral time-translation generator gives the unit-energy
limit for the same prepared Ward packets, yielding the rank-two
helicity bound for the stress-tensor time-time component. -/
theorem weinberg_witten_spectral_energy_ward_bound
    {H G : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℤ) (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ)) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (act : G → V3 → V3)
    (hAct : ∀ g x, weinbergWittenMasslessShell (act g x) = Λ g *ᵥ weinbergWittenMasslessShell x)
    (χ : G → V3 → ℂ) (hχ : ∀ g x, χ g x ≠ 0)
    (hPolar : ∀ (E : ℝ), 0 < E → ∀ θ,
      χ (R θ) (weinbergWittenSpatialChart (weinbergWittenAxialMomentum E)) = axialRotationPhase m (θ / 2) ∧
      χ (R θ) (act F (weinbergWittenSpatialChart (weinbergWittenAxialMomentum E))) =
        axialRotationPhase m (-θ / 2))
    (A : V3 × V3 → MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => P) ℂ)
    (hRegular : ∀ g w (z : V3 × V3),
      weinbergWittenMinkowskiSquare (weinbergWittenMasslessShell z.2 - weinbergWittenMasslessShell z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ act χ A g w) z)
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests volume
      {z : V3 × V3 | weinbergWittenMinkowskiSquare (weinbergWittenMasslessShell z.2 - weinbergWittenMasslessShell z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g w))
    (vacuum : H) (create : ℕ → H →L[ℂ] H) (J : V3 → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H)
    (hComm : ∀ n, Integrable (fun x => J x (create n vacuum) - create n (J x vacuum)))
    (hWard : ∀ n, (∫ x, J x (create n vacuum) - create n (J x vacuum)) =
      Gen (create n vacuum) - create n (Gen vacuum))
    (hInt : ∀ n, ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create n vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hWeakVacuum : ∀ n, Tendsto (fun R : ℝ => ⟪create n vacuum,
      create n (∫ x, Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum)⟫_ℂ) atTop (𝓝 0))
    (T : Multiplicative V3 →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hTranslationCov : ∀ n x, T (Multiplicative.ofAdd x) (J x (create n vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum)))
    (wave : H → V3 → ℂ) (translated : ℕ → V3 → V3 → ℂ)
    (hWave : ∀ n, ∀ x : V3, ∀ᵐ p ∂(volume : Measure V3), translated n x p =
      wignerTranslationPhase (fun x p : V3 => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave (create n vacuum) p)
    (hOrigin : ∀ n x, ⟪T (Multiplicative.ofAdd x) (create n vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum))⟫_ℂ =
      ∫ p : V3, ∫ p' : V3,
        weinbergWittenRegularPacketKernel (weinbergWittenTemporalKernel A) (translated n x) p' p)
    (hKernelInt : ∀ n, Integrable (fun z : V3 × V3 => weinbergWittenRegularPacketKernel
      (weinbergWittenTemporalKernel A) (wave (create n vacuum)) (z.1 + z.2) z.2) (volume.prod volume))
    (hKernelCont : ∀ n, ContinuousAt (fun w : V3 => ∫ p : V3,
      weinbergWittenRegularPacketKernel (weinbergWittenTemporalKernel A) (wave (create n vacuum)) (w + p) p) 0)
    (hPacketNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (wave (create n vacuum)))
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel
      (weinbergWittenTemporalKernel A) (wave (create n vacuum)) p p))
    (hDiagMeas : Measurable (fun p : P =>
      weinbergWittenTemporalKernel A (weinbergWittenSpatialChart p) (weinbergWittenSpatialChart p)))
    (hWardCont : let x := weinbergWittenSpatialChart (weinbergWittenTransverseMomentum 0 1)
      ContinuousAt (fun z : V3 × V3 => weinbergWittenTemporalKernel A z.2 z.1) (x, x))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V3), wave (create n vacuum) p ≠ 0 →
      dist (weinbergWittenMasslessShell p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (S : Multiplicative ℝ →* (H →ₗ[ℂ] H))
    (hInvariant : ∀ τ : ℝ, S (Multiplicative.ofAdd τ) vacuum = vacuum)
    (hVacuumDerivative : HasDerivAt (fun τ : ℝ => S (Multiplicative.ofAdd τ) vacuum)
      ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • Gen vacuum) 0)
    (hEnergyWave : ∀ (τ : ℝ) (u : H) (p : V3),
      wave (S (Multiplicative.ofAdd τ) u) p =
        wignerTranslationPhase (fun t k => 2 * Real.pi * (t * ‖k‖)) τ p * wave u p)
    (hInner : ∀ n, ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ =
      ∫ p, star (wave (create n vacuum) p) * wave (Gen (create n vacuum)) p)
    (hSelf : ∀ n, ⟪create n vacuum, create n vacuum⟫_ℂ =
      ∫ p, star (wave (create n vacuum) p) * wave (create n vacuum) p)
    (hLp : ∀ n, MemLp (wave (create n vacuum)) 2 volume)
    (hGenLp : ∀ n, MemLp (wave (Gen (create n vacuum))) 2 volume)
    (hPacketDerivative : ∀ n, ∀ᵐ p ∂(volume : Measure V3), HasDerivAt
      (fun τ : ℝ => wave (S (Multiplicative.ofAdd (τ • (1 : ℝ))) (create n vacuum)) p)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I * wave (Gen (create n vacuum)) p) 0) :
    (let x := weinbergWittenSpatialChart (weinbergWittenTransverseMomentum 0 1)
     A (x, x) (fun _ => axialCircularVector 0) = (1 : ℂ)) ∧
    (∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => A (weinbergWittenSpatialChart (weinbergWittenTransverseMomentum (E n) (v n)),
        weinbergWittenSpatialChart (weinbergWittenTransverseMomentum (-E n) (v n)))
          (fun _ => axialCircularVector 0)) atTop (𝓝 (1 : ℂ))) ∧ |m| ≤ 2 := by
  let B : ℝ →ₗ[ℝ] (V3 → ℝ) :=
    { toFun := fun τ p => τ * ‖p‖
      map_add' := by intro x y; funext p; exact add_mul x y ‖p‖
      map_smul' := by intro c x; funext p; simp [smul_eq_mul, mul_assoc] }
  have hEnergy (τ : ℝ) (u : H) (p : V3) :
      wave (S (Multiplicative.ofAdd τ) u) p =
        wignerTranslationPhase (fun t k => 2 * Real.pi * B t k) τ p * wave u p :=
    hEnergyWave τ u p
  have hPair (p : V3) : B 1 p = (weinbergWittenMasslessShell p 0).re := by
    simp [B, weinbergWittenMasslessShell]
  have hSpec (n : ℕ) := weinberg_witten_translation_expectation_spectral_average volume
    S B wave hEnergy Gen 1 (create n vacuum) (hInner n) (hSelf n) (hLp n) (hGenLp n)
    (hPacketDerivative n)
  have hWaveInt (n : ℕ) : Integrable (fun p => ‖wave (create n vacuum) p‖ ^ 2) :=
    (hLp n).integrable_norm_pow (p := 2) (by decide)
  have hParseval (n : ℕ) : (∫ p, ‖wave (create n vacuum) p‖ ^ 2) = ‖create n vacuum‖ ^ 2 :=
    (hSpec n).2.2
  have hExpectation := weinberg_witten_localized_translation_expectation volume S B wave hEnergy
    Gen 1 (fun n => create n vacuum) hPacketNorm hInner hSelf hLp hGenLp hWaveMeas
    hPacketDerivative (weinbergWittenTransverseMomentum 0 1) weinbergWittenMasslessShell
    masslessShell_continuous.measurable 0 hPair ρ hρ hSupport
  have hEnergyLimit : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ)
      atTop (𝓝 (1 : ℂ)) := by
    simpa [weinbergWittenTransverseMomentum] using hExpectation
  have hVacuum : Gen vacuum = 0 := by
    rw [show (fun τ : ℝ => S (Multiplicative.ofAdd τ) vacuum) = fun _ => vacuum from
      funext hInvariant] at hVacuumDerivative
    have hZero := hVacuumDerivative.unique (hasDerivAt_const (0 : ℝ) vacuum)
    have hc : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    exact smul_right_injective H hc (by simpa using hZero)
  have hCompare (z : V3 × V3) :
      ContinuousAt (fun z => weinbergWittenTemporalKernel A z.2 z.1 -
        A z (fun _ => axialCircularVector 0)) z := by
    simpa [weinbergWittenTemporalKernel] using
      (continuousAt_const : ContinuousAt (fun _ : V3 × V3 => (0 : ℂ)) z)
  exact weinberg_witten_spectral_rank_bound_of_weak_ward m Λ R F hR hRInv hFlip hBoost
    weinbergWittenMasslessShell weinbergWittenSpatialChart masslessShell_continuous
    spatialChart_leftInverse spatialChart_continuous.continuousAt masslessShell_rest
    act hAct χ hχ hPolar A hRegular hSmeared (fun _ => 0) vacuum create J Gen hVacuum
    hComm hWard hInt hWeakVacuum T hU hTranslationCov (fun n => wave (create n vacuum))
    translated hWave (weinbergWittenTemporalKernel A) hOrigin hKernelInt hKernelCont hPacketNorm
    hWaveMeas hWaveInt hParseval hDiagInt hDiagMeas hWardCont ρ hρ hSupport
    1 hEnergyLimit one_ne_zero (fun z _ => hCompare z) (temporalKernel_smooth_readout A _) hWardCont

end Coelestis.QuantumFieldTheory
