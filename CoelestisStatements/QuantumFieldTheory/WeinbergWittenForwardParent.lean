import CoelestisStatements.QuantumFieldTheory.WeinbergWittenRepresentation
import CoelestisStatements.QuantumFieldTheory.WeinbergWittenPacketRate
import CoelestisStatements.QuantumFieldTheory.WeinbergWittenGaussianCharge
import CoelestisStatements.QuantumFieldTheory.WignerTranslationPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# QF-22 · Physical spacelike approach for the Weinberg–Witten argument

A transverse boost of a back-to-back null pair gives an explicit family of
laboratory pairs approaching the same null momentum through nonzero spacelike
transfers. The state transformation law is projective. Its nonzero
multipliers cancel when extracting the matrix element of a covariant operator.
The forward charge is recovered from a continuous laboratory kernel and a
localized packet charge sum rule.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace FourierTransform ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- A null reference momentum in time, axial, transverse, transverse coordinates. -/
def weinbergWittenAxialMomentum (E : ℝ) : P := ![E, E, 0, 0]

/-- Two spatially separated laboratory momenta with unit time component. -/
def weinbergWittenTransverseMomentum (z v : ℝ) : P := ![1, z, v, 0]

/-- Minkowski square of a real momentum written in complex coordinates. -/
def weinbergWittenMinkowskiSquare (p : P) : ℝ :=
  (p 0).re ^ 2 - (p 1).re ^ 2 - (p 2).re ^ 2 - (p 3).re ^ 2

/-- A transverse boost with rest-energy factor `E` and forward transverse velocity `v`. -/
noncomputable def weinbergWittenTransverseBoost (E v : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(E : ℂ)⁻¹, 0, (E : ℂ)⁻¹ * v, 0;
     0, 1, 0, 0;
     (E : ℂ)⁻¹ * v, 0, (E : ℂ)⁻¹, 0;
     0, 0, 0, 1]

/-- The chosen laboratory component of a covariant operator matrix element. -/
def weinbergWittenForwardComponent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (state : P → H)
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (a : Fin r → Fin 4) (x : P × P) : ℂ :=
  ⟪state x.2, O (fun j => axialCircularVector (a j)) (state x.1)⟫_ℂ

/-- Common transverse boosts approach a forward null momentum through
strictly spacelike transfers, with the boost and both laboratory momenta
given in coordinates. -/
theorem weinberg_witten_punctured_spacelike_path :
    ∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, let p := weinbergWittenTransverseMomentum (E n) (v n)
            let q := weinbergWittenTransverseMomentum (-E n) (v n)
            let B := weinbergWittenTransverseBoost (E n) (v n)
            B *ᵥ weinbergWittenAxialMomentum (E n) = p ∧
            B *ᵥ (axialFlip *ᵥ weinbergWittenAxialMomentum (E n)) = q ∧
            weinbergWittenMinkowskiSquare p = 0 ∧
            weinbergWittenMinkowskiSquare q = 0 ∧
            weinbergWittenMinkowskiSquare (q - p) = -4 * E n ^ 2 ∧
            weinbergWittenMinkowskiSquare (q - p) < 0) ∧
      Tendsto (fun n => (weinbergWittenTransverseMomentum (E n) (v n),
        weinbergWittenTransverseMomentum (-E n) (v n))) atTop
        (𝓝 (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1)) := by
  sorry

/-- The laboratory component of the transported operator tends to the
charge recovered from shrinking momentum packets. Projective state
phases need no limiting value. A nonzero charge bounds doubled helicity
by the tensor rank. -/
theorem weinberg_witten_spacelike_packet_rank_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    (μ : ℕ → Measure P) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, dist x (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (hCont : ContinuousAt (weinbergWittenForwardComponent state O a)
      (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1))
    (hIntegral : ∀ n, Integrable (fun x => weinbergWittenForwardComponent state O a (x, x)) (μ n))
    (Gen : H →ₗ[ℂ] H) (u : H) (q : ℂ)
    (hu : ‖u‖ = 1) (hEigen : Gen u = q • u) (hq : q ≠ 0)
    (hCharge : ∀ n, ∫ x, weinbergWittenForwardComponent state O a (x, x) ∂μ n = q) :
    (∃ E v : ℕ → ℝ, (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => weinbergWittenForwardComponent state O a
        (weinbergWittenTransverseMomentum (E n) (v n), weinbergWittenTransverseMomentum (-E n) (v n)))
        atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  sorry

/-- A spatial cutoff recovers the normalized charge of a state created from
the vacuum when the integrated current commutator implements the conserved
generator. The commutator can be integrable even though the unsmeared
current on the state has no convergent Bochner integral. -/
theorem weinberg_witten_cutoff_charge_of_ward_commutator
    {X H I : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure X) (l : Filter I) [l.IsCountablyGenerated]
    (vacuum : H) (create : H →L[ℂ] H) (J : X → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (q : ℂ)
    (hNorm : ‖create vacuum‖ = 1) (hVacuum : Gen vacuum = 0)
    (hCharge : Gen (create vacuum) = q • create vacuum)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)) ν)
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum) ∂ν) =
      Gen (create vacuum) - create (Gen vacuum))
    (w : I → X → ℂ)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (w i) ν)
    (hBound : ∀ᶠ i in l, ∀ᵐ x ∂ν, ‖w i x‖ ≤ 1)
    (hPoint : ∀ᵐ x ∂ν, Tendsto (fun i => w i x) l (𝓝 1))
    (hIntegrable : ∀ᶠ i in l, Integrable (fun x => w i x • J x (create vacuum)) ν ∧
      Integrable (fun x => w i x • J x vacuum) ν)
    (hVacuumCutoff : Tendsto (fun i => ∫ x, w i x • J x vacuum ∂ν) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J x (create vacuum) ∂ν⟫_ℂ) l (𝓝 q) := by
  sorry

/-- Passing from the two particle momenta to transfer and reference
coordinates identifies the spatially translated current expectation
with the Fourier transform of its transfer marginal. -/
theorem weinberg_witten_translation_kernel_fourier
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (K : V → V → ℂ)
    (hK : Integrable (fun z : V × V => K (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (x : V) :
    (∫ p : V, ∫ p' : V, Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I)
      * K p' p) = 𝓕 (fun w : V => ∫ p : V, K (w + p) p) x := by
  sorry

/-- The ordinary two-momentum kernel after inserting a regular wave packet. -/
def weinbergWittenRegularPacketKernel {V : Type*}
    (K : V → V → ℂ) (f : V → ℂ) (p' p : V) : ℂ :=
  conj (f p') * K p' p * f p

/-- Spatial covariance and the Wigner translation phase derive the
two-momentum translation formula from a kernel of the operator at the
origin. No charge sum rule is used in this derivation. -/
theorem weinberg_witten_current_translation_of_origin_kernel
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (J : V → H →ₗ[ℂ] H)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (wave u) p' p)
    (u : H) (x : V) :
    ⟪u, J x u⟫_ℂ = ∫ p : V, ∫ p' : V,
      Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) *
        (weinbergWittenRegularPacketKernel K (wave u) p' p) := by
  sorry

/-- The Ward commutator of a spatially covariant current with a regular
kernel at the origin fixes the packet kernel's diagonal charge sum rule.
The Gaussian cutoff is removed by the two independent limits in position
and transfer coordinates. -/
theorem weinberg_witten_gaussian_diagonal_charge_of_ward
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (vacuum : H) (create : H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (q : ℂ)
    (hNorm : ‖create vacuum‖ = 1) (hVacuum : Gen vacuum = 0)
    (hCharge : Gen (create vacuum) = q • create vacuum)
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
    (∫ p : V, weinbergWittenRegularPacketKernel K (wave (create vacuum)) p p) = q := by
  sorry

/-- The spatial translation generator is multiplication by the corresponding
momentum component in a regular momentum representation. The generator is
specified by the derivative on its domain, in the (2π) Fourier convention. -/
theorem wigner_translation_generator_spectral_component
    {A Y H : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup H] [Module ℂ H]
    (T : Multiplicative A →* (H →ₗ[ℂ] H)) (B : A →ₗ[ℝ] (Y → ℝ)) (wave : H → Y → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun (x : A) (p : Y) => 2 * Real.pi * B x p) x p * wave u p)
    (Gen : H →ₗ[ℂ] H) (a : A) (p : Y) (u : H)
    (hGenerator : HasDerivAt (fun t : ℝ => wave (T (Multiplicative.ofAdd (t • a)) u) p)
      ((↑(2 * Real.pi) : ℂ) * Complex.I * wave (Gen u) p) 0) :
    wave (Gen u) p = (B a p : ℂ) * wave u p := by
  sorry

end Coelestis.QuantumFieldTheory
