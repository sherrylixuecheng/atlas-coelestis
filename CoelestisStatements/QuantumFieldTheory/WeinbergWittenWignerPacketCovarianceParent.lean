import CoelestisStatements.QuantumFieldTheory.WeinbergWittenWignerHelicityParent

/-!
# QF-22 · Smearing operator covariance in the Wigner realization

A fiber-character Wigner pullback acts on spectral packet profiles.
On a measure-preserving orbit chart, changing variables in the two
transformed profiles yields the transported kernel and its two
multipliers. Covariance of one physical operator on the same packet
vectors gives the other side of the weak kernel identity.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- The Wigner pullback at an outgoing spectral coordinate. -/
noncomputable def weinbergWittenSpectralPullback {G V : Type*} [Group G] [Zero V]
    [MulAction G {x : V // x ≠ 0}] (o : {x : V // x ≠ 0})
    (s : {x : V // x ≠ 0} → G) (hs : ∀ x, s x • o = x)
    (η : MulAction.stabilizer G o →* Circle) (g : G) (f : V → ℂ) (x : V) : ℂ :=
  let y := weinbergWittenNonzeroOrbitAct g⁻¹ x
  weinbergWittenOrbitMultiplier o s hs η g y * f y

/-- The scalar regular spectral kernel weighted by a ket and a bra
wave function. The bra factor is conjugated. -/
def weinbergWittenSpectralPairing {V : Type*} {r : ℕ}
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (w : Fin r → P) (f h : V → ℂ) (z : V × V) : ℂ :=
  conj (h z.2) * f z.1 * A z w

/-- An operator transforming covariantly on Wigner-smeared packets
induces the weak covariance identity for their common regular kernel. -/
theorem weinberg_witten_weak_covariance_of_wigner_packets
    {V G H : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [MulAction G {x : V // x ≠ 0}]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (μ : Measure V) [SFinite μ] (D : Set (V × V))
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ)
    (o : {x : V // x ≠ 0}) (s : {x : V // x ≠ 0} → G) (hs : ∀ x, s x • o = x)
    (η : MulAction.stabilizer G o →* Circle)
    (hMeasure : ∀ g : G, MeasurePreserving (weinbergWittenNonzeroOrbitAct g) μ μ)
    (U : G →* (H →ₗ[ℂ] H))
    (hU : ∀ g u v, ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (packet : (V → ℂ) → H)
    (hPacket : ∀ (g : G) (φ : V → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      packet (weinbergWittenSpectralPullback o s hs η g (fun x => φ x)) =
        U g (packet (fun x => φ x)))
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (hOp : ∀ (g : G) (w : Fin r → P) (φ : V → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      O w (U g (packet (fun x => φ x))) =
        U g (O (fun j => Λ (g⁻¹) *ᵥ w j) (packet (fun x => φ x))))
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (hRead : ∀ (g : G) (w : Fin r → P) (φ ψ : V → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport φ → HasCompactSupport ψ → tsupport φ ×ˢ tsupport ψ ⊆ D →
      let f := weinbergWittenSpectralPullback o s hs η g (fun x => φ x)
      let h := weinbergWittenSpectralPullback o s hs η g (fun x => ψ x)
      Integrable (weinbergWittenSpectralPairing A w f h) (μ.prod μ) ∧
        (∫ z, weinbergWittenSpectralPairing A w f h z ∂μ.prod μ) =
          ⟪packet h, O w (packet f)⟫_ℂ) :
    ∀ g w, weinbergWittenZeroOnProductTests μ D
      (weinbergWittenSmearedCovarianceDefect Λ weinbergWittenNonzeroOrbitAct
        (weinbergWittenOrbitMultiplier o s hs η) A g w) := by
  sorry

/-- Operator covariance and the kernel representation of Wigner
packets supply weak spectral covariance. The little-group character
and the punctured forward limit then give the tensor-rank bound. -/
theorem weinberg_witten_punctured_rank_bound_of_covariant_wigner_packets
    {V G H : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MulAction G {x : V // x ≠ 0}] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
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
    (hOrigin : mom 0 = 0)
    (hOrbit : ∀ g (x : {x : V // x ≠ 0}), mom (g • x).val = Λ g *ᵥ mom x.val)
    (hSpacelike : ∀ (g : G) (z : V × V),
      weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      weinbergWittenMinkowskiSquare
        (mom (weinbergWittenNonzeroOrbitAct g z.2) - mom (weinbergWittenNonzeroOrbitAct g z.1)) < 0)
    (o : {x : V // x ≠ 0}) (hBase : mom o.val = weinbergWittenAxialMomentum 1)
    (s : {x : V // x ≠ 0} → G) (hs : ∀ x, s x • o = x)
    (η : MulAction.stabilizer G o →* Circle)
    (hReference : ∀ (θ : ℝ) (k : MulAction.stabilizer G o), (k : G) = R θ →
      (η k : ℂ) = axialRotationPhase m (θ / 2))
    (B : ℝ → G)
    (hLongitudinal : ∀ E : ℝ, 0 < E →
      Λ (B E) *ᵥ weinbergWittenAxialMomentum 1 = weinbergWittenAxialMomentum E)
    (hCommute : ∀ E : ℝ, 0 < E → ∀ θ, B E * R θ = R θ * B E)
    (hFlipConj : ∀ θ, F * R θ = R (-θ) * F)
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (hRegular : ∀ g w (z : V × V), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ weinbergWittenNonzeroOrbitAct
        (weinbergWittenOrbitMultiplier o s hs η) A g w) z)
    (hMeasure : ∀ g : G, MeasurePreserving (weinbergWittenNonzeroOrbitAct g) μ μ)
    (U : G →* (H →ₗ[ℂ] H))
    (hU : ∀ g u v, ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (packet : (V → ℂ) → H)
    (hPacket : ∀ (g : G) (φ : V → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      packet (weinbergWittenSpectralPullback o s hs η g (fun x => φ x)) =
        U g (packet (fun x => φ x)))
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (hOp : ∀ (g : G) (w : Fin r → P) (φ : V → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      O w (U g (packet (fun x => φ x))) =
        U g (O (fun j => Λ (g⁻¹) *ᵥ w j) (packet (fun x => φ x))))
    (hRead : ∀ (g : G) (w : Fin r → P) (φ ψ : V → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport φ → HasCompactSupport ψ → tsupport φ ×ˢ tsupport ψ ⊆
        {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0} →
      let f := weinbergWittenSpectralPullback o s hs η g (fun x => φ x)
      let h := weinbergWittenSpectralPullback o s hs η g (fun x => ψ x)
      Integrable (weinbergWittenSpectralPairing A w f h) (μ.prod μ) ∧
        (∫ z, weinbergWittenSpectralPairing A w f h z ∂μ.prod μ) =
          ⟪packet h, O w (packet f)⟫_ℂ)
    (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
    (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
      Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
        (𝓝[{z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
        (𝓝 q)) :
    |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
