import CoelestisStatements.QuantumFieldTheory.WeinbergWittenPuncturedLimitParent
import CoelestisStatements.QuantumFieldTheory.WignerSectionEquivalence

/-!
# QF-22 · Axial phases from one massless little-group character

A stabilizer character is unchanged by the section-dependent conjugacy
in the Wigner cocycle at a transported fixed point. Longitudinal
transports that commute with the axial rotation give the positive-axis
phase, and the flip conjugation gives the negative-axis phase from the
same reference character. The section is defined on the nonzero
orbit. The coordinate origin is only a fixed point used to extend the
ambient chart action and carries no transitivity or little-group input.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- Extend the nonzero chart action by fixing the coordinate origin. -/
noncomputable def weinbergWittenNonzeroOrbitAct {G V : Type*} [Monoid G] [Zero V]
    [MulAction G {x : V // x ≠ 0}] (g : G) (x : V) : V := by
  classical
  exact if hx : x ≠ 0 then (g • (⟨x, hx⟩ : {x : V // x ≠ 0})).val else x

/-- The incoming Wigner multiplier on the nonzero chart, extended
trivially at the extra ambient coordinate origin. -/
noncomputable def weinbergWittenOrbitMultiplier {G V : Type*} [Group G] [Zero V]
    [MulAction G {x : V // x ≠ 0}] (o : {x : V // x ≠ 0})
    (s : {x : V // x ≠ 0} → G) (hs : ∀ x, s x • o = x)
    (η : MulAction.stabilizer G o →* Circle) (g : G) (x : V) : ℂ := by
  classical
  exact if hx : x ≠ 0 then (η (wignerOrbitCocycle o s hs g ⟨x, hx⟩) : ℂ) else 1

/-- The little-group character of a transported stabilizer element
agrees with its reference character for every choice of orbit section. -/
theorem wigner_character_at_transported_fixed_point
    {G X C : Type*} [Group G] [MulAction G X] [CommGroup C]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
    (η : MulAction.stabilizer G o →* C) (b : G) (k : MulAction.stabilizer G o) :
    η (wignerOrbitCocycle o s hs (b * (k : G) * b⁻¹) (b • o)) = η k := by
  sorry

/-- A single reference little-group character and axial transport
give both spectral helicity phases for the punctured rank bound. -/
theorem weinberg_witten_punctured_rank_bound_of_little_group
    {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MulAction G {x : V // x ≠ 0}] {r : ℕ}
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
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests μ
      {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ weinbergWittenNonzeroOrbitAct
        (weinbergWittenOrbitMultiplier o s hs η) A g w))
    (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
    (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
      Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
        (𝓝[{z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
        (𝓝 q)) :
    |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
