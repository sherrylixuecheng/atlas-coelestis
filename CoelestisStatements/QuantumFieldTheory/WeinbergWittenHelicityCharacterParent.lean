import CoelestisStatements.QuantumFieldTheory.WeinbergWittenMasslessSectionParent
import CoelestisStatements.QuantumFieldTheory.MasslessSpinLittleGroup

/-!
# QF-22 · Continuous helicity characters of the physical null little group

With the covariant Pauli basis at unit positive axial momentum, the
rank-one projector selects the second spinor coordinate. The physical
little group is lower triangular. Its unit second diagonal entry
raised to the integer twice-helicity yields the continuous character.
The unipotent subgroup acts trivially, and the character has the axial
rotation phase used in the concrete punctured rank theorem.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

local notation "Spin" => SL(2, ℂ)
local notation "P" => (Fin 4 → ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {k : V3 // k ≠ 0}

/-- At the unit positive axial momentum the physical spin stabilizer is
lower triangular, with conjugate unit diagonal entries. -/
theorem weinberg_witten_null_spin_stabilizer_iff (g : Spin) :
    weinbergWittenSpinLorentz g *ᵥ weinbergWittenAxialMomentum 1 =
        weinbergWittenAxialMomentum 1 ↔
      g.val 0 1 = 0 ∧ g.val 1 1 * star (g.val 1 1) = 1 ∧
        g.val 0 0 = star (g.val 1 1) := by
  sorry

/-- The physical helicity character is the integer power of the unit
second diagonal entry. Here the integer is twice helicity. Its value
on a lifted axial rotation is the corresponding half-angle phase. -/
theorem weinberg_witten_massless_helicity_character
    [MulAction Spin X] (o : X)
    (hBase : weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1)
    (hOrbit : ∀ (g : Spin) (x : X), weinbergWittenMasslessShell (g • x).val =
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val) (m : ℤ) :
    ∃ η : MulAction.stabilizer Spin o →* Circle,
      Continuous η ∧
      (∀ k : MulAction.stabilizer Spin o, (η k : ℂ) = (k.val.val 1 1) ^ m) ∧
      (∀ k : MulAction.stabilizer Spin o, k.val.val 1 1 = 1 → η k = 1) ∧
      ∀ (θ : ℝ) (k : MulAction.stabilizer Spin o), k.val = weinbergWittenSpinRotation θ →
        (η k : ℂ) = axialRotationPhase m (θ / 2) := by
  sorry

set_option maxHeartbeats 1600000 in
/-- The concrete finite-helicity Wigner character supplies the axial
input to the physical punctured rank bound. -/
theorem weinberg_witten_massless_helicity_rank_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ} (m : ℤ) :
    ∃ action : MulAction Spin X,
    letI := action
    let μ := weinbergWittenMasslessMeasure
    let mom := weinbergWittenMasslessShell
    let coord := weinbergWittenSpatialChart
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x)
      (η : MulAction.stabilizer Spin o →* Circle),
      mom o.val = weinbergWittenAxialMomentum 1 ∧
      @Measurable X Spin _ (borel Spin) s ∧
      (∀ (g : Spin) (x : X), mom (g • x).val = weinbergWittenSpinLorentz g *ᵥ mom x.val) ∧
      Continuous η ∧
      (∀ k : MulAction.stabilizer Spin o, (η k : ℂ) = (k.val.val 1 1) ^ m) ∧
      ∀
        (A : V3 × V3 → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
        (hRegular : ∀ g w (z : V3 × V3), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
          ContinuousAt (weinbergWittenSmearedCovarianceDefect weinbergWittenSpinLorentz weinbergWittenNonzeroOrbitAct
            (weinbergWittenOrbitMultiplier o s hs η) A g w) z)
        (U : Spin →* (H →ₗ[ℂ] H))
        (hU : ∀ g u v, ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ)
        (packet : (V3 → ℂ) → H)
        (hPacket : ∀ (g : Spin) (φ : V3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          packet (weinbergWittenSpectralPullback o s hs η g (fun x => φ x)) =
            U g (packet (fun x => φ x)))
        (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
        (hOp : ∀ (g : Spin) (w : Fin r → P) (φ : V3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          O w (U g (packet (fun x => φ x))) =
            U g (O (fun j => weinbergWittenSpinLorentz (g⁻¹) *ᵥ w j) (packet (fun x => φ x))))
        (hRead : ∀ (g : Spin) (w : Fin r → P) (φ ψ : V3 → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
          HasCompactSupport φ → HasCompactSupport ψ → tsupport φ ×ˢ tsupport ψ ⊆
            {z : V3 × V3 | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0} →
          let f := weinbergWittenSpectralPullback o s hs η g (fun x => φ x)
          let h := weinbergWittenSpectralPullback o s hs η g (fun x => ψ x)
          Integrable (weinbergWittenSpectralPairing A w f h) (μ.prod μ) ∧
            (∫ z, weinbergWittenSpectralPairing A w f h z ∂μ.prod μ) =
              ⟪packet h, O w (packet f)⟫_ℂ)
        (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
        (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
          Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
            (𝓝[{z : V3 × V3 | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
            (𝓝 q)),
        |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
