import CoelestisStatements.QuantumFieldTheory.WeinbergWittenMasslessJacobianParent
import CoelestisStatements.QuantumFieldTheory.WignerOrbitLpInduction
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# QF-22 · A Borel spin section of the nonzero future cone

A Cayley–Klein rotation with a separate south-pole branch sends the
positive axis to the normalized target direction. Combined with a
longitudinal boost it gives a Borel section of the spin orbit.
The concrete invariant measure then supplies the ambient spectral
action used in the Wigner packet construction.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups MeasureTheory Set
open Filter
open scoped ENNReal InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {k : V3 // k ≠ 0}

/-- There is a Borel spin lift from the unit positive axial momentum
to every nonzero future null momentum. -/
theorem weinberg_witten_massless_borel_section :
    ∃ s : X → Spin, @Measurable X Spin _ (borel Spin) s ∧
      ∀ x : X, weinbergWittenSpinLorentz (s x) *ᵥ weinbergWittenAxialMomentum 1 =
        weinbergWittenMasslessShell x.val := by
  sorry

/-- The concrete shell supplies a section and equivariant action with
the invariant ambient spectral measure and a measurable Wigner cocycle. -/
theorem weinberg_witten_massless_wigner_data :
    ∃ action : MulAction Spin X,
    letI := action
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x),
      weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
      @Measurable X Spin _ (borel Spin) s ∧
      (∀ (g : Spin) (x : X), weinbergWittenMasslessShell (g • x).val =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val) ∧
      (∀ g : Spin, MeasurePreserving (weinbergWittenNonzeroOrbitAct g)
        weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure) ∧
      ∀ g : Spin, @Measurable X (MulAction.stabilizer Spin o) _
        (borel (MulAction.stabilizer Spin o)) (wignerOrbitCocycle o s hs g) := by
  sorry

/-- Continuous little-group characters induce a complex linear isometric
representation on massless spectral packets. On ambient packets restricted
to the nonzero orbit, its action agrees with the physical spectral pullback. -/
theorem weinberg_witten_massless_wigner_lp :
    ∃ action : MulAction Spin X,
    letI := action
    let μ := weinbergWittenMasslessMeasure
    let ν := μ.comap (Subtype.val : X → V3)
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x)
      (hInclusion : MeasurePreserving (Subtype.val : X → V3) ν μ),
      weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
      ∀ (η : MulAction.stabilizer Spin o →* Circle), Continuous η →
        ∃ W : Spin →* (Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν),
          ∀ (g : Spin) (f : Lp ℂ 2 μ),
            ⇑(W g (Lp.compMeasurePreserving Subtype.val hInclusion f)) =ᵐ[ν]
              fun x : X => weinbergWittenSpectralPullback o s hs η g (⇑f) x.val := by
  sorry

set_option maxHeartbeats 1200000 in
/-- On the actual massless spectral chart, the covariant packet rank theorem
requires only the physical character, operator, kernel and punctured limit
inputs. The action, Borel section and invariant chart measure are supplied. -/
theorem weinberg_witten_massless_punctured_rank_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ} (m : ℤ) :
    ∃ action : MulAction Spin X,
    letI := action
    let μ := weinbergWittenMasslessMeasure
    let mom := weinbergWittenMasslessShell
    let coord := weinbergWittenSpatialChart
    ∃ (o : X) (s : X → Spin) (hs : ∀ x, s x • o = x),
      mom o.val = weinbergWittenAxialMomentum 1 ∧
      @Measurable X Spin _ (borel Spin) s ∧
      (∀ (g : Spin) (x : X), mom (g • x).val = weinbergWittenSpinLorentz g *ᵥ mom x.val) ∧
      ∀
        (η : MulAction.stabilizer Spin o →* Circle)
        (hReference : ∀ (θ : ℝ) (k : MulAction.stabilizer Spin o), (k : Spin) = weinbergWittenSpinRotation θ →
          (η k : ℂ) = axialRotationPhase m (θ / 2))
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
