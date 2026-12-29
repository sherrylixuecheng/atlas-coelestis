import Coelestis.QuantumFieldTheory.WeinbergWittenSpinCoverParent
import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# QF-22 · The Wigner packet rank bound for the actual spin group

The four-vector action is the Physlib spin projection in Atlas
coordinates. The explicit longitudinal and transverse boosts, axial
rotation, and flip supply the group and matrix inputs of the punctured
Wigner-packet bound. Spacelike preservation follows from the Lorentz
Minkowski form. The nonzero orbit, one reference character and the
operator's packet representation remain the physical setting.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)

private def atlasRealVector (p : P) : Lorentz.Vector 3 :=
  ⟨fun i => (p (weinbergWittenSpinIndices.symm i)).re⟩

private theorem atlasSquare_eq_product (p : P) :
    weinbergWittenMinkowskiSquare p =
      Lorentz.Vector.minkowskiProduct (atlasRealVector p) (atlasRealVector p) := by
  rw [Lorentz.Vector.minkowskiProduct_toCoord]
  simp [weinbergWittenMinkowskiSquare, atlasRealVector, weinbergWittenSpinIndices, Fin.sum_univ_succ]
  ring

private theorem atlasRealVector_spin (M : Spin) (p : P) :
    atlasRealVector (weinbergWittenSpinLorentz M *ᵥ p) =
      Lorentz.SL2C.toLorentzGroup M • atlasRealVector p := by
  let L := Lorentz.SL2C.toLorentzGroup M
  let i := weinbergWittenSpinIndices
  have hMul : weinbergWittenSpinLorentz M *ᵥ p =
      (LorentzGroup.toComplex L *ᵥ (p ∘ i.symm)) ∘ i :=
    Matrix.submatrix_mulVec_equiv (LorentzGroup.toComplex L) p i i
  rw [Lorentz.Vector.smul_eq_mulVec]
  apply Lorentz.Vector.ext_of_apply
  intro j
  change ((weinbergWittenSpinLorentz M *ᵥ p) (i.symm j)).re =
    (L.1 *ᵥ fun k => (p (i.symm k)).re) j
  rw [hMul]
  simp [Function.comp_apply, Matrix.mulVec, dotProduct, LorentzGroup.toComplex,
    Complex.re_sum, Complex.mul_re]

private theorem spin_preserves_atlasSquare (M : Spin) (p : P) :
    weinbergWittenMinkowskiSquare (weinbergWittenSpinLorentz M *ᵥ p) =
      weinbergWittenMinkowskiSquare p := by
  simp only [atlasSquare_eq_product, atlasRealVector_spin, Lorentz.Vector.minkowskiProduct_invariant]

/-- The punctured spectral rank bound for the physical spin cover.
The rotation, boost and flip compatibility conditions are supplied by
the explicit spin lifts. -/
theorem weinberg_witten_punctured_rank_bound_of_spin_packets
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MulAction Spin {x : V // x ≠ 0}] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (m : ℤ)
    (mom : V → P) (coord : P → V)
    (hMom : Continuous mom) (hCoord : Function.LeftInverse coord mom)
    (hCoordCont : ContinuousAt coord (weinbergWittenTransverseMomentum 0 1))
    (hRest : ∀ E : ℝ, 0 < E → mom (coord (weinbergWittenAxialMomentum E)) =
      weinbergWittenAxialMomentum E)
    (hOrigin : mom 0 = 0)
    (hOrbit : ∀ (g : Spin) (x : {x : V // x ≠ 0}), mom (g • x).val = weinbergWittenSpinLorentz g *ᵥ mom x.val)
    (o : {x : V // x ≠ 0}) (hBase : mom o.val = weinbergWittenAxialMomentum 1)
    (s : {x : V // x ≠ 0} → Spin) (hs : ∀ x, s x • o = x)
    (η : MulAction.stabilizer Spin o →* Circle)
    (hReference : ∀ (θ : ℝ) (k : MulAction.stabilizer Spin o), (k : Spin) = weinbergWittenSpinRotation θ →
      (η k : ℂ) = axialRotationPhase m (θ / 2))
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (hRegular : ∀ g w (z : V × V), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect weinbergWittenSpinLorentz weinbergWittenNonzeroOrbitAct
        (weinbergWittenOrbitMultiplier o s hs η) A g w) z)
    (hMeasure : ∀ g : Spin, MeasurePreserving (weinbergWittenNonzeroOrbitAct g) μ μ)
    (U : Spin →* (H →ₗ[ℂ] H))
    (hU : ∀ g u v, ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (packet : (V → ℂ) → H)
    (hPacket : ∀ (g : Spin) (φ : V → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      packet (weinbergWittenSpectralPullback o s hs η g (fun x => φ x)) =
        U g (packet (fun x => φ x)))
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (hOp : ∀ (g : Spin) (w : Fin r → P) (φ : V → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ →
      O w (U g (packet (fun x => φ x))) =
        U g (O (fun j => weinbergWittenSpinLorentz (g⁻¹) *ᵥ w j) (packet (fun x => φ x))))
    (hRead : ∀ (g : Spin) (w : Fin r → P) (φ ψ : V → ℝ),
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
  have hAct (g : Spin) (x : V) :
      mom (weinbergWittenNonzeroOrbitAct g x) = weinbergWittenSpinLorentz g *ᵥ mom x := by
    by_cases hx : x ≠ 0
    · simpa [weinbergWittenNonzeroOrbitAct, hx] using hOrbit g (⟨x, hx⟩ : {x : V // x ≠ 0})
    · have hz : x = 0 := by simpa using hx
      simp [weinbergWittenNonzeroOrbitAct, hz, hOrigin]
  have hSpacelike (g : Spin) (z : V × V)
      (hz : weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0) :
      weinbergWittenMinkowskiSquare
        (mom (weinbergWittenNonzeroOrbitAct g z.2) - mom (weinbergWittenNonzeroOrbitAct g z.1)) < 0 := by
    rw [hAct, hAct, ← Matrix.mulVec_sub, spin_preserves_atlasSquare]
    exact hz
  exact weinberg_witten_punctured_rank_bound_of_covariant_wigner_packets μ m
    weinbergWittenSpinLorentz weinbergWittenSpinRotation weinbergWittenSpinFlip
    (fun θ => (weinberg_witten_spin_rotation_realizes_axial θ).1)
    (fun θ => (weinberg_witten_spin_rotation_realizes_axial θ).2)
    (weinberg_witten_spin_flip_conjugates_axial 0).1
    weinberg_witten_spin_lift_transverse_boost
    mom coord hMom hCoord hCoordCont hRest hOrigin hOrbit hSpacelike o hBase s hs η
    hReference weinbergWittenSpinLongitudinal
    (fun E hE => (weinberg_witten_spin_longitudinal_transports_axis E 0 hE).1)
    (fun E hE θ => (weinberg_witten_spin_longitudinal_transports_axis E θ hE).2)
    (fun θ => (weinberg_witten_spin_flip_conjugates_axial θ).2)
    A hRegular hMeasure U hU packet hPacket O hOp hRead a q hq hPunctured

end Coelestis.QuantumFieldTheory
