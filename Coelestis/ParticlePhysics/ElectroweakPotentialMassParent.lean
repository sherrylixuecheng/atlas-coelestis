import Coelestis.ParticlePhysics.ElectroweakNeutralMass
import Physlib.Particles.StandardModel.HiggsBoson.Potential

/-!
# PP-09 · Electroweak symmetry breaking at the Higgs potential minimum

For positive Higgs potential parameters `μ²` and `λ`, the minimizing field values form the gauge
orbit of `(0, v/√2)`, where `v = √(μ²/λ)`. The stabilizer of this representative is Physlib's
embedded color and electromagnetic subgroup. At the same constant Higgs field, the gauge part
of the kinetic term gives the tree-level W and Z masses and the photon null mode. The positive
SU(2) coupling fixes the nonnegative Weinberg cosine convention.

The proof applies Physlib's minimum and gauge orbit characterizations, identifies the
representative with the PP-30 vacuum, and substitutes the resulting scale in PP-30's kinetic
form. The calculation uses one Lorentz component of the constant gauge fields with Higgs
hypercharge 1/2. Gauge fixing of spacetime-dependent fields and radiative corrections lie
outside this calculation.

Catalogue ID: PP-09. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix Complex StandardModel

/-- The potential minima have exactly the gauge orbit of the canonical PP-30 vacuum, whose
stabilizer is the embedded color and electromagnetic subgroup. -/
theorem electroweak_potential_vacuum (P : HiggsField.Potential)
    (hMu : 0 < P.μ2) (hLam : 0 < P.𝓵) :
    let a := P.μ2 / (2 * P.𝓵)
    let v := Real.sqrt (P.μ2 / P.𝓵)
    let φ₀ := HiggsField.const (HiggsVec.ofReal a)
    (∀ (φ : HiggsField) (x : SpaceTime),
      IsMinOn (fun (ψ, y) => P.toFun ψ y) Set.univ (φ, x) ↔
        ∃ u : GaugeGroupI, HiggsVec.repGaugeGroupI u (φ₀ x) = φ x) ∧
    (∀ x : SpaceTime, (φ₀ x).ofLp = higgsVacuum v ∧
      HiggsVec.repGaugeGroupI.stabilizer (φ₀ x) = UnbrokenGaugeGroupI.incl.range) := by
  intro a v φ₀
  have ha : 0 < a := by dsimp [a]; positivity
  have hNorm (x : SpaceTime) : ‖φ₀ x‖ ^ 2 = a := by
    simp only [φ₀, HiggsField.const_apply, HiggsVec.ofReal_normSq ha.le]
  constructor
  · intro φ x
    rw [P.isMinOn_iff_field_of_μSq_nonneg_𝓵_pos hLam hMu.le,
      HiggsVec.exists_repGaugeGroupI_eq_iff_norm_eq]
    change ‖φ x‖ ^ 2 = a ↔ ‖φ x‖ = ‖φ₀ x‖
    rw [← hNorm x]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)
  · intro x
    refine ⟨?_, HiggsVec.stabilizer_ofReal ha⟩
    have hAmplitude : Real.sqrt a = v / Real.sqrt 2 := by
      dsimp [a, v]
      have hScale : P.μ2 / (2 * P.𝓵) = (P.μ2 / P.𝓵) / 2 := by
        field_simp [hLam.ne'] <;> ring
      rw [hScale, Real.sqrt_div (div_nonneg hMu.le hLam.le)]
    change ![0, (Real.sqrt a : ℂ)] = higgsVacuum v
    rw [hAmplitude] <;> rfl

/-- At the constant Higgs potential minimum, the gauge kinetic term has charged mass squared
`g² μ²/(4λ)`, photon eigenvalue zero, and Z mass squared `(g² + g'²) μ²/(4λ)`.
The nonnegative masses satisfy `m_W = m_Z cos θ_W`. -/
theorem electroweak_masses_from_higgs_potential (P : HiggsField.Potential)
    (hMu : 0 < P.μ2) (hLam : 0 < P.𝓵) {g gp : ℝ} (hg : 0 < g) :
    let v := Real.sqrt (P.μ2 / P.𝓵)
    let φ₀ := HiggsField.const (HiggsVec.ofReal (P.μ2 / (2 * P.𝓵)))
    let mWsq := P.μ2 * g ^ 2 / (4 * P.𝓵)
    let mZsq := P.μ2 * (g ^ 2 + gp ^ 2) / (4 * P.𝓵)
    (∀ (x : SpaceTime) (W1 W2 W3 B : ℝ),
      (∑ k, Complex.normSq
        ((((-I) • higgsGaugeAction g gp W1 W2 W3 B) *ᵥ (φ₀ x).ofLp) k)) =
        1 / 2 * mWsq * (W1 ^ 2 + W2 ^ 2) +
          1 / 2 * (![W3, B] ⬝ᵥ (electroweakNeutralMassSq v g gp *ᵥ ![W3, B]))) ∧
    electroweakNeutralMassSq v g gp *ᵥ ![gp, g] = 0 ∧
    electroweakNeutralMassSq v g gp *ᵥ ![g, -gp] = mZsq • (![g, -gp] : Fin 2 → ℝ) ∧
    Real.sqrt mWsq = Real.sqrt mZsq * (g / Real.sqrt (g ^ 2 + gp ^ 2)) := by
  intro v φ₀ mWsq mZsq
  have hVsq : v ^ 2 = P.μ2 / P.𝓵 := Real.sq_sqrt (by positivity)
  have hW : v ^ 2 * g ^ 2 / 4 = mWsq := by
    rw [hVsq]
    dsimp [mWsq]
    field_simp [hLam.ne'] <;> ring
  have hZ : v ^ 2 * (g ^ 2 + gp ^ 2) / 4 = mZsq := by
    rw [hVsq]
    dsimp [mZsq]
    field_simp [hLam.ne'] <;> ring
  obtain ⟨hKinetic, hPhoton, hNeutral, hSquared⟩ :=
    electroweak_masses_from_higgs_kinetic v (gp := gp) hg
  rw [hW] at hKinetic
  rw [hZ] at hNeutral
  rw [hW, hZ] at hSquared
  refine ⟨?_, hPhoton, hNeutral, ?_⟩
  · intro x W1 W2 W3 B
    rw [((electroweak_potential_vacuum P hMu hLam).2 x).1]
    exact hKinetic W1 W2 W3 B
  · have hWnonneg : 0 ≤ mWsq := by dsimp [mWsq]; positivity
    have hZnonneg : 0 ≤ mZsq := by dsimp [mZsq]; positivity
    have hRhs : 0 ≤ Real.sqrt mZsq * (g / Real.sqrt (g ^ 2 + gp ^ 2)) := by positivity
    apply (sq_eq_sq₀ (Real.sqrt_nonneg mWsq) hRhs).mp
    rw [Real.sq_sqrt hWnonneg, mul_pow, Real.sq_sqrt hZnonneg]
    exact hSquared

end Coelestis.ParticlePhysics
