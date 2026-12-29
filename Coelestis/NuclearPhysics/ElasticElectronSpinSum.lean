import Coelestis.NuclearPhysics.ElasticElectronLabKinematics
import Coelestis.ParticlePhysics.PartonSpinCompletenessParent

/-!
# NP-21 · Physical lepton spin sum for elastic laboratory scattering

For massless leptons of positive energy, PP-22 supplies the two normalized free Dirac
spinors in the Physlib chiral basis. Contract the vector current with real Lorentz vectors
`X, Y`, average over the two incoming spins and sum over the outgoing spins. The complex
current product is the Dirac trace used as the input of NP-21.4 and NP-21.15. In the
laboratory kinematics it supplies the spin-zero Born numerator from actual spinors.

The proof uses the Hermiticity of `γ⁰ X̸` for real `X`, cyclicity of the trace for rectangular
matrices, and the existing completeness identity at both momenta. The laboratory limit
uses the existing radial phase-space calculation with its incident flux and charge form
factor. The full invariant-to-radial measure reduction, derivation of the charge form
factor and spin-half target tensor, and radiative corrections are outside this module.

Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Filter Coelestis.ParticlePhysics
open scoped Lorentz.Vector Matrix Topology

namespace Coelestis.NuclearPhysics

/-- Contracted lepton-current matrix, with the outgoing spin indexing rows and the incoming
spin indexing columns: `J(X)ₜₛ = ū(k′,t) X̸ u(k,s)`. -/
noncomputable def elasticLeptonSpinCurrent (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (X : Lorentz.Vector) : Matrix (Fin 2) (Fin 2) ℂ :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  Vᴴ * (G * partonSlash X) * U

/-- Sum over outgoing spins and average over incoming spins in the product
`J(X)ₜₛ conj(J(Y)ₜₛ)`. -/
noncomputable def elasticLeptonSpinAverage (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (X Y : Lorentz.Vector) : ℂ :=
  (1 / 2 : ℂ) * ∑ s, ∑ t, elasticLeptonSpinCurrent U V X t s *
    star (elasticLeptonSpinCurrent U V Y t s)

private noncomputable abbrev elasticGammaComponent (μ : Fin 1 ⊕ Fin 3) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis (gamma μ)

set_option maxHeartbeats 1000000 in
/-- For a real Lorentz vector, the Dirac adjoint makes its slashed current Hermitian. -/
theorem elastic_current_dirac_adjoint (X : Lorentz.Vector) :
    let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
    (G * partonSlash X)ᴴ = G * partonSlash X := by
  change (elasticGammaComponent (Sum.inl 0) * partonSlash X)ᴴ = _
  have hComponent (μ : Fin 1 ⊕ Fin 3) :
      (elasticGammaComponent (Sum.inl 0) * elasticGammaComponent μ)ᴴ =
        elasticGammaComponent (Sum.inl 0) * elasticGammaComponent μ := by
    simp only [elasticGammaComponent, gamma_toMatrix]
    fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_two, Matrix.cons_val_three]
  have hSlash : partonSlash X = ∑ μ, (minkowskiMatrix μ μ * X μ) • elasticGammaComponent μ := by
    unfold partonSlash
    rw [gammaMatrix_eq_sum, map_sum]
    apply Finset.sum_congr rfl
    intro μ _
    exact (LinearMap.toMatrix chiralBasis chiralBasis).toLinearMap.map_smul_of_tower _ _
  rw [hSlash, Finset.mul_sum, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial, hComponent]

private theorem elastic_spin_product_trace
    (G A B P Q : Matrix (Fin 4) (Fin 4) ℂ) (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (hB : (G * B)ᴴ = G * B) (hU : U * Uᴴ * G = P) (hV : V * Vᴴ * G = Q) :
    (∑ s, ∑ t, (Vᴴ * (G * A) * U) t s * star ((Vᴴ * (G * B) * U) t s)) =
      Matrix.trace (Q * A * P * B) := by
  let JX := Vᴴ * (G * A) * U
  let JY := Vᴴ * (G * B) * U
  change (∑ s, ∑ t, JX t s * star (JY t s)) = _
  have hAdj : JYᴴ = Uᴴ * (G * B) * V := by
    dsimp only [JY]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hGram : (∑ s, ∑ t, JX t s * star (JY t s)) = (JYᴴ * JX).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [hGram, hAdj]
  calc
    _ = ((Uᴴ * (G * B)) * (V * Vᴴ * (G * A) * U)).trace := by
      simp only [JX, Matrix.mul_assoc]
    _ = ((V * Vᴴ * (G * A) * U) * (Uᴴ * (G * B))).trace := Matrix.trace_mul_comm _ _
    _ = ((V * Vᴴ * G) * A * ((U * Uᴴ * G) * B)).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU, hV]
      simp only [Matrix.mul_assoc]

/-- The unpolarized lepton current product equals the trace contracted with real `X, Y`
for every choice of normalized complete spin pairs at the two momenta. -/
theorem elastic_lepton_spin_average_eq_trace (k k' X Y : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (hU : PartonMasslessSpinPair k U)
    (hV : PartonMasslessSpinPair k' V) :
    elasticLeptonSpinAverage U V X Y = elasticLeptonTrace k k' X Y := by
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  have hAdj : (G * partonSlash Y)ᴴ = G * partonSlash Y := elastic_current_dirac_adjoint Y
  have hSumU : U * Uᴴ * G = partonSlash k := hU.2.2
  have hSumV : V * Vᴴ * G = partonSlash k' := hV.2.2
  unfold elasticLeptonSpinAverage elasticLeptonSpinCurrent elasticLeptonTrace
  exact congrArg ((1 / 2 : ℂ) * ·)
    (elastic_spin_product_trace G (partonSlash X) (partonSlash Y) (partonSlash k)
      (partonSlash k') U V hAdj hSumU hSumV)

/-- At the on-shell laboratory momenta there are normalized incoming and outgoing spinors
whose averaged current product supplies the spin-zero Mott limit in the radial phase-space
model, including the backward endpoint `s = 1`. -/
theorem mott_spin_zero_cross_section_of_spin_sum (α M E s formSq : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let E' := E / (1 + 2 * E * s / M)
    let k := labBeamMomentum E
    let k' := labScatteredMomentum s E'
    let p := labTargetMomentum M
    let J := p + (k + p - k')
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair k U ∧ PartonMasslessSpinPair k' V ∧
        Tendsto (fun ε => (4 * Real.pi * α) ^ 2 / (2 * ⟪k, k'⟫ₘ) ^ 2 *
            (formSq * (elasticLeptonSpinAverage U V J J).re) /
              (4 * M * E) * labPhaseSpaceBox M E s ε) (𝓝[>] 0)
          (𝓝 (α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E) * (1 - s) * formSq)) := by
  intro E' k k' p J
  have hInv := lab_four_momenta_invariants M E s E' hs0.le hs1
  have hE' : 0 < E' := by dsimp [E']; positivity
  obtain ⟨U, hU⟩ := parton_massless_spin_pair_exists k hInv.1
    (show 0 < k (Sum.inl 0) from hE)
  obtain ⟨V, hV⟩ := parton_massless_spin_pair_exists k' hInv.2.1
    (show 0 < k' (Sum.inl 0) from hE')
  refine ⟨U, V, hU, hV, ?_⟩
  simp only [elastic_lepton_spin_average_eq_trace k k' J J U V hU hV]
  exact mott_spin_zero_cross_section_of_lab_kinematics α M E s formSq hM hE hs0 hs1

end Coelestis.NuclearPhysics
