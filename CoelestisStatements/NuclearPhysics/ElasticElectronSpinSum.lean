import CoelestisStatements.NuclearPhysics.ElasticElectronLabKinematics
import CoelestisStatements.ParticlePhysics.PartonSpinCompletenessParent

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

/-- For a real Lorentz vector, the Dirac adjoint makes its slashed current Hermitian. -/
theorem elastic_current_dirac_adjoint (X : Lorentz.Vector) :
    let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
    (G * partonSlash X)ᴴ = G * partonSlash X := by
  sorry

/-- The unpolarized lepton current product equals the trace contracted with real `X, Y`
for every choice of normalized complete spin pairs at the two momenta. -/
theorem elastic_lepton_spin_average_eq_trace (k k' X Y : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (hU : PartonMasslessSpinPair k U)
    (hV : PartonMasslessSpinPair k' V) :
    elasticLeptonSpinAverage U V X Y = elasticLeptonTrace k k' X Y := by
  sorry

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
  sorry

end Coelestis.NuclearPhysics
