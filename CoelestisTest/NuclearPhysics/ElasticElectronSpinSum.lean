import Coelestis.NuclearPhysics.ElasticElectronSpinSum

/-!
# NP-21 · Tests of the elastic lepton spin sum

At a right-angle elastic scattering with `M = E = 2`, `E′ = 1`, and `s = 1/2`,
the spin-zero target current is `J = p + p′`. Its polarization-averaged lepton
numerator is `64`. The test supplies both positive energies and null-shell witnesses
and checks this value for a pair of complete normalized spin bases at the lab momenta.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics Coelestis.ParticlePhysics
open scoped Lorentz.Vector

example :
    let k := labBeamMomentum 2
    let k' := labScatteredMomentum (1 / 2) 1
    let p := labTargetMomentum 2
    let J := p + (k + p - k')
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair k U ∧ PartonMasslessSpinPair k' V ∧
        elasticLeptonSpinAverage U V J J = 64 := by
  intro k k' p J
  obtain ⟨hk, hk', hp, hkp, hk'p, hkk'⟩ :=
    lab_four_momenta_invariants 2 2 (1 / 2) 1 (by norm_num) (by norm_num)
  have hRecoil : ⟪k + p - k', k + p - k'⟫ₘ = (2 : ℝ) ^ 2 :=
    (lab_recoil_on_shell_iff 2 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (by norm_num)
  obtain ⟨U, hU⟩ := parton_massless_spin_pair_exists k hk (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨V, hV⟩ := parton_massless_spin_pair_exists k' hk' (show (0 : ℝ) < 1 by norm_num)
  refine ⟨U, V, hU, hV, ?_⟩
  rw [elastic_lepton_spin_average_eq_trace k k' J J U V hU hV]
  change elasticLeptonTrace k k' (p + (k + p - k')) (p + (k + p - k')) = 64
  rw [elastic_charge_numerator_of_trace k k' p 2 2 1 hk hk' hp hRecoil hkp hk'p, hkk']
  norm_num [elasticChargeNumerator]

/-- Joint witness at right angles for the Mott cross-section theorem. -/
example := mott_spin_zero_cross_section_of_spin_sum 1 2 2 (1 / 2) 1 (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)
