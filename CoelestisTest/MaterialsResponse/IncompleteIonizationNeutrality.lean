import Coelestis.MaterialsResponse.IncompleteIonizationNeutrality

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-! Known answers for the occupation laws at their reference levels. -/

example : electronDensity 2 0 0 1 = 2 := by
  norm_num [electronDensity]

example : holeDensity 5 0 0 1 = 5 := by
  norm_num [holeDensity]

-- At the donor level with `g_D = 2`, one third of the donors are ionized.
example : ionizedDonorDensity 3 2 0 1 0 = 1 := by
  norm_num [ionizedDonorDensity]

-- At the acceptor level with `g_A = 1`, half of the acceptors are ionized.
example : ionizedAcceptorDensity 4 1 0 1 0 = 2 := by
  norm_num [ionizedAcceptorDensity]

/-! Non-vacuity: a compensated, partially ionized material satisfies every hypothesis. -/

example : ∃! E : ℝ,
    electronDensity 1 1 E (1 / 40) + ionizedAcceptorDensity 2 4 (1 / 20) (1 / 40) E =
      holeDensity 3 0 E (1 / 40) + ionizedDonorDensity 5 2 (19 / 20) (1 / 40) E :=
  charge_neutrality_fermi_level_existsUnique (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! Intrinsic check: equal band densities and no dopants put the level at midgap. -/

private theorem intrinsic_midgap_neutral (Ec Ev : ℝ) :
    electronDensity 1 Ec ((Ec + Ev) / 2) 1 + ionizedAcceptorDensity 0 1 0 1 ((Ec + Ev) / 2) =
      holeDensity 1 Ev ((Ec + Ev) / 2) 1 + ionizedDonorDensity 0 1 0 1 ((Ec + Ev) / 2) := by
  simp only [electronDensity, holeDensity, ionizedAcceptorDensity, ionizedDonorDensity,
    zero_div, add_zero, div_one, one_mul]
  congr 1
  ring

example (Ec Ev E : ℝ)
    (hE : electronDensity 1 Ec E 1 + ionizedAcceptorDensity 0 1 0 1 E =
      holeDensity 1 Ev E 1 + ionizedDonorDensity 0 1 0 1 E) :
    E = (Ec + Ev) / 2 := by
  obtain ⟨E₀, -, huniq⟩ := charge_neutrality_fermi_level_existsUnique (Nc := 1) (Nv := 1)
    (Ec := Ec) (Ev := Ev) (ND := 0) (NA := 0) (ED := 0) (EA := 0) (gD := 1) (gA := 1) (θ := 1)
    one_pos one_pos one_pos le_rfl le_rfl one_pos one_pos
  rw [huniq E hE, huniq _ (intrinsic_midgap_neutral Ec Ev)]

end Coelestis.MaterialsResponse

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.MaterialsResponse

/-! Fermi–Dirac carriers. Non-vacuity: a compensated, partially ionized material with
Fermi–Dirac band carriers satisfies every hypothesis. -/

example : ∃! E : ℝ,
    fermiDiracCarrierDensity 1 (1 / 40) (E - 1) + ionizedAcceptorDensity 2 4 (1 / 20) (1 / 40) E =
      fermiDiracCarrierDensity 3 (1 / 40) (0 - E) + ionizedDonorDensity 5 2 (19 / 20) (1 / 40) E :=
  fermiDirac_charge_neutrality_existsUnique (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! Known answer: a band with zero density of states carries no charge. -/

example (θ η : ℝ) : fermiDiracCarrierDensity 0 θ η = 0 := by
  simp [fermiDiracCarrierDensity]

/-! Known answer: with equal band prefactors and no dopants the neutral Fermi level lies at
midgap, also for degenerate (Fermi–Dirac) statistics. -/

private theorem fermiDirac_intrinsic_midgap_neutral (Ec Ev : ℝ) :
    fermiDiracCarrierDensity 1 1 ((Ec + Ev) / 2 - Ec) +
        ionizedAcceptorDensity 0 1 0 1 ((Ec + Ev) / 2) =
      fermiDiracCarrierDensity 1 1 (Ev - (Ec + Ev) / 2) +
        ionizedDonorDensity 0 1 0 1 ((Ec + Ev) / 2) := by
  simp only [ionizedAcceptorDensity, ionizedDonorDensity, zero_div, add_zero]
  congr 1
  ring

example (Ec Ev E : ℝ)
    (hE : fermiDiracCarrierDensity 1 1 (E - Ec) + ionizedAcceptorDensity 0 1 0 1 E =
      fermiDiracCarrierDensity 1 1 (Ev - E) + ionizedDonorDensity 0 1 0 1 E) :
    E = (Ec + Ev) / 2 := by
  obtain ⟨E₀, -, huniq⟩ := fermiDirac_charge_neutrality_existsUnique (Ac := 1) (Av := 1)
    (Ec := Ec) (Ev := Ev) (ND := 0) (NA := 0) (ED := 0) (EA := 0) (gD := 1) (gA := 1) (θ := 1)
    one_pos one_pos one_pos le_rfl le_rfl one_pos one_pos
  rw [huniq E hE, huniq _ (fermiDirac_intrinsic_midgap_neutral Ec Ev)]

/-- With equal band prefactors and no dopants, the midgap level is neutral. -/
example : fdElectronDensity 1 1 0 1 + ionizedAcceptorDensity 0 1 0 1 0 =
    fdHoleDensity 1 (-1) 0 1 + ionizedDonorDensity 0 1 0 1 0 := by
  norm_num [fdElectronDensity, fdHoleDensity, ionizedAcceptorDensity, ionizedDonorDensity]

example : ∃! E : ℝ, fdElectronDensity 1 1 E 1 + ionizedAcceptorDensity 0 1 0 1 E =
    fdHoleDensity 1 (-1) E 1 + ionizedDonorDensity 0 1 0 1 E :=
  fd_charge_neutrality_fermi_level_existsUnique one_pos one_pos one_pos le_rfl le_rfl
    one_pos one_pos

end Coelestis.MaterialsResponse
