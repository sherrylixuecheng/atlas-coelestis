import Mathlib
import Coelestis.MaterialsResponse.MassAction

/-!
# Charge neutrality with band-edge carriers and partially ionized dopants (MR-13)

Setting: a nondegenerate semiconductor at thermal energy `θ = k_B T > 0`. Electrons and holes
follow Boltzmann statistics about their band edges,
`n(E) = N_c exp(-(E_c - E)/θ)` and `p(E) = N_v exp(-(E - E_v)/θ)`, with effective densities of
states `N_c, N_v > 0`; these are `electronDensity` and `holeDensity` of MR-12 (`MassAction`),
imported so that the band carriers are the same definitions as in the mass-action law.
Donors (density `N_D ≥ 0`, level `E_D`, degeneracy factor `g_D > 0`) and
acceptors (density `N_A ≥ 0`, level `E_A`, degeneracy factor `g_A > 0`) are ionized according to
the standard occupation laws
`N_D⁺(E) = N_D / (1 + g_D exp((E - E_D)/θ))` and `N_A⁻(E) = N_A / (1 + g_A exp((E_A - E)/θ))`.

Proved: the charge imbalance `n + N_A⁻ - p - N_D⁺` is strictly increasing in the Fermi level, and
the neutrality condition `n + N_A⁻ = p + N_D⁺` has exactly one solution `E_F`. No ordering of the
levels `E_v, E_A, E_D, E_c` and no relation between the parameters is assumed.

Version: Boltzmann (nondegenerate) band carriers with explicit `N_c, N_v`, single donor and single
acceptor level with incomplete ionization. This removes the fully ionized, `N_c = N_v`
restriction of MR-26.

Proof sketch: `n` and `N_A⁻` increase and `p` and `N_D⁺` decrease, with `n` strictly increasing.
Explicit levels far above and below the band edges give a positive and a negative imbalance, using
`exp z ≥ z + 1`; continuity and the intermediate value theorem give a root, and strict
monotonicity makes it unique.

Not covered: Fermi–Dirac (degenerate) band statistics, deriving `n` and `p` from a density of
states, several dopant levels, compensation by deep traps, and explicit formulas for `E_F`.
Catalogue id: MR-13 (remaining gap). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Ionized (empty) donor density for a donor level `ED` with degeneracy factor `gD`. -/
noncomputable def ionizedDonorDensity (ND gD ED θ E : ℝ) : ℝ :=
  ND / (1 + gD * Real.exp ((E - ED) / θ))

/-- Ionized (occupied) acceptor density for an acceptor level `EA` with degeneracy factor `gA`. -/
noncomputable def ionizedAcceptorDensity (NA gA EA θ E : ℝ) : ℝ :=
  NA / (1 + gA * Real.exp ((EA - E) / θ))

/-- The net negative minus positive charge density `n + N_A⁻ - p - N_D⁺` is strictly increasing
in the Fermi level. -/
theorem chargeImbalance_strictMono {Nc Nv Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hNc : 0 < Nc) (hNv : 0 < Nv) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    StrictMono (fun E => electronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E -
      holeDensity Nv Ev E θ - ionizedDonorDensity ND gD ED θ E) := by
  intro x y hxy
  simp only [electronDensity, holeDensity, ionizedDonorDensity, ionizedAcceptorDensity]
  have h1 : Nc * Real.exp (-(Ec - x) / θ) < Nc * Real.exp (-(Ec - y) / θ) :=
    mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right hθ).mpr (by linarith))) hNc
  have h2 : Nv * Real.exp (-(y - Ev) / θ) < Nv * Real.exp (-(x - Ev) / θ) :=
    mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right hθ).mpr (by linarith))) hNv
  have h3 : NA / (1 + gA * Real.exp ((EA - x) / θ)) ≤
      NA / (1 + gA * Real.exp ((EA - y) / θ)) := by
    have he : Real.exp ((EA - y) / θ) ≤ Real.exp ((EA - x) / θ) :=
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hθ).mpr (by linarith))
    have hpos : 0 < 1 + gA * Real.exp ((EA - y) / θ) := by positivity
    exact div_le_div_of_nonneg_left hNA hpos
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hgA.le))
  have h4 : ND / (1 + gD * Real.exp ((y - ED) / θ)) ≤
      ND / (1 + gD * Real.exp ((x - ED) / θ)) := by
    have he : Real.exp ((x - ED) / θ) ≤ Real.exp ((y - ED) / θ) :=
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hθ).mpr (by linarith))
    have hpos : 0 < 1 + gD * Real.exp ((x - ED) / θ) := by positivity
    exact div_le_div_of_nonneg_left hND hpos
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hgD.le))
  linarith

/-- **Charge neutrality fixes a unique Fermi level.** With Boltzmann band carriers and partially
ionized donors and acceptors, exactly one Fermi level satisfies `n + N_A⁻ = p + N_D⁺`. -/
theorem charge_neutrality_fermi_level_existsUnique {Nc Nv Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hNc : 0 < Nc) (hNv : 0 < Nv) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    ∃! E : ℝ, electronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E =
      holeDensity Nv Ev E θ + ionizedDonorDensity ND gD ED θ E := by
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun E => electronDensity Nc Ec E θ +
      ionizedAcceptorDensity NA gA EA θ E - holeDensity Nv Ev E θ -
      ionizedDonorDensity ND gD ED θ E := ⟨_, rfl⟩
  have hfE : ∀ E, f E = electronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E -
      holeDensity Nv Ev E θ - ionizedDonorDensity ND gD ED θ E := by
    intro E
    rw [hfdef]
  have hmono : StrictMono f := by
    rw [hfdef]
    exact chargeImbalance_strictMono hNc hNv hθ hND hNA hgD hgA
  -- A level high above both band edges has a positive imbalance.
  have hhigh : ∀ b, Ev ≤ b → Ec + θ * ((ND + Nv + 1) / Nc) ≤ b → 0 < f b := by
    intro b hb1 hb2
    rw [hfE]
    simp only [electronDensity, holeDensity, ionizedDonorDensity, ionizedAcceptorDensity]
    have hNcY : Nc * ((ND + Nv + 1) / Nc) = ND + Nv + 1 := mul_div_cancel₀ _ hNc.ne'
    generalize (ND + Nv + 1) / Nc = Y at hb2 hNcY
    have hY : Y ≤ -(Ec - b) / θ := by
      rw [le_div_iff₀ hθ]
      linarith [mul_comm θ Y]
    have hn : ND + Nv + 1 + Nc ≤ Nc * Real.exp (-(Ec - b) / θ) := by
      have hexp := Real.add_one_le_exp (-(Ec - b) / θ)
      calc ND + Nv + 1 + Nc = Nc * (Y + 1) := by rw [mul_add, hNcY, mul_one]
        _ ≤ Nc * (-(Ec - b) / θ + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hY le_rfl) hNc.le
        _ ≤ Nc * Real.exp (-(Ec - b) / θ) := mul_le_mul_of_nonneg_left hexp hNc.le
    have hp : Nv * Real.exp (-(b - Ev) / θ) ≤ Nv := by
      have he : Real.exp (-(b - Ev) / θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr ((div_le_iff₀ hθ).mpr (by linarith))
      calc Nv * Real.exp (-(b - Ev) / θ) ≤ Nv * 1 := mul_le_mul_of_nonneg_left he hNv.le
        _ = Nv := mul_one Nv
    have hA : 0 ≤ NA / (1 + gA * Real.exp ((EA - b) / θ)) := by positivity
    have hD : ND / (1 + gD * Real.exp ((b - ED) / θ)) ≤ ND := by
      have hge : 0 ≤ gD * Real.exp ((b - ED) / θ) := by positivity
      exact div_le_self hND (le_add_of_nonneg_right hge)
    linarith
  -- A level far below both band edges has a negative imbalance.
  have hlow : ∀ a, a ≤ Ec → a ≤ Ev - θ * ((NA + Nc + 1) / Nv) → f a < 0 := by
    intro a ha1 ha2
    rw [hfE]
    simp only [electronDensity, holeDensity, ionizedDonorDensity, ionizedAcceptorDensity]
    have hNvZ : Nv * ((NA + Nc + 1) / Nv) = NA + Nc + 1 := mul_div_cancel₀ _ hNv.ne'
    generalize (NA + Nc + 1) / Nv = Z at ha2 hNvZ
    have hZ : Z ≤ -(a - Ev) / θ := by
      rw [le_div_iff₀ hθ]
      linarith [mul_comm θ Z]
    have hp : NA + Nc + 1 + Nv ≤ Nv * Real.exp (-(a - Ev) / θ) := by
      have hexp := Real.add_one_le_exp (-(a - Ev) / θ)
      calc NA + Nc + 1 + Nv = Nv * (Z + 1) := by rw [mul_add, hNvZ, mul_one]
        _ ≤ Nv * (-(a - Ev) / θ + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hZ le_rfl) hNv.le
        _ ≤ Nv * Real.exp (-(a - Ev) / θ) := mul_le_mul_of_nonneg_left hexp hNv.le
    have hn : Nc * Real.exp (-(Ec - a) / θ) ≤ Nc := by
      have he : Real.exp (-(Ec - a) / θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr ((div_le_iff₀ hθ).mpr (by linarith))
      calc Nc * Real.exp (-(Ec - a) / θ) ≤ Nc * 1 := mul_le_mul_of_nonneg_left he hNc.le
        _ = Nc := mul_one Nc
    have hA : NA / (1 + gA * Real.exp ((EA - a) / θ)) ≤ NA := by
      have hge : 0 ≤ gA * Real.exp ((EA - a) / θ) := by positivity
      exact div_le_self hNA (le_add_of_nonneg_right hge)
    have hD : 0 ≤ ND / (1 + gD * Real.exp ((a - ED) / θ)) := by positivity
    linarith
  obtain ⟨a, ha⟩ : ∃ a, f a < 0 := ⟨_, hlow _ (min_le_left _ _) (min_le_right _ _)⟩
  obtain ⟨b, hb⟩ : ∃ b, 0 < f b := ⟨_, hhigh _ (le_max_left _ _) (le_max_right _ _)⟩
  have hab : a ≤ b := (hmono.lt_iff_lt.mp (ha.trans hb)).le
  have hcont : Continuous f := by
    rw [hfdef]
    simp only [electronDensity, holeDensity, ionizedDonorDensity, ionizedAcceptorDensity]
    have h1 : Continuous fun E : ℝ => Nc * Real.exp (-(Ec - E) / θ) := by fun_prop
    have h2 : Continuous fun E : ℝ => Nv * Real.exp (-(E - Ev) / θ) := by fun_prop
    have h3 : Continuous fun E : ℝ => NA / (1 + gA * Real.exp ((EA - E) / θ)) :=
      Continuous.div₀ continuous_const (by fun_prop) (fun E => by positivity)
    have h4 : Continuous fun E : ℝ => ND / (1 + gD * Real.exp ((E - ED) / θ)) :=
      Continuous.div₀ continuous_const (by fun_prop) (fun E => by positivity)
    exact ((h1.add h3).sub h2).sub h4
  have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
  obtain ⟨E, -, hE⟩ := intermediate_value_Icc hab hcont.continuousOn h0
  refine ⟨E, ?_, fun E' hE' => hmono.injective ?_⟩
  · have hfE0 := hfE E
    linarith
  · rw [hE, hfE E']
    linarith

end Coelestis.MaterialsResponse
