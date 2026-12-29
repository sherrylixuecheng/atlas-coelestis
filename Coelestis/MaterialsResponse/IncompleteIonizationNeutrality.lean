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
restriction of MR-25.

Proof sketch: `n` and `N_A⁻` increase and `p` and `N_D⁺` decrease, with `n` strictly increasing.
Explicit levels far above and below the band edges give a positive and a negative imbalance, using
`exp z ≥ z + 1`; continuity and the intermediate value theorem give a root, and strict
monotonicity makes it unique.

Fermi–Dirac (degenerate) band statistics with `n` and `p` derived from a parabolic density of
states are treated in the appended section at the end of this file.
Not covered: several dopant levels, compensation by deep traps, and explicit formulas for `E_F`.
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

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Fermi–Dirac band carriers (MR-13 restore)

Setting: a parabolic band with density of states `A √(ε − E_band)` and Fermi–Dirac occupation at
thermal energy `θ > 0`. `fermiDiracCarrierDensity A θ η = ∫₀^∞ A √x / (1 + exp((x − η)/θ)) dx`
is the carrier density, with `x` the carrier kinetic energy measured from the band edge and `η`
the depth of the Fermi level into the band: `η = E_F − E_c` for electrons (`A = A_c`) and
`η = E_v − E_F` for holes (`A = A_v`). Up to the factor `A θ^{3/2} Γ(3/2)` this is the complete
Fermi–Dirac integral `F_{1/2}(η/θ)`. No Boltzmann (nondegenerate) approximation is made.

Proved: the carrier density is continuous, strictly increasing and unbounded in `η`; the charge
imbalance `n + N_A⁻ − p − N_D⁺` with the dopant laws above is strictly increasing in `E_F`; and
`n + N_A⁻ = p + N_D⁺` has exactly one solution `E_F`.

Proof sketch: the integrand is bounded by `A e^{M/θ} √x e^{−x/θ}` for `η ≤ M`, which is integrable
on `(0, ∞)`; dominated convergence gives continuity, a pointwise strict inequality on `(0, ∞)`
gives strict monotonicity, and the bound `≥ A/2` on `[1, η]` gives unboundedness. The
intermediate value theorem and strict monotonicity then fix the neutral level.
-/

namespace Coelestis.MaterialsResponse

open Filter MeasureTheory

/-- Carrier density of a parabolic band with Fermi–Dirac occupation,
`∫₀^∞ A √x / (1 + exp((x − η)/θ)) dx`, where `x ≥ 0` is the kinetic energy above the band edge and
`η` the depth of the Fermi level into the band. -/
noncomputable def fermiDiracCarrierDensity (A θ η : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), A * Real.sqrt x / (1 + Real.exp ((x - η) / θ))

private lemma fd_integrand_le {A θ η M x : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (hηM : η ≤ M)
    (hx : 0 < x) :
    A * Real.sqrt x / (1 + Real.exp ((x - η) / θ)) ≤
      A * Real.exp (M / θ) * (x ^ (1 / 2 : ℝ) * Real.exp (-(1 / θ) * x ^ (1 : ℝ))) := by
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
  have he : Real.exp ((x - M) / θ) ≤ 1 + Real.exp ((x - η) / θ) := by
    have : Real.exp ((x - M) / θ) ≤ Real.exp ((x - η) / θ) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hθ.le)
    linarith [Real.exp_pos ((x - η) / θ)]
  calc A * Real.sqrt x / (1 + Real.exp ((x - η) / θ))
      ≤ A * Real.sqrt x / Real.exp ((x - M) / θ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) he
    _ = A * Real.exp (M / θ) * (Real.sqrt x * Real.exp (-(1 / θ) * x)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg,
          show -((x - M) / θ) = M / θ + -(1 / θ) * x by ring, Real.exp_add]
        ring

private lemma fd_bound_integrableOn {A θ M : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun x : ℝ =>
      A * Real.exp (M / θ) * (x ^ (1 / 2 : ℝ) * Real.exp (-(1 / θ) * x ^ (1 : ℝ))))
      (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos (by positivity)).const_mul _

private lemma fd_integrand_continuous (A θ η : ℝ) :
    Continuous fun x : ℝ => A * Real.sqrt x / (1 + Real.exp ((x - η) / θ)) :=
  Continuous.div (continuous_const.mul Real.continuous_sqrt)
    (continuous_const.add (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const θ)))
    (fun x => (by positivity : (0 : ℝ) < 1 + Real.exp ((x - η) / θ)).ne')

private lemma fd_integrableOn {A θ η : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) :
    IntegrableOn (fun x => A * Real.sqrt x / (1 + Real.exp ((x - η) / θ))) (Set.Ioi 0) := by
  refine (fd_bound_integrableOn (A := A) (M := η) hθ).mono'
    (fd_integrand_continuous A θ η).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact fd_integrand_le hA hθ le_rfl hx

/-- The Fermi–Dirac carrier density is strictly increasing in the Fermi-level depth `η`. -/
theorem fermiDiracCarrierDensity_strictMono {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    StrictMono (fermiDiracCarrierDensity A θ) := by
  intro η₁ η₂ hη
  unfold fermiDiracCarrierDensity
  rw [← sub_pos, ← integral_sub (fd_integrableOn hA.le hθ) (fd_integrableOn hA.le hθ)]
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < A * Real.sqrt x / (1 + Real.exp ((x - η₂) / θ)) -
      A * Real.sqrt x / (1 + Real.exp ((x - η₁) / θ)) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have he : Real.exp ((x - η₂) / θ) < Real.exp ((x - η₁) / θ) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hθ)
    have hlt := div_lt_div_of_pos_left (by positivity : 0 < A * Real.sqrt x)
      (by positivity : 0 < 1 + Real.exp ((x - η₂) / θ)) (by linarith : 1 + Real.exp ((x - η₂) / θ) <
        1 + Real.exp ((x - η₁) / θ))
    linarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hpos x hx).le)
    ((fd_integrableOn hA.le hθ).sub (fd_integrableOn hA.le hθ))]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi (0 : ℝ)) ?_)
  · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  intro x hx
  exact ⟨(hpos x hx).ne', hx⟩

/-- The Fermi–Dirac carrier density is continuous in the Fermi-level depth `η`. -/
theorem fermiDiracCarrierDensity_continuous {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) :
    Continuous (fermiDiracCarrierDensity A θ) := by
  rw [continuous_iff_continuousAt]
  intro η₀
  unfold fermiDiracCarrierDensity
  refine continuousAt_of_dominated
    (bound := fun x => A * Real.exp ((η₀ + 1) / θ) *
      (x ^ (1 / 2 : ℝ) * Real.exp (-(1 / θ) * x ^ (1 : ℝ)))) ?_ ?_
    (fd_bound_integrableOn hθ) ?_
  · exact Eventually.of_forall fun η => (fd_integrableOn hA hθ).aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds (lt_add_one η₀)] with η hη
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact fd_integrand_le hA hθ (le_of_lt hη) hx
  · refine ae_of_all _ fun x => ?_
    have : Continuous fun η : ℝ => A * Real.sqrt x / (1 + Real.exp ((x - η) / θ)) :=
      Continuous.div continuous_const (continuous_const.add (Real.continuous_exp.comp
        ((continuous_const.sub continuous_id).div_const θ)))
        (fun η => (by positivity : (0 : ℝ) < 1 + Real.exp ((x - η) / θ)).ne')
    exact this.continuousAt

/-- The Fermi–Dirac carrier density grows without bound as the Fermi level enters the band. -/
theorem fermiDiracCarrierDensity_tendsto_atTop {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    Tendsto (fermiDiracCarrierDensity A θ) atTop atTop := by
  have hlow : ∀ η, 1 ≤ η → A / 2 * (η - 1) ≤ fermiDiracCarrierDensity A θ η := by
    intro η hη
    unfold fermiDiracCarrierDensity
    have hsub : Set.Icc 1 η ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le one_pos hx.1
    calc A / 2 * (η - 1) = ∫ _ in Set.Icc 1 η, A / 2 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hη, smul_eq_mul]; ring
      _ ≤ ∫ x in Set.Icc 1 η, A * Real.sqrt x / (1 + Real.exp ((x - η) / θ)) := by
          refine setIntegral_mono_on (continuous_const.integrableOn_Icc)
            ((fd_integrableOn hA.le hθ).mono_set hsub) measurableSet_Icc ?_
          intro x hx
          have he : Real.exp ((x - η) / θ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hθ.le)
          have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx.1
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ ∫ x in Set.Ioi 0, A * Real.sqrt x / (1 + Real.exp ((x - η) / θ)) :=
          setIntegral_mono_set (fd_integrableOn hA.le hθ)
            ((ae_restrict_mem measurableSet_Ioi).mono fun x _ => by positivity)
            (ae_of_all _ hsub)
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 (2 * b / A + 1), fun η hη => ?_⟩
  have h1 : 1 ≤ η := le_trans (le_max_left _ _) hη
  have h2 : 2 * b / A ≤ η - 1 := by linarith [le_trans (le_max_right _ _) hη]
  calc b = A / 2 * (2 * b / A) := by field_simp
    _ ≤ A / 2 * (η - 1) := by gcongr
    _ ≤ _ := hlow η h1

private lemma ionizedAcceptorDensity_monotone {NA gA EA θ : ℝ} (hNA : 0 ≤ NA) (hgA : 0 < gA)
    (hθ : 0 < θ) : Monotone (ionizedAcceptorDensity NA gA EA θ) := by
  intro x y hxy
  unfold ionizedAcceptorDensity
  have he : Real.exp ((EA - y) / θ) ≤ Real.exp ((EA - x) / θ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hθ.le)
  exact div_le_div_of_nonneg_left hNA (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hgA.le))

private lemma ionizedDonorDensity_antitone {ND gD ED θ : ℝ} (hND : 0 ≤ ND) (hgD : 0 < gD)
    (hθ : 0 < θ) : Antitone (ionizedDonorDensity ND gD ED θ) := by
  intro x y hxy
  unfold ionizedDonorDensity
  have he : Real.exp ((x - ED) / θ) ≤ Real.exp ((y - ED) / θ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hθ.le)
  exact div_le_div_of_nonneg_left hND (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hgD.le))

private lemma ionized_continuous (N g L θ : ℝ) (s : ℝ) (hg : 0 < g) :
    Continuous fun E : ℝ => N / (1 + g * Real.exp ((s * E - L) / θ)) :=
  Continuous.div continuous_const (continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (((continuous_const.mul continuous_id).sub continuous_const).div_const θ))))
    (fun E => (by positivity : (0 : ℝ) < 1 + g * Real.exp ((s * E - L) / θ)).ne')

/-- With Fermi–Dirac band carriers the charge imbalance `n + N_A⁻ − p − N_D⁺` is strictly
increasing in the Fermi level. -/
theorem fermiDirac_chargeImbalance_strictMono {Ac Av Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hAc : 0 < Ac) (hAv : 0 < Av) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    StrictMono (fun E => fermiDiracCarrierDensity Ac θ (E - Ec) +
      ionizedAcceptorDensity NA gA EA θ E - fermiDiracCarrierDensity Av θ (Ev - E) -
      ionizedDonorDensity ND gD ED θ E) := by
  intro x y hxy
  have h1 := fermiDiracCarrierDensity_strictMono hAc hθ (show x - Ec < y - Ec by linarith)
  have h2 := (fermiDiracCarrierDensity_strictMono hAv hθ).monotone
    (show Ev - y ≤ Ev - x by linarith)
  have h3 := ionizedAcceptorDensity_monotone (EA := EA) hNA hgA hθ hxy.le
  have h4 := ionizedDonorDensity_antitone (ED := ED) hND hgD hθ hxy.le
  simp only
  linarith

/-- **Charge neutrality fixes a unique Fermi level (Fermi–Dirac carriers).** With parabolic
bands, Fermi–Dirac occupation and partially ionized donors and acceptors, exactly one Fermi level
satisfies `n + N_A⁻ = p + N_D⁺`. -/
theorem fermiDirac_charge_neutrality_existsUnique {Ac Av Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hAc : 0 < Ac) (hAv : 0 < Av) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    ∃! E : ℝ, fermiDiracCarrierDensity Ac θ (E - Ec) + ionizedAcceptorDensity NA gA EA θ E =
      fermiDiracCarrierDensity Av θ (Ev - E) + ionizedDonorDensity ND gD ED θ E := by
  set f : ℝ → ℝ := fun E => fermiDiracCarrierDensity Ac θ (E - Ec) +
      ionizedAcceptorDensity NA gA EA θ E - fermiDiracCarrierDensity Av θ (Ev - E) -
      ionizedDonorDensity ND gD ED θ E with hfdef
  have hmono : StrictMono f := fermiDirac_chargeImbalance_strictMono hAc hAv hθ hND hNA hgD hgA
  have hNAnn : ∀ E, 0 ≤ ionizedAcceptorDensity NA gA EA θ E := fun E => by
    unfold ionizedAcceptorDensity; positivity
  have hNAle : ∀ E, ionizedAcceptorDensity NA gA EA θ E ≤ NA := fun E => by
    unfold ionizedAcceptorDensity
    exact div_le_self hNA (le_add_of_nonneg_right (by positivity))
  have hNDnn : ∀ E, 0 ≤ ionizedDonorDensity ND gD ED θ E := fun E => by
    unfold ionizedDonorDensity; positivity
  have hNDle : ∀ E, ionizedDonorDensity ND gD ED θ E ≤ ND := fun E => by
    unfold ionizedDonorDensity
    exact div_le_self hND (le_add_of_nonneg_right (by positivity))
  -- High levels: the electron density outgrows everything else.
  have hnTop : Tendsto (fun E => fermiDiracCarrierDensity Ac θ (E - Ec)) atTop atTop :=
    (fermiDiracCarrierDensity_tendsto_atTop hAc hθ).comp (tendsto_atTop_add_const_right _ _
      tendsto_id)
  obtain ⟨b, hb⟩ := ((hnTop.eventually_gt_atTop
    (fermiDiracCarrierDensity Av θ Ev + ND)).and (eventually_ge_atTop 0)).exists
  have hfb : 0 < f b := by
    have hp := (fermiDiracCarrierDensity_strictMono hAv hθ).monotone
      (show Ev - b ≤ Ev by linarith [hb.2])
    simp only [hfdef]
    linarith [hb.1, hNAnn b, hNDle b]
  -- Low levels: the hole density outgrows everything else.
  have hpBot : Tendsto (fun E => fermiDiracCarrierDensity Av θ (Ev - E)) atBot atTop := by
    refine (fermiDiracCarrierDensity_tendsto_atTop hAv hθ).comp ?_
    exact (tendsto_atTop_add_const_left _ Ev tendsto_neg_atBot_atTop).congr (fun E => by ring)
  obtain ⟨a, ha⟩ := ((hpBot.eventually_gt_atTop
    (fermiDiracCarrierDensity Ac θ (-Ec) + NA)).and (eventually_le_atBot 0)).exists
  have hfa : f a < 0 := by
    have hn := (fermiDiracCarrierDensity_strictMono hAc hθ).monotone
      (show a - Ec ≤ -Ec by linarith [ha.2])
    simp only [hfdef]
    linarith [ha.1, hNAle a, hNDnn a]
  have hab : a ≤ b := (hmono.lt_iff_lt.mp (hfa.trans hfb)).le
  have hcont : Continuous f := by
    have hn : Continuous fun E => fermiDiracCarrierDensity Ac θ (E - Ec) :=
      (fermiDiracCarrierDensity_continuous hAc.le hθ).comp (continuous_id.sub continuous_const)
    have hp : Continuous fun E => fermiDiracCarrierDensity Av θ (Ev - E) :=
      (fermiDiracCarrierDensity_continuous hAv.le hθ).comp (continuous_const.sub continuous_id)
    have hA : Continuous fun E => ionizedAcceptorDensity NA gA EA θ E := by
      have := ionized_continuous NA gA (-EA) θ (-1) hgA
      refine this.congr fun E => ?_
      unfold ionizedAcceptorDensity; congr 3; ring_nf
    have hD : Continuous fun E => ionizedDonorDensity ND gD ED θ E := by
      have := ionized_continuous ND gD ED θ 1 hgD
      refine this.congr fun E => ?_
      unfold ionizedDonorDensity; congr 3; ring_nf
    exact ((hn.add hA).sub hp).sub hD
  obtain ⟨E, -, hE⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨hfa.le, hfb.le⟩)
  refine ⟨E, ?_, fun E' hE' => hmono.injective ?_⟩
  · have : f E = 0 := hE
    simp only [hfdef] at this
    linarith
  · rw [hE]
    simp only [hfdef]
    linarith

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-40.3–MR-40.9 · Fermi–Dirac band carriers (degenerate statistics)

For a parabolic band the carrier density at Fermi level `E` and thermal energy `θ` is
`n = N_c (2/√π) F_{1/2}((E − E_c)/θ)` with the complete Fermi–Dirac integral
`F_{1/2}(η) = ∫₀^∞ √x/(1 + e^{x−η}) dx`, and likewise `p = N_v (2/√π) F_{1/2}((E_v − E)/θ)`.
This section proves that `F_{1/2}` is finite, continuous and strictly increasing, with
`F_{1/2}(η) → 0` as `η → −∞` and `F_{1/2}(η) → ∞` as `η → ∞`, that it lies below its
Boltzmann limit `(√π/2) e^η` (so `n` is below the nondegenerate density of MR-12), and that
charge neutrality `n + N_A⁻ = p + N_D⁺` with these degenerate carriers and the partially
ionized dopants above has exactly one solution. Version: parabolic bands enter through the
`F_{1/2}` form of the carrier density (the substitution `x = (E' − E_c)/θ` in
`∫ g_c(E') f(E') dE'` with `g_c ∝ √(E' − E_c)` is not formalized). -/

/-- Complete Fermi–Dirac integral of order 1/2, `F_{1/2}(η) = ∫₀^∞ √x/(1 + e^{x−η}) dx`. -/
noncomputable def fermiDiracHalf (η : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.sqrt x / (1 + Real.exp (x - η))

/-- Fermi–Dirac electron density of a parabolic conduction band,
`n = N_c (2/√π) F_{1/2}((E − E_c)/θ)`. -/
noncomputable def fdElectronDensity (Nc Ec E θ : ℝ) : ℝ :=
  Nc * (2 / Real.sqrt Real.pi) * fermiDiracHalf ((E - Ec) / θ)

/-- Fermi–Dirac hole density of a parabolic valence band,
`p = N_v (2/√π) F_{1/2}((E_v − E)/θ)`. -/
noncomputable def fdHoleDensity (Nv Ev E θ : ℝ) : ℝ :=
  Nv * (2 / Real.sqrt Real.pi) * fermiDiracHalf ((Ev - E) / θ)

private theorem fdIntegrand_le (η x : ℝ) (hx : 0 < x) :
    ‖Real.sqrt x / (1 + Real.exp (x - η))‖ ≤
      Real.exp η * (Real.exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) := by
  have hs : Real.sqrt x = x ^ ((3 : ℝ) / 2 - 1) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [Real.norm_of_nonneg (by positivity), ← hs]
  have he : Real.exp (x - η) = Real.exp x * Real.exp (-η) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [div_le_iff₀ (by positivity)]
  have hprod : Real.exp η * Real.exp (-x) * Real.exp (x - η) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hpos : 0 ≤ Real.exp η * (Real.exp (-x) * Real.sqrt x) := by positivity
  nlinarith [hprod]

private theorem gammaBound_integrable :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) (Set.Ioi 0) :=
  Real.GammaIntegral_convergent (by norm_num)

private theorem fdIntegrand_integrable (η : ℝ) :
    IntegrableOn (fun x : ℝ => Real.sqrt x / (1 + Real.exp (x - η))) (Set.Ioi 0) := by
  refine (gammaBound_integrable.const_mul (Real.exp η)).mono' ?_ ?_
  · have h : Continuous fun x : ℝ => Real.sqrt x / (1 + Real.exp (x - η)) :=
      continuous_id.sqrt.div (continuous_const.add (Real.continuous_exp.comp
        (continuous_id.sub continuous_const))) (fun x => by positivity)
    exact h.aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
      fun x hx => fdIntegrand_le η x hx)

/-- **Strict monotonicity (MR-40.3).** `F_{1/2}` is strictly increasing. -/
theorem fermiDiracHalf_strictMono : StrictMono fermiDiracHalf := by
  intro a b hab
  have hd : 0 < ∫ x in Set.Ioi (0 : ℝ),
      (Real.sqrt x / (1 + Real.exp (x - b)) - Real.sqrt x / (1 + Real.exp (x - a))) := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun x => Real.sqrt x / (1 + Real.exp (x - b))) -
          (fun x => Real.sqrt x / (1 + Real.exp (x - a))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hle : Real.sqrt x / (1 + Real.exp (x - a)) ≤ Real.sqrt x / (1 + Real.exp (x - b)) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
          (by linarith [Real.exp_le_exp.2 (show x - b ≤ x - a by linarith)])
      exact sub_nonneg.2 hle
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
      ((fdIntegrand_integrable b).sub (fdIntegrand_integrable a))).2 ?_
    · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ =>
          Real.sqrt x / (1 + Real.exp (x - b)) - Real.sqrt x / (1 + Real.exp (x - a))) ∩
            Set.Ioi 0 := by
        intro x hx
        refine ⟨?_, hx⟩
        have hlt : Real.sqrt x / (1 + Real.exp (x - a)) < Real.sqrt x / (1 + Real.exp (x - b)) :=
          div_lt_div_of_pos_left (Real.sqrt_pos.2 hx) (by positivity)
            (by linarith [Real.exp_lt_exp.2 (show x - b < x - a by linarith)])
        exact (sub_pos.2 hlt).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp
  rw [integral_sub (fdIntegrand_integrable b) (fdIntegrand_integrable a)] at hd
  unfold fermiDiracHalf
  linarith

/-- **Continuity (MR-40.4).** `F_{1/2}` is continuous (dominated convergence). -/
theorem fermiDiracHalf_continuous : Continuous fermiDiracHalf := by
  rw [continuous_iff_continuousAt]
  intro η₀
  refine continuousAt_of_dominated (bound := fun x => Real.exp (η₀ + 1) *
      (Real.exp (-x) * x ^ ((3 : ℝ) / 2 - 1))) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun η => (fdIntegrand_integrable η).aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds (lt_add_one η₀)] with η hη
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    refine (fdIntegrand_le η x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_of_lt hη))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _))
  · exact gammaBound_integrable.const_mul _
  · refine ae_of_all _ fun x => ?_
    have h : Continuous fun η : ℝ => Real.sqrt x / (1 + Real.exp (x - η)) :=
      Continuous.div continuous_const (continuous_const.add (Real.continuous_exp.comp
        (continuous_const.sub continuous_id))) (fun η =>
          (add_pos one_pos (Real.exp_pos (x - η))).ne')
    exact h.continuousAt

/-- **Boltzmann bound (MR-40.5).** `0 ≤ F_{1/2}(η) ≤ (√π/2) e^η`. -/
theorem fermiDiracHalf_le_boltzmann (η : ℝ) :
    0 ≤ fermiDiracHalf η ∧ fermiDiracHalf η ≤ Real.sqrt Real.pi / 2 * Real.exp η := by
  have hG : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((3 : ℝ) / 2 - 1) =
      Real.sqrt Real.pi / 2 := by
    rw [← Real.Gamma_eq_integral (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  constructor
  · unfold fermiDiracHalf
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => by positivity
  · unfold fermiDiracHalf
    calc ∫ x in Set.Ioi (0 : ℝ), Real.sqrt x / (1 + Real.exp (x - η))
        ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp η * (Real.exp (-x) * x ^ ((3 : ℝ) / 2 - 1)) :=
          setIntegral_mono_on (fdIntegrand_integrable η)
            (gammaBound_integrable.const_mul _) measurableSet_Ioi fun x hx =>
              (le_abs_self _).trans (fdIntegrand_le η x hx)
      _ = Real.sqrt Real.pi / 2 * Real.exp η := by
          rw [integral_const_mul, hG]; ring

/-- **Nondegenerate limit (MR-40.6).** `F_{1/2}(η) → 0` as `η → −∞`. -/
theorem fermiDiracHalf_tendsto_atBot :
    Filter.Tendsto fermiDiracHalf Filter.atBot (nhds 0) := by
  have hup : Filter.Tendsto (fun η => Real.sqrt Real.pi / 2 * Real.exp η) Filter.atBot
      (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.sqrt Real.pi / 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun η => (fermiDiracHalf_le_boltzmann η).1) (fun η => (fermiDiracHalf_le_boltzmann η).2)

/-- **Degenerate limit (MR-40.7).** `F_{1/2}(η) → ∞` as `η → ∞`. -/
theorem fermiDiracHalf_tendsto_atTop :
    Filter.Tendsto fermiDiracHalf Filter.atTop Filter.atTop := by
  have hlow : ∀ η, 2 ≤ η → η / 4 ≤ fermiDiracHalf η := by
    intro η hη
    have hsub : Set.Icc (η / 2) η ⊆ Set.Ioi (0 : ℝ) := fun x hx => by
      simp only [Set.mem_Ioi]; linarith [hx.1]
    have h1 : ∫ x in Set.Icc (η / 2) η, Real.sqrt x / (1 + Real.exp (x - η)) ≤ fermiDiracHalf η :=
      setIntegral_mono_set (fdIntegrand_integrable η)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
          fun x _ => by positivity)) (Filter.Eventually.of_forall hsub)
    have h2 : ∫ x in Set.Icc (η / 2) η, (1 / 2 : ℝ) ≤
        ∫ x in Set.Icc (η / 2) η, Real.sqrt x / (1 + Real.exp (x - η)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((fdIntegrand_integrable η).mono_set hsub) measurableSet_Icc fun x hx => ?_
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hs : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; exact hx1
      have he : Real.exp (x - η) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.2])
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : ∫ x in Set.Icc (η / 2) η, (1 / 2 : ℝ) = η / 4 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    linarith
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.tendsto_id.atTop_div_const
    (by norm_num : (0 : ℝ) < 4))
  filter_upwards [Filter.eventually_ge_atTop 2] with η hη
  exact hlow η hη

/-- **Degenerate electrons stay below the Boltzmann density (MR-40.8).** For `N_c ≥ 0`, `θ ≠ 0`,
the Fermi–Dirac density is at most the nondegenerate density of MR-12. -/
theorem fdElectronDensity_le_electronDensity {Nc Ec E θ : ℝ} (hNc : 0 ≤ Nc) :
    fdElectronDensity Nc Ec E θ ≤ electronDensity Nc Ec E θ := by
  unfold fdElectronDensity electronDensity
  have hb := (fermiDiracHalf_le_boltzmann ((E - Ec) / θ)).2
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hexp : Real.exp ((E - Ec) / θ) = Real.exp (-(Ec - E) / θ) := by
    congr 1; ring
  calc Nc * (2 / Real.sqrt Real.pi) * fermiDiracHalf ((E - Ec) / θ)
      ≤ Nc * (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2 * Real.exp ((E - Ec) / θ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Nc * Real.exp (-(Ec - E) / θ) := by
        rw [hexp]; field_simp

/-- **Charge neutrality with Fermi–Dirac carriers (MR-40.9).** With degenerate (Fermi–Dirac)
band carriers and partially ionized donors and acceptors, exactly one Fermi level satisfies
`n + N_A⁻ = p + N_D⁺`. -/
theorem fd_charge_neutrality_fermi_level_existsUnique {Nc Nv Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hNc : 0 < Nc) (hNv : 0 < Nv) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    ∃! E : ℝ, fdElectronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E =
      fdHoleDensity Nv Ev E θ + ionizedDonorDensity ND gD ED θ E := by
  set c : ℝ := 2 / Real.sqrt Real.pi with hc
  have hcpos : 0 < c := by rw [hc]; exact div_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)
  set f : ℝ → ℝ := fun E => fdElectronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E -
      fdHoleDensity Nv Ev E θ - ionizedDonorDensity ND gD ED θ E with hfdef
  have hA0 : ∀ E, 0 ≤ ionizedAcceptorDensity NA gA EA θ E := fun E => by
    unfold ionizedAcceptorDensity; positivity
  have hD0 : ∀ E, 0 ≤ ionizedDonorDensity ND gD ED θ E := fun E => by
    unfold ionizedDonorDensity; positivity
  have hAle : ∀ E, ionizedAcceptorDensity NA gA EA θ E ≤ NA := fun E => by
    unfold ionizedAcceptorDensity
    exact div_le_self hNA (le_add_of_nonneg_right (by positivity))
  have hDle : ∀ E, ionizedDonorDensity ND gD ED θ E ≤ ND := fun E => by
    unfold ionizedDonorDensity
    exact div_le_self hND (le_add_of_nonneg_right (by positivity))
  have hmono : StrictMono f := by
    intro x y hxy
    have h1 : fdElectronDensity Nc Ec x θ < fdElectronDensity Nc Ec y θ := by
      unfold fdElectronDensity
      exact mul_lt_mul_of_pos_left (fermiDiracHalf_strictMono
        ((div_lt_div_iff_of_pos_right hθ).2 (by linarith))) (by positivity)
    have h2 : fdHoleDensity Nv Ev y θ < fdHoleDensity Nv Ev x θ := by
      unfold fdHoleDensity
      exact mul_lt_mul_of_pos_left (fermiDiracHalf_strictMono
        ((div_lt_div_iff_of_pos_right hθ).2 (by linarith))) (by positivity)
    have h3 : ionizedAcceptorDensity NA gA EA θ x ≤ ionizedAcceptorDensity NA gA EA θ y := by
      unfold ionizedAcceptorDensity
      have he : Real.exp ((EA - y) / θ) ≤ Real.exp ((EA - x) / θ) :=
        Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hθ).mpr (by linarith))
      exact div_le_div_of_nonneg_left hNA (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hgA.le))
    have h4 : ionizedDonorDensity ND gD ED θ y ≤ ionizedDonorDensity ND gD ED θ x := by
      unfold ionizedDonorDensity
      have he : Real.exp ((x - ED) / θ) ≤ Real.exp ((y - ED) / θ) :=
        Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hθ).mpr (by linarith))
      exact div_le_div_of_nonneg_left hND (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hgD.le))
    simp only [hfdef]
    linarith
  have hcont : Continuous f := by
    have hF := fermiDiracHalf_continuous
    have h1 : Continuous fun E => fdElectronDensity Nc Ec E θ := by
      unfold fdElectronDensity; fun_prop
    have h2 : Continuous fun E => fdHoleDensity Nv Ev E θ := by
      unfold fdHoleDensity; fun_prop
    have h3 : Continuous fun E : ℝ => ionizedAcceptorDensity NA gA EA θ E := by
      unfold ionizedAcceptorDensity
      exact Continuous.div₀ continuous_const (by fun_prop) (fun E => by positivity)
    have h4 : Continuous fun E : ℝ => ionizedDonorDensity ND gD ED θ E := by
      unfold ionizedDonorDensity
      exact Continuous.div₀ continuous_const (by fun_prop) (fun E => by positivity)
    exact ((h1.add h3).sub h2).sub h4
  have hargTop : Filter.Tendsto (fun E : ℝ => (E - Ec) / θ) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right _ (-Ec) Filter.tendsto_id).atTop_div_const hθ
      |>.congr fun E => by simp only [id_eq]; ring
  have hargBot : Filter.Tendsto (fun E : ℝ => (Ev - E) / θ) Filter.atTop Filter.atBot := by
    have h := (Filter.tendsto_atTop_add_const_right _ (-Ev) Filter.tendsto_id).atTop_div_const hθ
    exact (Filter.tendsto_neg_atTop_atBot.comp h).congr fun E => by simp; ring
  have hargTop' : Filter.Tendsto (fun E : ℝ => (Ev - E) / θ) Filter.atBot Filter.atTop := by
    have h := (tendsto_atTop_add_const_left _ Ev tendsto_neg_atBot_atTop).atTop_div_const hθ
    exact h.congr fun E => by ring
  have hargBot' : Filter.Tendsto (fun E : ℝ => (E - Ec) / θ) Filter.atBot Filter.atBot := by
    have h := (tendsto_atTop_add_const_right _ Ec tendsto_neg_atBot_atTop).atTop_div_const hθ
    exact (Filter.tendsto_neg_atTop_atBot.comp h).congr fun E => by simp; ring
  -- high level: n → ∞, p → 0
  have hn_top : Filter.Tendsto (fun E => fdElectronDensity Nc Ec E θ) Filter.atTop Filter.atTop := by
    unfold fdElectronDensity
    exact (fermiDiracHalf_tendsto_atTop.comp hargTop).const_mul_atTop (by positivity)
  have hp_top : Filter.Tendsto (fun E => fdHoleDensity Nv Ev E θ) Filter.atTop (nhds 0) := by
    unfold fdHoleDensity
    simpa using (fermiDiracHalf_tendsto_atBot.comp hargBot).const_mul (Nv * c)
  have hp_bot : Filter.Tendsto (fun E => fdHoleDensity Nv Ev E θ) Filter.atBot Filter.atTop := by
    unfold fdHoleDensity
    exact (fermiDiracHalf_tendsto_atTop.comp hargTop').const_mul_atTop (by positivity)
  have hn_bot : Filter.Tendsto (fun E => fdElectronDensity Nc Ec E θ) Filter.atBot (nhds 0) := by
    unfold fdElectronDensity
    simpa using (fermiDiracHalf_tendsto_atBot.comp hargBot').const_mul (Nc * c)
  obtain ⟨b, hb⟩ : ∃ b, 0 < f b := by
    have hev1 := hn_top.eventually_gt_atTop (ND + 1)
    have hev2 := hp_top.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨b, hb1, hb2⟩ := (hev1.and hev2).exists
    exact ⟨b, by simp only [hfdef]; linarith [hA0 b, hDle b]⟩
  obtain ⟨a, ha⟩ : ∃ a, f a < 0 := by
    have hev1 := hp_bot.eventually_gt_atTop (NA + 1)
    have hev2 := hn_bot.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨a, ha1, ha2⟩ := (hev1.and hev2).exists
    exact ⟨a, by simp only [hfdef]; linarith [hAle a, hD0 a]⟩
  have hab : a ≤ b := (hmono.lt_iff_lt.mp (ha.trans hb)).le
  obtain ⟨E, -, hE⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  refine ⟨E, ?_, fun E' hE' => hmono.injective ?_⟩
  · have : f E = 0 := hE
    simp only [hfdef] at this
    linarith
  · rw [hE]
    simp only [hfdef]
    linarith

end Coelestis.MaterialsResponse
