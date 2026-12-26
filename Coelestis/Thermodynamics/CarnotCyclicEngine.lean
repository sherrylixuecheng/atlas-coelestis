import Coelestis.Nonequilibrium.LandauerBound
import Mathlib.Tactic

/-!
# Carnot bound for a finite cyclic engine (TH-10)

Theory: a working system and two finite reservoirs, initially uncorrelated with the reservoirs
in Gibbs states at `T_C` and `T_H`, evolve by one joint unitary. If the entropy of the working
system does not increase, in particular if it returns to its initial state, then the heat
released into the cold reservoir and the heat taken from the hot reservoir obey the Clausius
inequality, hence the Carnot bound.
Assumptions: finite dimensions, initial product state, joint unitary, positive temperatures,
nonincreasing system entropy; positive heat drawn from the hot reservoir for the efficiency form.
Proof sketch: entropy balance NE-13.2 for the system and the pair of reservoirs, subadditivity
on the pair, and the reservoir inequality NE-13.1 for each reservoir.
Also recorded: the Clausius hypothesis of TH-10.1 is equivalent to its conclusion, and the
bound fails without it.
Not covered: infinite reservoirs, continuous-time strokes, an explicit work store.
Catalogue id: TH-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Matrix MState QM.Finite Coelestis.Nonequilibrium

/-- The Clausius hypothesis of TH-10.1 is equivalent to the Carnot bound itself. -/
theorem carnot_bound_iff_clausius (QH QC TC TH : ℝ) :
    1 - QC / QH ≤ 1 - TC / TH ↔ TC / TH ≤ QC / QH := by
  constructor <;> intro h <;> linarith

/-- Counterexample: positive heats and temperatures alone do not give the Carnot bound. -/
theorem carnot_bound_fails_without_clausius :
    ∃ QH QC TC TH : ℝ, 0 < QH ∧ 0 < QC ∧ QC < QH ∧ 0 < TC ∧ TC < TH ∧
      ¬ (1 - QC / QH ≤ 1 - TC / TH) := by
  exact ⟨4, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Clausius inequality for a finite engine with two Gibbs reservoirs. Heats are energy
increases of the reservoirs. -/
theorem cyclic_engine_clausius {dS dC dH : Type*} [Fintype dS] [DecidableEq dS]
    [Fintype dC] [DecidableEq dC] [Nonempty dC] [Fintype dH] [DecidableEq dH] [Nonempty dH]
    {HC : Matrix dC dC ℂ} {HH : Matrix dH dH ℂ} (hCold : HC.IsHermitian) (hHot : HH.IsHermitian)
    {kB TC TH : ℝ} (hkB : 0 < kB) (hTC : 0 < TC) (hTH : 0 < TH)
    (ρ : MState dS) (U : 𝐔[dS × (dC × dH)])
    (hCycle : Sᵥₙ (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
      gibbsState hHot (kB * TH)⁻¹))).traceRight ≤ Sᵥₙ ρ) :
    0 ≤ (kB * TC)⁻¹ * heat HC (gibbsState hCold (kB * TC)⁻¹)
          (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
            gibbsState hHot (kB * TH)⁻¹))).traceLeft.traceRight +
        (kB * TH)⁻¹ * heat HH (gibbsState hHot (kB * TH)⁻¹)
          (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
            gibbsState hHot (kB * TH)⁻¹))).traceLeft.traceLeft := by
  have hBalance := entropy_balance ρ
    (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ gibbsState hHot (kB * TH)⁻¹) U
  rw [CoelestisShared.VonNeumannEntropy.prod] at hBalance
  have hSub := Sᵥₙ_subadditivity (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
    gibbsState hHot (kB * TH)⁻¹))).traceLeft
  have hColdHeat := reservoir_entropy_le_heat hCold (inv_pos.mpr (mul_pos hkB hTC))
    (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
      gibbsState hHot (kB * TH)⁻¹))).traceLeft.traceRight
  have hHotHeat := reservoir_entropy_le_heat hHot (inv_pos.mpr (mul_pos hkB hTH))
    (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
      gibbsState hHot (kB * TH)⁻¹))).traceLeft.traceLeft
  linarith

/-- Carnot bound without a Clausius hypothesis: `QC` is the heat released into the cold
reservoir and `QH > 0` the heat drawn from the hot one. -/
theorem cyclic_engine_carnot {dS dC dH : Type*} [Fintype dS] [DecidableEq dS]
    [Fintype dC] [DecidableEq dC] [Nonempty dC] [Fintype dH] [DecidableEq dH] [Nonempty dH]
    {HC : Matrix dC dC ℂ} {HH : Matrix dH dH ℂ} (hCold : HC.IsHermitian) (hHot : HH.IsHermitian)
    {kB TC TH QC QH : ℝ} (hkB : 0 < kB) (hTC : 0 < TC) (hTH : 0 < TH)
    (ρ : MState dS) (U : 𝐔[dS × (dC × dH)])
    (hCycle : Sᵥₙ (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
      gibbsState hHot (kB * TH)⁻¹))).traceRight ≤ Sᵥₙ ρ)
    (hQC : QC = heat HC (gibbsState hCold (kB * TC)⁻¹)
      (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
        gibbsState hHot (kB * TH)⁻¹))).traceLeft.traceRight)
    (hQH : QH = -heat HH (gibbsState hHot (kB * TH)⁻¹)
      (U ◃ (ρ ⊗ᴹ (gibbsState hCold (kB * TC)⁻¹ ⊗ᴹ
        gibbsState hHot (kB * TH)⁻¹))).traceLeft.traceLeft)
    (hDrawn : 0 < QH) :
    1 - QC / QH ≤ 1 - TC / TH := by
  have hClausius := cyclic_engine_clausius hCold hHot hkB hTC hTH ρ U hCycle
  have hHotSign := neg_eq_iff_eq_neg.mp hQH.symm
  rw [← hQC, hHotSign] at hClausius
  have hScaled : kB * TC * TH * ((kB * TC)⁻¹ * QC + (kB * TH)⁻¹ * -QH) = TH * QC - TC * QH := by
    have h1 := hkB.ne'
    have h2 := hTC.ne'
    have h3 := hTH.ne'
    field_simp <;> ring
  have hNonneg : 0 ≤ TH * QC - TC * QH := by
    rw [← hScaled]
    exact mul_nonneg (mul_nonneg (mul_nonneg hkB.le hTC.le) hTH.le) hClausius
  rw [carnot_bound_iff_clausius, div_le_div_iff₀ hTH hDrawn]
  linarith

end Coelestis.Thermodynamics
