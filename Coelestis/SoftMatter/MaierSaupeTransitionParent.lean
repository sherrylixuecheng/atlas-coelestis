import Coelestis.SoftMatter.MaierSaupeSignedDensities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# PS-14 · Fixed-axis Maier–Saupe equilibrium on an orientation law

The reference measure has uniform polar-cosine pushforward. A trial
density can vary arbitrarily on the underlying orientation space.
The interaction is the scalar square of its polar quadrupole moment.

The strict Gibbs entropy bound identifies the form of every equilibrium.
Scalar minimizers yield genuine orientation equilibria, and comparison
of the same density energies at two couplings gives a uniform order jump.
The free energy considered here uses a prescribed axis and scalar order.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.SoftMatter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The order measured along the prescribed axis. -/
noncomputable def maierSaupeOrientationMoment (μ : Measure Ω) (cosine f : Ω → ℝ) : ℝ :=
  ∫ z, f z * maierSaupePolarOrder (cosine z) ∂μ

/-- Entropy relative to the isotropic law minus the fixed-axis aligning interaction. -/
noncomputable def maierSaupeOrientationEnergy (μ : Measure Ω) (cosine : Ω → ℝ) (b : ℝ)
    (f : Ω → ℝ) : ℝ :=
  (∫ z, f z * Real.log (f z) ∂μ) - maierSaupeOrientationMoment μ cosine f ^ 2 / (4 * b)

/-- A probability density of finite entropy and integrable polar moment. -/
def IsMaierSaupeOrientationDensity (μ : Measure Ω) (cosine f : Ω → ℝ) : Prop :=
  (∀ᵐ z ∂μ, 0 ≤ f z) ∧ Integrable f μ ∧ (∫ z, f z ∂μ) = 1 ∧
    Integrable (fun z => f z * maierSaupePolarOrder (cosine z)) μ ∧
    Integrable (fun z => f z * Real.log (f z)) μ

/-- Global minimization over all admissible densities on the orientation space. -/
def IsMaierSaupeOrientationMinimizer (μ : Measure Ω) (cosine : Ω → ℝ)
    (b : ℝ) (f : Ω → ℝ) : Prop :=
  IsMaierSaupeOrientationDensity μ cosine f ∧ ∀ g, IsMaierSaupeOrientationDensity μ cosine g →
    maierSaupeOrientationEnergy μ cosine b f ≤ maierSaupeOrientationEnergy μ cosine b g

open private maierSaupeAngularZ_continuous from Coelestis.SoftMatter.MaierSaupeContinuumCoexistence
open private maierSaupe_signed_gibbs_log from Coelestis.SoftMatter.MaierSaupeSignedDensities

local notation "F" => (fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x))
local notation "Q" => (fun (cosine : Ω → ℝ) (x : ℝ) z => maierSaupeGibbsDensity x (cosine z))

private theorem orientation_gibbs_admissible (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (x : ℝ) : IsMaierSaupeOrientationDensity μ cosine (Q cosine x) := by
  obtain ⟨hq, hi, hmass, hm, he⟩ := maierSaupe_signed_gibbs_admissible x
  rw [← hLaw] at hi hmass hm he
  refine ⟨ae_of_all μ fun z => hq (cosine z), hi.comp_measurable hCos, ?_,
    hm.comp_measurable hCos, he.comp_measurable hCos⟩
  exact (integral_map hCos.aemeasurable hi.aestronglyMeasurable).symm.trans hmass

private theorem gibbs_pointwise_gap (a q p x l : ℝ) (ha : 0 ≤ a) (hq : 0 < q)
    (hlog : Real.log q = x * p - l) :
    let d := a * Real.log a - (x * (a * p) - l * a) - (a - q)
    0 ≤ d ∧ (d = 0 ↔ a = q) := by
  let d := a * Real.log a - (x * (a * p) - l * a) - (a - q)
  change 0 ≤ d ∧ (d = 0 ↔ a = q)
  have hEq : d = q * ((a / q) * Real.log (a / q) - (a / q - 1)) := by
    rcases eq_or_lt_of_le ha with ha0 | haPos
    · simp [d, ← ha0]
    · dsimp only [d]
      rw [Real.log_div haPos.ne' hq.ne', hlog]
      field_simp [hq.ne']
  have hNonneg := Real.self_sub_one_le_mul_log (div_nonneg ha hq.le)
  constructor
  · rw [hEq]
    exact mul_nonneg hq.le (sub_nonneg.mpr hNonneg)
  · constructor
    · intro hz
      by_contra hne
      have hn : a / q ≠ 1 := fun he => hne ((div_eq_iff hq.ne').mp he |>.trans (one_mul q))
      have hs := Real.self_sub_one_lt_mul_log (div_nonneg ha hq.le) hn
      exact (mul_pos hq (sub_pos.mpr hs)).ne' (hEq.symm.trans hz)
    · intro hz
      rw [hEq, hz, div_self hq.ne']
      simp

private theorem orientation_entropy_gap (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (f : Ω → ℝ) (hf : IsMaierSaupeOrientationDensity μ cosine f) (x : ℝ) :
    let a := x * maierSaupeOrientationMoment μ cosine f - Real.log (maierSaupeAngularZ x)
    a ≤ (∫ z, f z * Real.log (f z) ∂μ) ∧
      ((∫ z, f z * Real.log (f z) ∂μ) = a ↔ f =ᵐ[μ] Q cosine x) := by
  let q := Q cosine x
  let l := Real.log (maierSaupeAngularZ x)
  let p := fun z => maierSaupePolarOrder (cosine z)
  let d := fun z => f z * Real.log (f z) - (x * (f z * p z) - l * f z) - (f z - q z)
  obtain ⟨ha, hi, hmass, hp, he⟩ := hf
  obtain ⟨_, hqi, hqm, _, _⟩ := orientation_gibbs_admissible μ cosine hCos hLaw x
  have h1 : Integrable (fun z => x * (f z * p z)) μ := hp.const_mul x
  have h2 : Integrable (fun z => l * f z) μ := hi.const_mul l
  have h3 : Integrable d μ := (he.sub (h1.sub h2)).sub (hi.sub hqi)
  have hPt : ∀ᵐ z ∂μ, 0 ≤ d z ∧ (d z = 0 ↔ f z = q z) := by
    filter_upwards [ha] with z hz
    exact gibbs_pointwise_gap (f z) (q z) (p z) x l hz
      (div_pos (Real.exp_pos _) (maierSaupeAngularZ_pos x)) (maierSaupe_signed_gibbs_log x (cosine z))
  have hIntegral : (∫ z, d z ∂μ) = (∫ z, f z * Real.log (f z) ∂μ) -
      (x * maierSaupeOrientationMoment μ cosine f - l) := by
    have hSub₁ : (∫ z, f z * Real.log (f z) - (x * (f z * p z) - l * f z) ∂μ) =
        (∫ z, f z * Real.log (f z) ∂μ) - ∫ z, x * (f z * p z) - l * f z ∂μ :=
      integral_sub he (h1.sub h2)
    have hSub₂ : (∫ z, x * (f z * p z) - l * f z ∂μ) =
        (∫ z, x * (f z * p z) ∂μ) - ∫ z, l * f z ∂μ := integral_sub h1 h2
    have hSub₃ : (∫ z, f z - q z ∂μ) = (∫ z, f z ∂μ) - ∫ z, q z ∂μ :=
      integral_sub hi hqi
    calc
      (∫ z, d z ∂μ) = (∫ z, f z * Real.log (f z) - (x * (f z * p z) - l * f z) ∂μ) -
          (∫ z, f z - q z ∂μ) := integral_sub (he.sub (h1.sub h2)) (hi.sub hqi)
      _ = _ := by
        rw [hSub₁, hSub₂, hSub₃, integral_const_mul, integral_const_mul,
          hmass, hqm, mul_one, sub_self, sub_zero]
        rfl
  have hNN : 0 ≤ᵐ[μ] d := hPt.mono (fun _ h => h.1)
  have hNonneg := integral_nonneg_of_ae hNN
  change x * maierSaupeOrientationMoment μ cosine f - l ≤ _ ∧
    ((∫ z, f z * Real.log (f z) ∂μ) = _ ↔ f =ᵐ[μ] q)
  rw [hIntegral] at hNonneg
  refine ⟨sub_nonneg.mp hNonneg, ?_⟩
  rw [← sub_eq_zero, ← hIntegral, integral_eq_zero_iff_of_nonneg_ae hNN h3]
  constructor
  · intro hd
    filter_upwards [hd, hPt] with z hz hpt
    exact hpt.2.mp hz
  · intro h
    filter_upwards [h, hPt] with z hz hpt
    exact hpt.2.mpr hz

private theorem orientation_energy_bound (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (b : ℝ) (hb : 0 < b) (f : Ω → ℝ) (hf : IsMaierSaupeOrientationDensity μ cosine f) :
    let x := maierSaupeOrientationMoment μ cosine f / (2 * b)
    F b x ≤ maierSaupeOrientationEnergy μ cosine b f ∧
      (maierSaupeOrientationEnergy μ cosine b f = F b x ↔ f =ᵐ[μ] Q cosine x) := by
  let m := maierSaupeOrientationMoment μ cosine f
  let x := m / (2 * b)
  have hSquare : x * m - m ^ 2 / (4 * b) = b * x ^ 2 := by
    dsimp only [x]
    field_simp [hb.ne']
    <;> ring
  have hGap := orientation_entropy_gap μ cosine hCos hLaw f hf x
  dsimp only at hGap
  change F b x ≤ _ ∧ (maierSaupeOrientationEnergy μ cosine b f = F b x ↔ f =ᵐ[μ] Q cosine x)
  have he : maierSaupeOrientationEnergy μ cosine b f - F b x =
      (∫ z, f z * Real.log (f z) ∂μ) - (x * m - Real.log (maierSaupeAngularZ x)) := by
    change (∫ z, f z * Real.log (f z) ∂μ) - m ^ 2 / (4 * b) - _ = _
    linarith only [hSquare]
  constructor
  · apply sub_nonneg.mp
    rw [he]
    exact sub_nonneg.mpr hGap.1
  · rw [← sub_eq_zero, he, sub_eq_zero]
    exact hGap.2

private theorem orientation_gibbs_energy (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    let q := Q cosine x
    maierSaupeOrientationEnergy μ cosine b q = F b x -
      (maierSaupeOrientationMoment μ cosine q - 2 * b * x) ^ 2 / (4 * b) := by
  let q := Q cosine x
  let m := maierSaupeOrientationMoment μ cosine q
  have hq := orientation_gibbs_admissible μ cosine hCos hLaw x
  have hEntropy := (orientation_entropy_gap μ cosine hCos hLaw q hq x).2.mpr Filter.EventuallyEq.rfl
  change (∫ z, q z * Real.log (q z) ∂μ) - m ^ 2 / (4 * b) =
    F b x - (m - 2 * b * x) ^ 2 / (4 * b)
  rw [hEntropy]
  change x * m - Real.log (maierSaupeAngularZ x) - m ^ 2 / (4 * b) =
    F b x - (m - 2 * b * x) ^ 2 / (4 * b)
  field_simp [hb.ne']
  <;> ring

private theorem orientation_minimizer_of_scalar (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (b : ℝ) (hb : 0 < b) (x : ℝ) (hx : ∀ a : ℝ, F b x ≤ F b a) :
    IsMaierSaupeOrientationMinimizer μ cosine b (Q cosine x) ∧
      maierSaupeOrientationMoment μ cosine (Q cosine x) = 2 * b * x := by
  let q := Q cosine x
  let E := maierSaupeOrientationEnergy μ cosine b
  have hq := orientation_gibbs_admissible μ cosine hCos hLaw x
  have he := orientation_gibbs_energy μ cosine hCos hLaw b hb x
  change E q = F b x - (maierSaupeOrientationMoment μ cosine q - 2 * b * x) ^ 2 / (4 * b) at he
  have hLe (f : Ω → ℝ) (hf : IsMaierSaupeOrientationDensity μ cosine f) : F b x ≤ E f :=
    (hx _).trans (orientation_energy_bound μ cosine hCos hLaw b hb f hf).1
  have hUpper : E q ≤ F b x := by rw [he]; exact sub_le_self _ (by positivity)
  have hExact := hUpper.antisymm (hLe q hq)
  have hDiv : (maierSaupeOrientationMoment μ cosine q - 2 * b * x) ^ 2 / (4 * b) = 0 := by
    linarith only [he, hExact]
  have hPow := (div_eq_zero_iff.mp hDiv).resolve_right (by positivity)
  have hm := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hPow
  exact ⟨⟨hq, fun f hf => hUpper.trans (hLe f hf)⟩, sub_eq_zero.mp hm⟩

/-- An equilibrium is the lifted Gibbs density at its self-consistent signed
field, and that field minimizes the signed scalar potential. -/
theorem maierSaupe_orientation_minimizer_iff (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (b : ℝ) (hb : 0 < b) (f : Ω → ℝ) (hf : IsMaierSaupeOrientationDensity μ cosine f) :
    let x := maierSaupeOrientationMoment μ cosine f / (2 * b)
    IsMaierSaupeOrientationMinimizer μ cosine b f ↔
      (∀ a : ℝ, b * x ^ 2 - Real.log (maierSaupeAngularZ x) ≤
        b * a ^ 2 - Real.log (maierSaupeAngularZ a)) ∧
      f =ᵐ[μ] fun z => maierSaupeGibbsDensity x (cosine z) := by
  let x := maierSaupeOrientationMoment μ cosine f / (2 * b)
  let E := maierSaupeOrientationEnergy μ cosine b
  have hBound := orientation_energy_bound μ cosine hCos hLaw b hb f hf
  change IsMaierSaupeOrientationMinimizer μ cosine b f ↔
    (∀ a : ℝ, F b x ≤ F b a) ∧ f =ᵐ[μ] Q cosine x
  have hG (a : ℝ) : E (Q cosine a) ≤ F b a := by
    have h := orientation_gibbs_energy μ cosine hCos hLaw b hb a
    exact h.le.trans (sub_le_self _ (by positivity))
  constructor
  · intro hMin
    have hEq : E f = F b x :=
      ((hMin.2 _ (orientation_gibbs_admissible μ cosine hCos hLaw x)).trans (hG x)).antisymm hBound.1
    exact ⟨fun a => hEq.symm.le.trans
      ((hMin.2 _ (orientation_gibbs_admissible μ cosine hCos hLaw a)).trans (hG a)),
      hBound.2.mp hEq⟩
  · rintro ⟨hMin, hGibbs⟩
    refine ⟨hf, fun g hg => ?_⟩
    exact (hBound.2.mpr hGibbs).le.trans
      ((hMin _).trans (orientation_energy_bound μ cosine hCos hLaw b hb g hg).1)

private theorem orientation_scalar_zero (b : ℝ) : F b 0 = 0 := by
  norm_num [maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]

private theorem orientation_scalar_minimizer (b : ℝ) (hb : 0 < b) :
    ∃ x : ℝ, ∀ a : ℝ, F b x ≤ F b a := by
  have hCont : Continuous (F b) := by
    refine (continuous_const.mul (continuous_id.pow 2)).sub
      (maierSaupeAngularZ_continuous.log fun x => (maierSaupeAngularZ_pos x).ne')
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / b) := ⟨le_rfl, by positivity⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hCont.continuousOn
  have hx0 : F b x ≤ 0 := (hx h0).trans (orientation_scalar_zero b).le
  have hPos (a : ℝ) (ha : 0 ≤ a) : F b x ≤ F b a := by
    by_cases h : a ≤ 1 / b
    · exact hx ⟨ha, h⟩
    · have hMul : 1 ≤ b * a := by
        simpa only [mul_comm] using (div_le_iff₀ hb).mp (le_of_not_ge h)
      have hB := mul_nonneg ha (sub_nonneg.mpr hMul)
      have hLog := maierSaupe_logZ_le a ha
      exact hx0.trans (by nlinarith only [hLog, hB])
  refine ⟨x, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · exact hPos a ha
  · exact (hPos (-a) (by linarith)).trans (maierSaupe_oblate_field_energy_gt b a (lt_of_not_ge ha)).le

private theorem orientation_gibbs_zero (cosine : Ω → ℝ) : Q cosine 0 = fun _ => 1 := by
  funext z
  norm_num [maierSaupeGibbsDensity, maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]

/-- The fixed-axis orientation free energy admits equilibria at every positive
inverse coupling. A positive order coexists with the isotropic equilibrium
and is a uniform lower bound on the order of every stronger-coupling equilibrium. -/
theorem maierSaupe_orientation_first_order_transition (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure) :
    ∃ b₀ y δ : ℝ, 1 / 10 < b₀ ∧ 0 < y ∧ 0 < δ ∧ δ = 2 * b₀ * y ∧
      maierSaupeOrientationMoment μ cosine (fun _ => 1) = 0 ∧
      IsMaierSaupeOrientationMinimizer μ cosine b₀ (fun _ => 1) ∧
      IsMaierSaupeOrientationMinimizer μ cosine b₀ (fun z => maierSaupeGibbsDensity y (cosine z)) ∧
      maierSaupeOrientationMoment μ cosine (fun z => maierSaupeGibbsDensity y (cosine z)) = δ ∧
      (∀ c : ℝ, 0 < c → ∃ f, IsMaierSaupeOrientationMinimizer μ cosine c f) ∧
      (∀ c : ℝ, b₀ < c → IsMaierSaupeOrientationMinimizer μ cosine c (fun _ => 1) ∧
        ∀ f, IsMaierSaupeOrientationMinimizer μ cosine c f → f =ᵐ[μ] fun _ => 1) ∧
      (∀ c : ℝ, 0 < c → c < b₀ → ∀ f, IsMaierSaupeOrientationMinimizer μ cosine c f →
        δ ≤ maierSaupeOrientationMoment μ cosine f) := by
  obtain ⟨b, y, hb, hy, h0, hy0, hPos, _, _⟩ := maierSaupe_continuum_prolate_coexistence
  have hb0 : 0 < b := by linarith
  let δ := 2 * b * y
  let E := maierSaupeOrientationEnergy μ cosine
  let M := maierSaupeOrientationMoment μ cosine
  have hAll (x : ℝ) : 0 ≤ F b x := by
    by_cases hx : 0 ≤ x
    · exact hPos x hx
    · exact (hPos (-x) (by linarith)).trans
        (maierSaupe_oblate_field_energy_gt b x (lt_of_not_ge hx)).le
  have hIso := orientation_minimizer_of_scalar μ cosine hCos hLaw b hb0 0
    (fun a => h0.le.trans (hAll a))
  rw [orientation_gibbs_zero] at hIso
  have hY := orientation_minimizer_of_scalar μ cosine hCos hLaw b hb0 y
    (fun a => hy0.le.trans (hAll a))
  have hYM : M (Q cosine y) = δ := hY.2
  have hYEnergy : E b (Q cosine y) = 0 := by
    have h := orientation_gibbs_energy μ cosine hCos hLaw b hb0 y
    change E b (Q cosine y) = F b y - (M (Q cosine y) - δ) ^ 2 / (4 * b) at h
    rw [hYM, hy0, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] at h
    exact h
  refine ⟨b, y, δ, hb, hy, by dsimp [δ]; positivity, rfl, ?_, hIso.1, hY.1, hY.2, ?_, ?_, ?_⟩
  · simpa using hIso.2
  · intro c hc
    obtain ⟨x, hx⟩ := orientation_scalar_minimizer c hc
    exact ⟨Q cosine x, (orientation_minimizer_of_scalar μ cosine hCos hLaw c hc x hx).1⟩
  · intro c hc
    have hc0 := hb0.trans hc
    have hstrict (x : ℝ) (hx : x ≠ 0) : F c 0 < F c x := by
      rw [orientation_scalar_zero c]
      have hProd : 0 < (c - b) * x ^ 2 := mul_pos (sub_pos.mpr hc) (sq_pos_of_ne_zero hx)
      nlinarith only [hProd, hAll x]
    have hMin : ∀ a, F c 0 ≤ F c a := fun a =>
      if h : a = 0 then h ▸ le_rfl else (hstrict a h).le
    have hI := (orientation_minimizer_of_scalar μ cosine hCos hLaw c hc0 0 hMin).1
    rw [orientation_gibbs_zero] at hI
    refine ⟨hI, fun f hf => ?_⟩
    let x := M f / (2 * c)
    have hChar := (maierSaupe_orientation_minimizer_iff μ cosine hCos hLaw c hc0 f hf.1).mp hf
    change (∀ a, F c x ≤ F c a) ∧ f =ᵐ[μ] Q cosine x at hChar
    have hx : x = 0 := by
      by_contra hx
      exact ((hstrict x hx).not_ge (hChar.1 0))
    rw [hx, orientation_gibbs_zero] at hChar
    exact hChar.2
  · intro c hc0 hc f hf
    let x := M f / (2 * c)
    have hChar := (maierSaupe_orientation_minimizer_iff μ cosine hCos hLaw c hc0 f hf.1).mp hf
    change (∀ a, F c x ≤ F c a) ∧ f =ᵐ[μ] Q cosine x at hChar
    have hx : 0 ≤ x := by
      by_contra hn
      exact (maierSaupe_oblate_field_energy_gt c x (lt_of_not_ge hn)).not_ge (hChar.1 (-x))
    have hm : 0 ≤ M f := by
      have hMul := mul_nonneg hx (show 0 ≤ 2 * c by positivity)
      simpa only [x, div_mul_cancel₀ _ (by positivity : (2 * c : ℝ) ≠ 0)] using hMul
    have hEnergy : 0 ≤ E b f :=
      (hAll _).trans (orientation_energy_bound μ cosine hCos hLaw b hb0 f hf.1).1
    let Δ := 1 / (4 * c) - 1 / (4 * b)
    have hΔ : 0 < Δ := sub_pos.mpr (div_lt_div_of_pos_left zero_lt_one (by positivity)
      (mul_lt_mul_of_pos_left hc (by norm_num)))
    have hShift (g : Ω → ℝ) : E c g = E b g - Δ * M g ^ 2 := by
      dsimp only [E, M, Δ, maierSaupeOrientationEnergy]
      ring
    have hCompare := hf.2 _ hY.1.1
    change E c f ≤ E c (Q cosine y) at hCompare
    rw [hShift, hShift, hYEnergy, hYM] at hCompare
    have hprod : Δ * δ ^ 2 ≤ Δ * (M f) ^ 2 := by
      linarith only [hCompare, hEnergy]
    exact (sq_le_sq₀ (by dsimp [δ]; positivity) hm).mp (le_of_mul_le_mul_left hprod hΔ)

end Coelestis.SoftMatter
