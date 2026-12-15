import Coelestis.Spectroscopy.EinsteinCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# SP-09 · Strickler–Berg relation between absorption intensity and radiative lifetime (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/StricklerBerg.lean`, under the same
names; the module docstring there lists the setting, every assumption and what is not covered.
Catalogue id SP-09.

**Proof sketch.** Write `P = 8π h n³ B_ul`. Since `(c ν̃)³/(c/n)³ = n³ ν̃³`, the spontaneous
density is `A(ν̃) = P ν̃³ f(ν̃)`, so `∫ F = κ ∫ A` and, using `ν̃⁻³ · ν̃³ = 1` on `ν̃ > 0` and
`∫ f = 1`, `∫ ν̃⁻³ F = κ P`; hence `⟨ν̃_f⁻³⟩⁻¹ = ∫ A / P`. On the absorption side
`ε(ν̃)/ν̃ = (N_A h n B_lu / (ln 10 · V c)) a(ν̃)` and `∫ a = 1`. Substituting and using
`B_ul = g_l B_lu / g_u` the right-hand side collapses to `∫ A`. All steps are pointwise
rewrites on `(0, ∞)` and pulling constants out of integrals, so no integrability is needed. The
cgs constant uses `π ∈ (3.141592, 3.141593)` (Mathlib) and
`ln 10 = 3 ln 2 − ln (4/5) ∈ (2.30256, 2.3026)` from Mathlib's bounds on `ln 2` and the
six-term Taylor bound for `ln (1 − 1/5)`. The detailed-balance version applies SP-04's
`einstein_relations` with speed of light `c / n` to the electronic transition and to each
emission band.
-/

namespace Coelestis.Spectroscopy

open MeasureTheory

/-- Inverse mean `⟨ν̃⁻³⟩⁻¹ = ∫ F / ∫ ν̃⁻³ F` of the inverse cubed wavenumber over a spectrum
`F`, both integrals over positive wavenumbers; independent of the normalization of `F`. -/
noncomputable def invCubeMeanInv (F : ℝ → ℝ) : ℝ :=
  (∫ ν in Set.Ioi (0 : ℝ), F ν) / ∫ ν in Set.Ioi (0 : ℝ), F ν / ν ^ 3

/-- The Strickler–Berg prefactor `8π c ln 10 · V / N_A` (to be multiplied by `n²`), with `c` the
speed of light, `N_A` Avogadro's number and `V` the volume of one litre in the length unit. -/
noncomputable def stricklerBergConstant (c NA V : ℝ) : ℝ :=
  8 * Real.pi * c * Real.log 10 * V / NA

/-- **Strickler–Berg relation.** Under the single-transition, Condon and Einstein hypotheses
listed in the module docstring, the radiative rate `k_r = ∫ A` equals
`(8π c ln 10 · V / N_A) n² (g_l/g_u) ⟨ν̃_f⁻³⟩⁻¹ ∫ ε(ν̃)/ν̃ dν̃`. -/
theorem strickler_berg {h c n NA V gl gu Blu Bul κ : ℝ} {a f σ ε A F : ℝ → ℝ}
    (hh : 0 < h) (hc : 0 < c) (hn : 0 < n) (hNA : 0 < NA) (hV : 0 < V)
    (hgl : 0 < gl) (hgu : 0 < gu) (hBlu : 0 < Blu) (hκ : 0 < κ)
    (ha : ∫ ν in Set.Ioi (0 : ℝ), a ν = 1) (hf : ∫ ν in Set.Ioi (0 : ℝ), f ν = 1)
    (hσ : ∀ ν, 0 < ν → σ ν = h * n * ν / c * (Blu * a ν))
    (hε : ∀ ν, 0 < ν → Real.log 10 * V * ε ν = NA * σ ν)
    (hDeg : gl * Blu = gu * Bul)
    (hA : ∀ ν, 0 < ν → A ν = 8 * Real.pi * h * (c * ν) ^ 3 / (c / n) ^ 3 * (Bul * f ν))
    (hF : ∀ ν, 0 < ν → F ν = κ * A ν) :
    ∫ ν in Set.Ioi (0 : ℝ), A ν =
      stricklerBergConstant c NA V * n ^ 2 * (gl / gu) * invCubeMeanInv F *
        ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν := by
  have hBul : Bul = gl * Blu / gu := by
    field_simp; linarith [hDeg]
  have hBul0 : 0 < Bul := by rw [hBul]; positivity
  have hS : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  set P : ℝ := 8 * Real.pi * h * n ^ 3 * Bul with hP
  have hP0 : 0 < P := by positivity
  have IF : ∫ ν in Set.Ioi (0 : ℝ), F ν = κ * ∫ ν in Set.Ioi (0 : ℝ), A ν := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hS (fun ν hν => hF ν hν)
  have IF3 : ∫ ν in Set.Ioi (0 : ℝ), F ν / ν ^ 3 = κ * P := by
    have e : ∫ ν in Set.Ioi (0 : ℝ), F ν / ν ^ 3 = ∫ ν in Set.Ioi (0 : ℝ), (κ * P) * f ν := by
      refine setIntegral_congr_fun hS (fun ν hν => ?_)
      have hν0 : (0 : ℝ) < ν := hν
      rw [hF ν hν, hA ν hν, hP]
      field_simp
    rw [e, integral_const_mul, hf, mul_one]
  have Iε : ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν = NA * h * n * Blu / (Real.log 10 * V * c) := by
    have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have e : ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν =
        ∫ ν in Set.Ioi (0 : ℝ), NA * h * n * Blu / (Real.log 10 * V * c) * a ν := by
      refine setIntegral_congr_fun hS (fun ν hν => ?_)
      have hν0 : (0 : ℝ) < ν := hν
      have e1 : ε ν = NA * σ ν / (Real.log 10 * V) := by
        rw [eq_div_iff (by positivity), ← hε ν hν]; ring
      rw [e1, hσ ν hν]
      field_simp
    rw [e, integral_const_mul, ha, mul_one]
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [invCubeMeanInv, IF, IF3, Iε, stricklerBergConstant]
  rw [hP, hBul]
  field_simp

/-- `ln 10 ∈ (2.30256, 2.3026)`, from `ln 10 = 3 ln 2 − ln (1 − 1/5)`. -/
private theorem log_ten_bounds : 2.30256 < Real.log 10 ∧ Real.log 10 < 2.3026 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/5) (by norm_num [abs_of_pos]) 6
  have h10 : Real.log 10 = 3 * Real.log 2 - Real.log (1 - 1/5) := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [abs_of_pos] at h
  rw [abs_le] at h
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> linarith [h.1, h.2]

/-- **The numerical constant.** With the exact SI values `c = 2.99792458 × 10¹⁰ cm/s` and
`N_A = 6.02214076 × 10²³ mol⁻¹`, and `V = 1000 cm³` per litre, the prefactor
`8π c ln 10 · 1000 / N_A` lies strictly between `2.880 × 10⁻⁹` and `2.881 × 10⁻⁹`
(its value is `2.88088… × 10⁻⁹`). -/
theorem stricklerBergConstant_cgs_bounds :
    2.880e-9 < stricklerBergConstant 2.99792458e10 6.02214076e23 1000 ∧
      stricklerBergConstant 2.99792458e10 6.02214076e23 1000 < 2.881e-9 := by
  obtain ⟨l1, l2⟩ := log_ten_bounds
  have hpl : 3.141592 * 2.30256 < Real.pi * Real.log 10 :=
    mul_lt_mul'' Real.pi_gt_d6 l1 (by norm_num) (by norm_num)
  have hpu : Real.pi * Real.log 10 < 3.141593 * 2.3026 :=
    mul_lt_mul'' Real.pi_lt_d6 l2 Real.pi_pos.le (by linarith)
  have e : stricklerBergConstant 2.99792458e10 6.02214076e23 1000 =
      8 * 2.99792458e10 * 1000 / 6.02214076e23 * (Real.pi * Real.log 10) := by
    unfold stricklerBergConstant; ring
  rw [e]; constructor <;> nlinarith

/-- **Strickler–Berg relation in cgs units.** With `c = 2.99792458 × 10¹⁰ cm/s`,
`N_A = 6.02214076 × 10²³ mol⁻¹`, wavenumbers in cm⁻¹ and `ε` in L mol⁻¹ cm⁻¹, the radiative rate
in s⁻¹ is `K n² (g_l/g_u) ⟨ν̃_f⁻³⟩⁻¹ ∫ ε d ln ν̃` with `2.880 × 10⁻⁹ < K < 2.881 × 10⁻⁹`. -/
theorem strickler_berg_cgs {h n NA gl gu Blu Bul κ : ℝ} {a f σ ε A F : ℝ → ℝ}
    (hh : 0 < h) (hn : 0 < n) (hNA : NA = 6.02214076e23)
    (hgl : 0 < gl) (hgu : 0 < gu) (hBlu : 0 < Blu) (hκ : 0 < κ)
    (ha : ∫ ν in Set.Ioi (0 : ℝ), a ν = 1) (hf : ∫ ν in Set.Ioi (0 : ℝ), f ν = 1)
    (hσ : ∀ ν, 0 < ν → σ ν = h * n * ν / 2.99792458e10 * (Blu * a ν))
    (hε : ∀ ν, 0 < ν → Real.log 10 * 1000 * ε ν = NA * σ ν)
    (hDeg : gl * Blu = gu * Bul)
    (hA : ∀ ν, 0 < ν → A ν =
      8 * Real.pi * h * (2.99792458e10 * ν) ^ 3 / (2.99792458e10 / n) ^ 3 * (Bul * f ν))
    (hF : ∀ ν, 0 < ν → F ν = κ * A ν) :
    ∃ K : ℝ, 2.880e-9 < K ∧ K < 2.881e-9 ∧
      ∫ ν in Set.Ioi (0 : ℝ), A ν =
        K * n ^ 2 * (gl / gu) * invCubeMeanInv F * ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν := by
  subst hNA
  obtain ⟨hK1, hK2⟩ := stricklerBergConstant_cgs_bounds
  exact ⟨_, hK1, hK2, strickler_berg hh (by norm_num) hn (by norm_num) (by norm_num) hgl hgu hBlu
    hκ ha hf hσ hε hDeg hA hF⟩

/-- **Strickler–Berg from Einstein's detailed balance (SP-04).** The same conclusion as
`strickler_berg`, with the two Einstein hypotheses replaced by SP-04's: (i) the electronic
two-level system `l ↔ u` (coefficients `A_e`, `B_lu`, `B_ul` at some frequency `ν_e > 0`) is in
detailed balance with Planck radiation in the medium (speed of light `c/n`) and Boltzmann
populations at every temperature, which gives `g_l B_lu = g_u B_ul`; (ii) for every emission
wavenumber `ν̃ > 0` the band `u → l` at frequency `c ν̃` (spontaneous density `A(ν̃)`,
stimulated density `B_ul f(ν̃)`, reverse absorption density `Brev(ν̃)`) is likewise in detailed
balance, which gives `A(ν̃) = (8π h (c ν̃)³/(c/n)³) B_ul f(ν̃)`. -/
theorem strickler_berg_of_detailedBalance {h c k n NA V gl gu Blu Bul κ νe Ae : ℝ}
    {a f σ ε A F Brev : ℝ → ℝ} (Nl Nu : ℝ → ℝ) (Ml Mu : ℝ → ℝ → ℝ)
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hn : 0 < n) (hNA : 0 < NA) (hV : 0 < V)
    (hgl : 0 < gl) (hgu : 0 < gu) (hBlu : 0 < Blu) (hκ : 0 < κ) (hνe : 0 < νe)
    (ha : ∫ ν in Set.Ioi (0 : ℝ), a ν = 1) (hf : ∫ ν in Set.Ioi (0 : ℝ), f ν = 1)
    (hσ : ∀ ν, 0 < ν → σ ν = h * n * ν / c * (Blu * a ν))
    (hε : ∀ ν, 0 < ν → Real.log 10 * V * ε ν = NA * σ ν)
    (hNl : ∀ T, 0 < T → 0 < Nl T)
    (hBoltz : ∀ T, 0 < T → Nu T = gu / gl * Real.exp (-(h * νe / (k * T))) * Nl T)
    (hBal : ∀ T, 0 < T →
      detailedBalance Ae Blu Bul (planckDensity h (c / n) k νe T) (Nl T) (Nu T))
    (hMl : ∀ ν, 0 < ν → ∀ T, 0 < T → 0 < Ml ν T)
    (hMBoltz : ∀ ν, 0 < ν → ∀ T, 0 < T →
      Mu ν T = gu / gl * Real.exp (-(h * (c * ν) / (k * T))) * Ml ν T)
    (hMBal : ∀ ν, 0 < ν → ∀ T, 0 < T →
      detailedBalance (A ν) (Brev ν) (Bul * f ν) (planckDensity h (c / n) k (c * ν) T)
        (Ml ν T) (Mu ν T))
    (hF : ∀ ν, 0 < ν → F ν = κ * A ν) :
    ∫ ν in Set.Ioi (0 : ℝ), A ν =
      stricklerBergConstant c NA V * n ^ 2 * (gl / gu) * invCubeMeanInv F *
        ∫ ν in Set.Ioi (0 : ℝ), ε ν / ν := by
  have hcn : 0 < c / n := by positivity
  have hDeg : gl * Blu = gu * Bul :=
    (einstein_relations Nl Nu hh hcn hk hνe hgl hgu hNl hBoltz hBal).1
  have hA : ∀ ν, 0 < ν →
      A ν = 8 * Real.pi * h * (c * ν) ^ 3 / (c / n) ^ 3 * (Bul * f ν) := fun ν hν =>
    (einstein_relations (Ml ν) (Mu ν) hh hcn hk (by positivity) hgl hgu (hMl ν hν)
      (hMBoltz ν hν) (hMBal ν hν)).2
  exact strickler_berg hh hc hn hNA hV hgl hgu hBlu hκ ha hf hσ hε hDeg hA hF

end Coelestis.Spectroscopy
