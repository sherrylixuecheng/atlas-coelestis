import Coelestis.ParticlePhysics.AxialAnomalyTorusL2
import Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis

/-!
# Unfolding the magnetic torus onto `N` copies of the line (PP-10)

Theory: a function on the magnetic torus with `N` flux quanta is, after a Fourier transform in
the periodic direction `y`, the same thing as `N` square-integrable functions on the whole line.
Concretely, the `L²` norm over a fundamental cell equals `1/L_y` times the sum over the residues
`r = 0, …, N − 1` of the full-line `L²` norms of the Fourier coefficients `c_r(x)`. This is the
norm identity behind the identification `L²(T²) ≅ L²(ℝ)^N` used for the Landau-level basis on
the torus.

Setting and assumptions. Units `ħ = c = 1`, `K = eB`, Landau gauge. Torus periods `Lₓ, L_y > 0`,
flux quantization `K Lₓ L_y = 2πN` with `N > 0`. Wave functions lie in `torusSpace K Lₓ L_y`
(`C¹`, `ψ(x, y + L_y) = ψ(x, y)`, `ψ(x + Lₓ, y) = e^{iKLₓy} ψ(x, y)`). The Fourier coefficients
are the unnormalized `c_n(x) = ∫₀^{L_y} e^{−ik_n t} ψ(x, t) dt` with `k_n = 2πn/L_y`
(`modeCoeff`). The cell is `[0, Lₓ] × [0, L_y]` (`torusCell`).

Results.
* `continuous_modeCoeff`: `c_n` is continuous for jointly continuous `ψ`.
* `periodic_parseval`: Parseval in `y`, `Σₙ |c_n|² = L_y ∫₀^{L_y} |g|²`, in `ℝ≥0∞`
  (periodicity of `g` is not needed for this: it is Parseval on the interval).
* `cell_lintegral_unfold`: `∫_{cell} |ψ|² = L_y⁻¹ Σ_{r < N} ∫_ℝ |c_r|²`.
* `memLp_modeCoeff`: every `c_r` is in `L²(ℝ)`.
* `cell_integral_norm_sq_unfold`: the same identity for Bochner integrals.

Proof sketch: Tonelli on the cell and Parseval in `y` give
`∫_{cell} |ψ|² = L_y⁻¹ Σ_{n∈ℤ} ∫₀^{Lₓ} |c_n|²`. Write `n = r − mN` with `0 ≤ r < N`; the
magnetic boundary condition `c_n(x + Lₓ) = c_{n−N}(x)` makes the pieces
`∫₀^{Lₓ} |c_{r−mN}|²`, `m ∈ ℤ`, tile `∫_ℝ |c_r|²` (`landau_torus_matched_residue_norm`).

Not covered: the unitary map `L²(T²) → L²(ℝ)^N` itself (surjectivity needs density of the
`C¹` quasi-periodic functions); only the norm identity on `torusSpace` is proved.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open MeasureTheory Set Complex
open scoped ENNReal

noncomputable section

variable {K Lx Ly : ℝ}

private lemma enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Fourier coefficients of a jointly continuous function are continuous in `x`. -/
theorem continuous_modeCoeff {Ly : ℝ} {ψ : ℝ → ℝ → ℂ}
    (hψ : Continuous (Function.uncurry ψ)) (n : ℤ) : Continuous (modeCoeff Ly ψ n) := by
  unfold modeCoeff
  have h : Continuous (Function.uncurry fun (x t : ℝ) => phase (kMode Ly n) t * ψ x t) :=
    ((continuous_phase _).comp continuous_snd).mul hψ
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 Ly

/-- The unnormalized coefficient is `L_y` times Mathlib's Fourier coefficient on `[0, L_y]`. -/
private lemma coeff_eq_fourierCoeffOn {Ly : ℝ} (hLy : 0 < Ly) (g : ℝ → ℂ) (n : ℤ) :
    ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t = (Ly : ℂ) * AddCircle.fourierCoeffOn hLy g n := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hI : ∫ x in (0 : ℝ)..Ly, AddCircle.fourier (-n) (x : AddCircle (Ly - 0)) • g x =
      ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul, kMode, phase]
    have hLc : (Ly : ℂ) ≠ 0 := by exact_mod_cast hLy.ne'
    congr 2
    push_cast
    field_simp
    ring
  have hLc : (Ly : ℂ) ≠ 0 := by exact_mod_cast hLy.ne'
  rw [hI, sub_zero, Complex.real_smul]
  push_cast
  field_simp

/-- Parseval in `y`: for a continuous `Ly`-periodic `g`,
`∑ₙ |∫₀^{Ly} e^{−ik_n t} g(t) dt|² = Ly ∫₀^{Ly} |g|²` (as `ℝ≥0∞`). -/
theorem periodic_parseval {Ly : ℝ} (hLy : 0 < Ly) {g : ℝ → ℂ} (hg : Continuous g)
    (hper : ∀ t, g (t + Ly) = g t) :
    ∑' n : ℤ, ‖∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t‖ₑ ^ 2 =
      ENNReal.ofReal Ly * ∫⁻ t in Ioc (0 : ℝ) Ly, ‖g t‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Ly)).exists_bound_of_continuousOn
    hg.continuousOn
  have hL2 : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) Ly)) :=
    MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
        fun t ht => hC t (Ioc_subset_Icc_self ht)))
  have hS := AddCircle.hasSum_sq_fourierCoeffOn hLy hL2
  have hnorm : ∀ n : ℤ, ‖∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t‖ ^ 2 =
      Ly ^ 2 * ‖AddCircle.fourierCoeffOn hLy g n‖ ^ 2 := by
    intro n
    rw [coeff_eq_fourierCoeffOn hLy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLy.le]
    ring
  have hS' : HasSum (fun n : ℤ => ‖∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * g t‖ ^ 2)
      (Ly * ∫ t in Ioc (0 : ℝ) Ly, ‖g t‖ ^ 2) := by
    have hv : Ly ^ 2 * ((Ly - 0)⁻¹ • ∫ x in (0 : ℝ)..Ly, ‖g x‖ ^ 2) =
        Ly * ∫ t in Ioc (0 : ℝ) Ly, ‖g t‖ ^ 2 := by
      rw [sub_zero, smul_eq_mul, intervalIntegral.integral_of_le hLy.le]
      field_simp
    rw [← hv]
    simp_rw [hnorm]
    exact hS.mul_left _
  have hint : Integrable (fun t => ‖g t‖ ^ 2) (volume.restrict (Ioc (0 : ℝ) Ly)) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hL2
  simp_rw [enorm_sq_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hS'.summable, hS'.tsum_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul hLy.le]

/-- Tonelli and Parseval: the cell norm is `L_y⁻¹` times the sum of the strip norms of all
Fourier coefficients. -/
private lemma cell_lintegral_eq_tsum (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ torusSpace K Lx Ly) :
    ∫⁻ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ₑ ^ 2 =
      ENNReal.ofReal Ly⁻¹ * ∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) Lx, ‖modeCoeff Ly ψ n x‖ₑ ^ 2 := by
  have hc : Continuous (Function.uncurry ψ) := hψ.1.continuous
  have hmeas : Measurable fun p : ℝ × ℝ => ‖ψ p.1 p.2‖ₑ ^ 2 :=
    ((ENNReal.continuous_pow 2).comp (continuous_eNorm.comp hc)).measurable
  have hx : (volume : Measure ℝ).restrict (Icc 0 Lx) = volume.restrict (Ioc 0 Lx) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hy : (volume : Measure ℝ).restrict (Icc 0 Ly) = volume.restrict (Ioc 0 Ly) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [torusCell, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas.aemeasurable, hx, hy]
  have hinner : ∀ x : ℝ, ∫⁻ y in Ioc (0 : ℝ) Ly, ‖ψ x y‖ₑ ^ 2 =
      ENNReal.ofReal Ly⁻¹ * ∑' n : ℤ, ‖modeCoeff Ly ψ n x‖ₑ ^ 2 := by
    intro x
    have hP : ∑' n : ℤ, ‖modeCoeff Ly ψ n x‖ₑ ^ 2 =
        ENNReal.ofReal Ly * ∫⁻ t in Ioc (0 : ℝ) Ly, ‖ψ x t‖ₑ ^ 2 :=
      periodic_parseval hLy (continuous_slice hψ.1 x) (fun t => hψ.2.1 x t)
    rw [hP, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hLy.le), inv_mul_cancel₀ hLy.ne',
      ENNReal.ofReal_one, one_mul]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum]
  intro n
  exact ((ENNReal.continuous_pow 2).comp
    (continuous_eNorm.comp (continuous_modeCoeff hc n))).measurable.aemeasurable

private lemma residue_left_inv (N : ℕ) (hN : 0 < N) (r : Fin N) (m : ℤ) :
    ((r : ℤ) - m * N) % N = r ∧ ((r : ℤ) - m * N) / N = -m := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le _
  have hrN : (r : ℤ) < N := by exact_mod_cast r.isLt
  have hrew : (r : ℤ) - m * N = r + (-m) * N := by ring
  rw [hrew]
  refine ⟨?_, ?_⟩
  · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrN]
  · rw [Int.add_mul_ediv_right _ _ hN0, Int.ediv_eq_zero_of_lt hr0 hrN, zero_add]

/-- Residue and quotient of `n` modulo `N`, in the form `n = r − mN`. -/
private def residueSplit (N : ℕ) (hN : 0 < N) (n : ℤ) : Fin N × ℤ :=
  (⟨(n % N).toNat, by
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 := Int.emod_nonneg n hN0
    have h2 := Int.emod_lt_of_pos n (by exact_mod_cast hN : (0 : ℤ) < N)
    have h3 : ((n % N).toNat : ℤ) < N := by rw [Int.toNat_of_nonneg h1]; exact h2
    exact_mod_cast h3⟩, -(n / N))

/-- `ℤ ≃ Fin N × ℤ` through `n = r − mN`. -/
private def residueEquiv (N : ℕ) (hN : 0 < N) : Fin N × ℤ ≃ ℤ where
  toFun p := (p.1 : ℤ) - p.2 * N
  invFun := residueSplit N hN
  left_inv p := by
    obtain ⟨r, m⟩ := p
    obtain ⟨hmod, hdiv⟩ := residue_left_inv N hN r m
    unfold residueSplit
    refine Prod.ext (Fin.ext ?_) ?_
    · show ((((r : ℤ) - m * N) % N).toNat) = (r : ℕ)
      rw [hmod]; rfl
    · show -(((r : ℤ) - m * N) / N) = m
      rw [hdiv, neg_neg]
  right_inv n := by
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 := Int.emod_nonneg n hN0
    have h2 := Int.emod_add_ediv_mul n N
    show (((n % N).toNat : ℕ) : ℤ) - (-(n / N)) * N = n
    rw [Int.toNat_of_nonneg h1]
    linear_combination h2

/-- Reindex `ℤ` as `Fin N × ℤ` through `n = r − mN`. -/
private lemma tsum_int_eq_sum_residues (N : ℕ) (hN : 0 < N) (F : ℤ → ℝ≥0∞) :
    ∑' n : ℤ, F n = ∑ r : Fin N, ∑' m : ℤ, F ((r : ℤ) - m * N) := by
  calc ∑' n : ℤ, F n = ∑' p : Fin N × ℤ, F (residueEquiv N hN p) :=
        ((residueEquiv N hN).tsum_eq F).symm
    _ = ∑' r : Fin N, ∑' m : ℤ, F ((r : ℤ) - m * N) :=
        tsum_prod (f := fun (r : Fin N) (m : ℤ) => F ((r : ℤ) - m * N))
    _ = ∑ r : Fin N, ∑' m : ℤ, F ((r : ℤ) - m * N) := tsum_fintype _

private lemma modeCoeff_match (hLy : 0 < Ly) (N : ℕ) (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) (j : ℤ) (x : ℝ) :
    modeCoeff Ly ψ (j + (N : ℤ)) (x + Lx) = modeCoeff Ly ψ j x := by
  rw [modeCoeff_shift hLy N hFlux hψ, add_sub_cancel_right]

/-- **Unfolding.** The cell `L²` norm of a magnetic-torus function equals `1/Ly` times the sum,
over the `N` residues, of the full-line `L²` norms of its Fourier coefficients. -/
theorem cell_lintegral_unfold (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) :
    ∫⁻ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ₑ ^ 2 =
      ENNReal.ofReal Ly⁻¹ * ∑ r : Fin N, ∫⁻ x, ‖modeCoeff Ly ψ (r : ℤ) x‖ₑ ^ 2 := by
  rw [cell_lintegral_eq_tsum hLy hψ, tsum_int_eq_sum_residues N hN]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Coelestis.AdvancedQuantum.landau_torus_matched_residue_norm (N : ℤ) Lx hLx
    (modeCoeff Ly ψ) (modeCoeff_match hLy N hFlux hψ) r

/-- The residue coefficients are square integrable on the line. -/
theorem memLp_modeCoeff (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly)
    (r : ℤ) : MemLp (modeCoeff Ly ψ r) 2 volume := by
  have hc : Continuous (Function.uncurry ψ) := hψ.1.continuous
  have hcont := continuous_modeCoeff (Ly := Ly) hc r
  have hcell : ∫⁻ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ₑ ^ 2 < ⊤ := by
    have hI := (integrableOn_cell (Lx := Lx) (Ly := Ly)
      (F := fun p : ℝ × ℝ => ‖ψ p.1 p.2‖ ^ 2) (hc.norm.pow 2)).hasFiniteIntegral
    rw [HasFiniteIntegral] at hI
    simpa only [eNorm_pow, eNorm_norm] using hI
  rw [cell_lintegral_eq_tsum hLy hψ] at hcell
  have hne : ENNReal.ofReal Ly⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.2 hLy
  have hsum : ∑' n : ℤ, ∫⁻ x in Ioc (0 : ℝ) Lx, ‖modeCoeff Ly ψ n x‖ₑ ^ 2 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    rw [h, ENNReal.mul_top hne] at hcell
    exact lt_irrefl _ hcell
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective fun m : ℤ => r - m * N := by
    intro a b hab
    have : a * N = b * N := by simp only at hab; linarith
    exact mul_right_cancel₀ hN0 this
  have hline : ∫⁻ x, ‖modeCoeff Ly ψ r x‖ₑ ^ 2 < ⊤ := by
    rw [← Coelestis.AdvancedQuantum.landau_torus_matched_residue_norm (N : ℤ) Lx hLx
      (modeCoeff Ly ψ) (modeCoeff_match hLy N hFlux hψ) r]
    exact lt_of_le_of_lt (tsum_comp_le_tsum_of_injective hinj
      (fun n : ℤ => ∫⁻ x in Ioc (0 : ℝ) Lx, ‖modeCoeff Ly ψ n x‖ₑ ^ 2)) hsum
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  simpa only [enorm_sq_eq] using hline

/-- Bochner form of the unfolding identity. -/
theorem cell_integral_norm_sq_unfold (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ torusSpace K Lx Ly) :
    ∫ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ ^ 2 =
      Ly⁻¹ * ∑ r : Fin N, ∫ x, ‖modeCoeff Ly ψ (r : ℤ) x‖ ^ 2 := by
  have hc : Continuous (Function.uncurry ψ) := hψ.1.continuous
  have hint_cell : IntegrableOn (fun p : ℝ × ℝ => ‖ψ p.1 p.2‖ ^ 2) (torusCell Lx Ly) :=
    integrableOn_cell (hc.norm.pow 2)
  have hint_r : ∀ r : ℤ, Integrable (fun x => ‖modeCoeff Ly ψ r x‖ ^ 2) := fun r =>
    (memLp_two_iff_integrable_sq_norm (continuous_modeCoeff hc r).aestronglyMeasurable).1
      (memLp_modeCoeff hLx hLy N hN hFlux hψ r)
  have h := cell_lintegral_unfold hLx hLy N hN hFlux hψ
  have hL : ∫⁻ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ₑ ^ 2 =
      ENNReal.ofReal (∫ p in torusCell Lx Ly, ‖ψ p.1 p.2‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_cell
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [enorm_sq_eq]
  have hR : ∀ r : ℤ, ∫⁻ x, ‖modeCoeff Ly ψ r x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x, ‖modeCoeff Ly ψ r x‖ ^ 2) := by
    intro r
    rw [ofReal_integral_eq_lintegral_ofReal (hint_r r)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [enorm_sq_eq]
  have hnn : ∀ r : ℤ, 0 ≤ ∫ x, ‖modeCoeff Ly ψ r x‖ ^ 2 :=
    fun r => integral_nonneg fun _ => sq_nonneg _
  simp_rw [hR] at h
  rw [hL, ← ENNReal.ofReal_sum_of_nonneg (f := fun r : Fin N => ∫ x, ‖modeCoeff Ly ψ (r : ℤ) x‖ ^ 2)
    (fun r _ => hnn r),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hLy.le)] at h
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ ?_).1 h
  · exact setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  · exact mul_nonneg (inv_nonneg.2 hLy.le) (Finset.sum_nonneg fun r _ => hnn (r : ℤ))

end

end Coelestis.ParticlePhysics
