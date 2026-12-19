import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# CP-19 · Berlin–Kac spherical constraint: soft-shell Laplace estimate in finite volume

**Theory.** In the Berlin–Kac spherical model the spins `s : ι → ℝ` satisfy
`∑ i, s i ^ 2 = N` with `N = card ι`, and the partition function integrates
`exp ((1/2) sᵀ A s)` over that constraint, where `A` is the real symmetric coupling
matrix with the inverse temperature absorbed (think `A = β J`). The Lagrange-multiplier
treatment replaces the constraint by a Gaussian with precision `z - A`, giving the
saddle (Gaussian) action
`Φ(z) = z N / 2 + ∑ i, log (2π / (z - λᵢ)) / 2`,
where `λᵢ` are the eigenvalues of `A`, at the saddle `∑ i, (z - λᵢ)⁻¹ = N`.

**Version proved.** Finite `N`, no thermodynamic limit, and the *soft* (thin-shell)
constraint `N (1 - δ) ≤ ‖s‖² ≤ N (1 + δ)` with Lebesgue measure on `ι → ℝ`,
not the surface measure on the sphere `‖s‖² = N`. For this shell integral
`Z_δ = ∫_{shell} exp ((1/2) sᵀ A s) ds` we prove:

* `berlinKacShellPartition_le` (exponential tilt): for every `z` above every eigenvalue
  and every `δ`, `Z_δ ≤ exp (|z| N δ / 2) · exp Φ(z)`;
* `berlinKacShellPartition_ge` (concentration at the saddle): if `∑ (z - λᵢ)⁻¹ = N`,
  `0 < m ≤ z - λᵢ` for all `i` and `0 ≤ δ ≤ 1`, then
  `(1 - 2 exp (-δ² m N / 16)) · exp (-|z| N δ / 2) · exp Φ(z) ≤ Z_δ`;
* `berlinKacShellPartition_log_near_action`: when `4 exp (-δ² m N / 16) ≤ 1`,
  `|log Z_δ - Φ(z)| ≤ |z| N δ / 2 + log 2`. Dividing by `N`, the per-site
  log-partition function equals `Φ(z)/N` up to `|z| δ / 2 + (log 2)/N`, which is
  `o(1)` for any choice `δ = δ_N → 0` with `δ_N² N → ∞` and the gap `m` bounded below;
* `berlinKacShell_matrix_eq`: for a real symmetric matrix `A`, the shell integral of
  `exp ((1/2) sᵀ A s)` equals the diagonal one with couplings `hA.eigenvalues`
  (orthogonal change of variables);
* `berlinKacShell_matrix_le`: the matrix-form upper bound with the Gaussian factor
  `√((2π)^N / det (z • 1 - A))`;
* `berlinKacShell_matrix_log_near_action`: the matrix form of the two-sided estimate.

**Proof sketch.** On the shell `exp (z ‖s‖² / 2)` lies within `exp (± |z| N δ / 2)` of
`exp (z N / 2)`, and `exp ((1/2) sᵀ A s) = exp (z ‖s‖² / 2) · exp (-(1/2) sᵀ (z - A) s)`.
The Gaussian integral factorizes over coordinates (Fubini on `ι → ℝ`) into
`∏ √(2π / (z - λᵢ))`. For the lower bound the Gaussian mass outside the shell is bounded
by exponential Chebyshev (Chernoff) estimates with tilt `t = δ m / 4`, i.e. by Gaussian
integrals with precisions `z - λᵢ ∓ t`; the elementary inequalities
`1/(1-u) ≤ 1 + u + 2u²` (`0 ≤ u ≤ 1/2`) and `1/(1+u) ≤ 1 - u + u²` (`u ≥ 0`), together with
`∑ (z - λᵢ)⁻² ≤ N / m`, bound each tail by `exp (-δ² m N / 16)` times the full Gaussian mass.

**Assumptions.** `ι` finite; `A` real symmetric (`Matrix.IsHermitian` over `ℝ`); the
multiplier `z` strictly above every eigenvalue; for the lower bound, `z` solves the
saddle equation and `m > 0` is a lower bound on `z - λᵢ`.

**Not covered.** The hard constraint (surface integral over the sphere `‖s‖² = N`) and its
relation to the shell integral; existence of the saddle (see `BerlinKacFiniteSaddle`);
the thermodynamic limit `N → ∞` on `ℤ^d`, the free energy, and the `d > 2` transition.
In particular, when the gap `m` closes (condensed phase) the lower bound degenerates.

Catalogue: CP-19 (infrastructure).
-/

open MeasureTheory Real Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Soft spherical shell `N (1 - δ) ≤ ‖s‖² ≤ N (1 + δ)` with `N = card ι`. -/
def berlinKacShell (ι : Type*) [Fintype ι] (δ : ℝ) : Set (ι → ℝ) :=
  {s | (Fintype.card ι : ℝ) * (1 - δ) ≤ ∑ i, s i ^ 2 ∧
    ∑ i, s i ^ 2 ≤ (Fintype.card ι : ℝ) * (1 + δ)}

/-- Shell partition integral `∫_{shell} exp ((1/2) ∑ i, lam i * s i ^ 2) ds` with diagonal
couplings `lam` (the eigenvalues of the coupling matrix). -/
noncomputable def berlinKacShellPartition {ι : Type*} [Fintype ι] (lam : ι → ℝ) (δ : ℝ) : ℝ :=
  ∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2)

/-- Gaussian (saddle) action `z N / 2 + ∑ i, log (2π / (z - lam i)) / 2`: the logarithm of
`exp (z N / 2) · ∫ exp (-(1/2) ∑ (z - lam i) s i ²) ds`. -/
noncomputable def berlinKacGaussianAction {ι : Type*} [Fintype ι] (lam : ι → ℝ) (z : ℝ) : ℝ :=
  z * (Fintype.card ι : ℝ) / 2 + ∑ i, Real.log (2 * π / (z - lam i)) / 2

/-- Unnormalized centred Gaussian weight with diagonal precision `a`. -/
private noncomputable def gaussW {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(1 / 2) * ∑ i, a i * x i ^ 2)

private lemma gaussW_eq_prod {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) :
    gaussW a x = ∏ i, Real.exp (-(a i / 2) * x i ^ 2) := by
  rw [gaussW, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma gaussW_integrable {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (gaussW a) := by
  have h : Integrable (fun x : ι → ℝ => ∏ i, Real.exp (-(a i / 2) * x i ^ 2))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun i (y : ℝ) => Real.exp (-(a i / 2) * y ^ 2))
      (fun i => integrable_exp_neg_mul_sq (by linarith [ha i]))
  have hfun : gaussW a = fun x : ι → ℝ => ∏ i, Real.exp (-(a i / 2) * x i ^ 2) :=
    funext (gaussW_eq_prod a)
  rw [hfun]
  exact h

private lemma gaussW_integral {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∫ x, gaussW a x = ∏ i, Real.sqrt (2 * π / a i) := by
  simp_rw [gaussW_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun i (y : ℝ) => Real.exp (-(a i / 2) * y ^ 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_gaussian]
  congr 1
  have := ha i
  field_simp

private lemma gaussW_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) : 0 ≤ gaussW a x :=
  (Real.exp_pos _).le

private lemma gaussW_continuous {ι : Type*} [Fintype ι] (a : ι → ℝ) : Continuous (gaussW a) := by
  unfold gaussW; fun_prop

/-- Exponential tilt: shifting all precisions by `s` multiplies by `exp (s q / 2)`. -/
private lemma gaussW_shift {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : ℝ) (x : ι → ℝ) :
    gaussW (fun i => a i - s) x = Real.exp (s * (∑ i, x i ^ 2) / 2) * gaussW a x := by
  rw [gaussW, gaussW, ← Real.exp_add]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma sqrt_factor_upper (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (htc : t ≤ c / 2) :
    Real.sqrt (2 * π / (c - t)) ≤
      Real.sqrt (2 * π / c) * Real.exp ((t / c + 2 * (t ^ 2 / c ^ 2)) / 2) := by
  rw [Real.exp_half, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hct : 0 < c - t := by linarith
  have hexp := Real.add_one_le_exp (t / c + 2 * (t ^ 2 / c ^ 2))
  have hpi : 0 < 2 * π := by positivity
  calc 2 * π / (c - t) ≤ 2 * π / c * (t / c + 2 * (t ^ 2 / c ^ 2) + 1) := by
        rw [div_le_iff₀ hct]
        have key : 1 ≤ (t / c + 2 * (t ^ 2 / c ^ 2) + 1) * ((c - t) / c) := by
          have hu : t / c ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
          have hu0 : 0 ≤ t / c := div_nonneg ht hc.le
          have e1 : (c - t) / c = 1 - t / c := by field_simp
          have e2 : t ^ 2 / c ^ 2 = (t / c) ^ 2 := by rw [div_pow]
          rw [e1, e2]
          nlinarith [mul_nonneg (sq_nonneg (t / c)) (by linarith : 0 ≤ 1 - 2 * (t / c))]
        calc 2 * π = 2 * π * 1 := by ring
          _ ≤ 2 * π * ((t / c + 2 * (t ^ 2 / c ^ 2) + 1) * ((c - t) / c)) :=
              mul_le_mul_of_nonneg_left key hpi.le
          _ = 2 * π / c * (t / c + 2 * (t ^ 2 / c ^ 2) + 1) * (c - t) := by
              field_simp
    _ ≤ 2 * π / c * Real.exp (t / c + 2 * (t ^ 2 / c ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma sqrt_factor_lower (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    Real.sqrt (2 * π / (c + t)) ≤
      Real.sqrt (2 * π / c) * Real.exp ((-(t / c) + t ^ 2 / c ^ 2) / 2) := by
  rw [Real.exp_half, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hct : 0 < c + t := by linarith
  have hexp := Real.add_one_le_exp (-(t / c) + t ^ 2 / c ^ 2)
  have hpi : 0 < 2 * π := by positivity
  calc 2 * π / (c + t) ≤ 2 * π / c * (-(t / c) + t ^ 2 / c ^ 2 + 1) := by
        rw [div_le_iff₀ hct]
        have key : 1 ≤ (-(t / c) + t ^ 2 / c ^ 2 + 1) * ((c + t) / c) := by
          have hu0 : 0 ≤ t / c := div_nonneg ht hc.le
          have e1 : (c + t) / c = 1 + t / c := by field_simp
          have e2 : t ^ 2 / c ^ 2 = (t / c) ^ 2 := by rw [div_pow]
          rw [e1, e2]
          nlinarith [pow_nonneg hu0 3]
        calc 2 * π = 2 * π * 1 := by ring
          _ ≤ 2 * π * ((-(t / c) + t ^ 2 / c ^ 2 + 1) * ((c + t) / c)) :=
              mul_le_mul_of_nonneg_left key hpi.le
          _ = 2 * π / c * (-(t / c) + t ^ 2 / c ^ 2 + 1) * (c + t) := by
              field_simp
    _ ≤ 2 * π / c * Real.exp (-(t / c) + t ^ 2 / c ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)


lemma berlinKacShell_measurable (ι : Type*) [Fintype ι] (δ : ℝ) :
    MeasurableSet (berlinKacShell ι δ) := by
  have hq : Continuous fun s : ι → ℝ => ∑ i, s i ^ 2 := by fun_prop
  exact (measurableSet_le continuous_const.measurable hq.measurable).inter
    (measurableSet_le hq.measurable continuous_const.measurable)

lemma exp_gaussianAction {ι : Type*} [Fintype ι] (lam : ι → ℝ) (z : ℝ)
    (hz : ∀ i, lam i < z) :
    Real.exp (berlinKacGaussianAction lam z) =
      Real.exp (z * (Fintype.card ι : ℝ) / 2) * ∏ i, Real.sqrt (2 * π / (z - lam i)) := by
  rw [berlinKacGaussianAction, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < 2 * π / (z - lam i) := div_pos (by positivity) (by linarith [hz i])
  rw [Real.exp_half, Real.exp_log hpos]

private lemma integrand_eq {ι : Type*} [Fintype ι] (lam : ι → ℝ) (z : ℝ) (s : ι → ℝ) :
    Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2) =
      Real.exp (z * (∑ i, s i ^ 2) / 2) * gaussW (fun i => z - lam i) s := by
  rw [gaussW, ← Real.exp_add]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma shell_tilt_bounds {ι : Type*} [Fintype ι] (δ z : ℝ) (s : ι → ℝ)
    (hs : s ∈ berlinKacShell ι δ) :
    z * (Fintype.card ι : ℝ) / 2 - |z| * (Fintype.card ι : ℝ) * δ / 2 ≤
        z * (∑ i, s i ^ 2) / 2 ∧
      z * (∑ i, s i ^ 2) / 2 ≤
        z * (Fintype.card ι : ℝ) / 2 + |z| * (Fintype.card ι : ℝ) * δ / 2 := by
  obtain ⟨h1, h2⟩ := hs
  set N : ℝ := (Fintype.card ι : ℝ)
  set q : ℝ := ∑ i, s i ^ 2
  have hab : |q - N| ≤ N * δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : |z * (q - N)| ≤ |z| * (N * δ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hab (abs_nonneg z)
  have := abs_le.mp hmul
  constructor <;> nlinarith [this.1, this.2]

/-- **Upper bound (exponential tilt).** For any multiplier `z` above every coupling, the shell
integral is at most `exp (|z| N δ / 2)` times the exponential of the Gaussian action. -/
theorem berlinKacShellPartition_le {ι : Type*} [Fintype ι] (lam : ι → ℝ) (δ z : ℝ)
    (hz : ∀ i, lam i < z) :
    berlinKacShellPartition lam δ ≤
      Real.exp (|z| * (Fintype.card ι : ℝ) * δ / 2) *
        Real.exp (berlinKacGaussianAction lam z) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set c : ι → ℝ := fun i => z - lam i
  have hc : ∀ i, 0 < c i := fun i => by simp only [c]; linarith [hz i]
  set K : ℝ := Real.exp (z * N / 2 + |z| * N * δ / 2)
  have hS := berlinKacShell_measurable ι δ
  have hg := gaussW_integrable c hc
  have hpt : ∀ s ∈ berlinKacShell ι δ,
      Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2) ≤ K * gaussW c s := by
    intro s hs
    rw [integrand_eq lam z s]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (shell_tilt_bounds δ z s hs).2)
      (gaussW_nonneg c s)
  have hKg : IntegrableOn (fun s => K * gaussW c s) (berlinKacShell ι δ) :=
    (hg.const_mul K).integrableOn
  have hf : IntegrableOn (fun s : ι → ℝ => Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2))
      (berlinKacShell ι δ) := by
    refine Integrable.mono' hKg ?_ ?_
    · exact (by fun_prop : Continuous fun s : ι → ℝ =>
        Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem hS fun s hs => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpt s hs
  calc berlinKacShellPartition lam δ
      ≤ ∫ s in berlinKacShell ι δ, K * gaussW c s := setIntegral_mono_on hf hKg hS hpt
    _ = K * ∫ s in berlinKacShell ι δ, gaussW c s := integral_const_mul K _
    _ ≤ K * ∫ s, gaussW c s := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_le_integral hg (Filter.Eventually.of_forall (gaussW_nonneg c))
    _ = Real.exp (|z| * N * δ / 2) * Real.exp (berlinKacGaussianAction lam z) := by
        rw [gaussW_integral c hc, exp_gaussianAction lam z hz]
        simp only [K, c, N, Real.exp_add]
        ring


private lemma inv_sq_sum_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (m : ℝ) (hm : 0 < m)
    (hcm : ∀ i, m ≤ c i) : m * ∑ i, (c i)⁻¹ ^ 2 ≤ ∑ i, (c i)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hc : 0 < c i := hm.trans_le (hcm i)
  have h1 : m * (c i)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hc]; exact hcm i
  have h2 : 0 ≤ (c i)⁻¹ := (inv_pos.mpr hc).le
  nlinarith

lemma upper_tail_ratio {ι : Type*} [Fintype ι] (c : ι → ℝ) (m δ : ℝ) (hm : 0 < m)
    (hcm : ∀ i, m ≤ c i) (hsum : ∑ i, (c i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-(δ * m / 4) * (Fintype.card ι : ℝ) * (1 + δ) / 2) *
        ∏ i, Real.sqrt (2 * π / (c i - δ * m / 4)) ≤
      Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) *
        ∏ i, Real.sqrt (2 * π / c i) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set t : ℝ := δ * m / 4
  have ht0 : 0 ≤ t := by positivity
  have hc : ∀ i, 0 < c i := fun i => hm.trans_le (hcm i)
  have hprod : ∏ i, Real.sqrt (2 * π / (c i - t)) ≤
      ∏ i, (Real.sqrt (2 * π / c i) *
        Real.exp ((t / c i + 2 * (t ^ 2 / c i ^ 2)) / 2)) := by
    refine Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => ?_
    exact sqrt_factor_upper (c i) t (hc i) ht0 (by
      have := hcm i; simp only [t]; nlinarith)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
  have hexpsum : ∑ i, (t / c i + 2 * (t ^ 2 / c i ^ 2)) / 2 =
      (t * ∑ i, (c i)⁻¹ + 2 * t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring
  rw [hexpsum, hsum] at hprod
  have hS2 := inv_sq_sum_le c m hm hcm
  rw [hsum] at hS2
  have hS2' : 0 ≤ ∑ i, (c i)⁻¹ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : Real.exp (-t * N * (1 + δ) / 2) *
      Real.exp ((t * N + 2 * t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2) ≤
      Real.exp (-(δ ^ 2 * m * N / 16)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    simp only [t]
    nlinarith [mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ δ ^ 2 * m)]
  calc Real.exp (-t * N * (1 + δ) / 2) * ∏ i, Real.sqrt (2 * π / (c i - t))
      ≤ Real.exp (-t * N * (1 + δ) / 2) * ((∏ i, Real.sqrt (2 * π / c i)) *
          Real.exp ((t * N + 2 * t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = (Real.exp (-t * N * (1 + δ) / 2) *
          Real.exp ((t * N + 2 * t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2)) *
          ∏ i, Real.sqrt (2 * π / c i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp
          (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)

lemma lower_tail_ratio {ι : Type*} [Fintype ι] (c : ι → ℝ) (m δ : ℝ) (hm : 0 < m)
    (hcm : ∀ i, m ≤ c i) (hsum : ∑ i, (c i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) :
    Real.exp ((δ * m / 4) * (Fintype.card ι : ℝ) * (1 - δ) / 2) *
        ∏ i, Real.sqrt (2 * π / (c i + δ * m / 4)) ≤
      Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) *
        ∏ i, Real.sqrt (2 * π / c i) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set t : ℝ := δ * m / 4
  have ht0 : 0 ≤ t := by positivity
  have hc : ∀ i, 0 < c i := fun i => hm.trans_le (hcm i)
  have hprod : ∏ i, Real.sqrt (2 * π / (c i + t)) ≤
      ∏ i, (Real.sqrt (2 * π / c i) *
        Real.exp ((-(t / c i) + t ^ 2 / c i ^ 2) / 2)) := by
    refine Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => ?_
    exact sqrt_factor_lower (c i) t (hc i) ht0
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
  have hexpsum : ∑ i, (-(t / c i) + t ^ 2 / c i ^ 2) / 2 =
      (-(t * ∑ i, (c i)⁻¹) + t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring
  rw [hexpsum, hsum] at hprod
  have hS2 := inv_sq_sum_le c m hm hcm
  rw [hsum] at hS2
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hexp : Real.exp (t * N * (1 - δ) / 2) *
      Real.exp ((-(t * N) + t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2) ≤
      Real.exp (-(δ ^ 2 * m * N / 16)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    simp only [t]
    nlinarith [mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ δ ^ 2 * m),
      mul_nonneg (mul_nonneg (sq_nonneg δ) hm.le) hN]
  calc Real.exp (t * N * (1 - δ) / 2) * ∏ i, Real.sqrt (2 * π / (c i + t))
      ≤ Real.exp (t * N * (1 - δ) / 2) * ((∏ i, Real.sqrt (2 * π / c i)) *
          Real.exp ((-(t * N) + t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = (Real.exp (t * N * (1 - δ) / 2) *
          Real.exp ((-(t * N) + t ^ 2 * ∑ i, (c i)⁻¹ ^ 2) / 2)) *
          ∏ i, Real.sqrt (2 * π / c i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp
          (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)


/-- Off the shell, the Gaussian weight is dominated by the two exponentially tilted weights. -/
private lemma gaussW_le_tilts {ι : Type*} [Fintype ι] (c : ι → ℝ) (δ t : ℝ) (ht : 0 ≤ t)
    (s : ι → ℝ) (hs : s ∉ berlinKacShell ι δ) :
    gaussW c s ≤
      Real.exp (-t * (Fintype.card ι : ℝ) * (1 + δ) / 2) * gaussW (fun i => c i - t) s +
        Real.exp (t * (Fintype.card ι : ℝ) * (1 - δ) / 2) * gaussW (fun i => c i + t) s := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set q : ℝ := ∑ i, s i ^ 2
  have hplus : (fun i => c i + t) = fun i => c i - (-t) := by funext i; ring
  rw [hplus, gaussW_shift c t s, gaussW_shift c (-t) s]
  have hg := gaussW_nonneg c s
  have hA : 0 ≤ Real.exp (-t * N * (1 + δ) / 2) * (Real.exp (t * q / 2) * gaussW c s) := by
    positivity
  have hB : 0 ≤ Real.exp (t * N * (1 - δ) / 2) * (Real.exp (-t * q / 2) * gaussW c s) := by
    positivity
  simp only [berlinKacShell, Set.mem_ofPred_eq, not_and_or, not_le] at hs
  rcases hs with hlow | hhigh
  · have : gaussW c s ≤
        Real.exp (t * N * (1 - δ) / 2) * (Real.exp (-t * q / 2) * gaussW c s) := by
      rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left hg (Real.one_le_exp ?_)
      have : t * (q - N * (1 - δ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
      linarith
    linarith
  · have : gaussW c s ≤
        Real.exp (-t * N * (1 + δ) / 2) * (Real.exp (t * q / 2) * gaussW c s) := by
      rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left hg (Real.one_le_exp ?_)
      have : 0 ≤ t * (q - N * (1 + δ)) := mul_nonneg ht (by linarith)
      linarith
    linarith

/-- **Lower bound at the saddle.** If `z` solves `∑ (z - lam i)⁻¹ = N` with every gap
`z - lam i ≥ m > 0` and `0 ≤ δ ≤ 1`, the shell captures all but `2 exp (-δ² m N / 16)` of
the Gaussian mass, up to the factor `exp (-|z| N δ / 2)`. -/
theorem berlinKacShellPartition_ge {ι : Type*} [Fintype ι] (lam : ι → ℝ) (δ z m : ℝ)
    (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - 2 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16))) *
        Real.exp (-(|z| * (Fintype.card ι : ℝ) * δ / 2)) *
        Real.exp (berlinKacGaussianAction lam z) ≤
      berlinKacShellPartition lam δ := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set c : ι → ℝ := fun i => z - lam i
  have hc : ∀ i, 0 < c i := fun i => hm.trans_le (hgap i)
  have hz : ∀ i, lam i < z := fun i => by have := hc i; simp only [c] at this; linarith
  set t : ℝ := δ * m / 4
  have ht0 : 0 ≤ t := by positivity
  have hcm : ∀ i, 0 < c i - t := fun i => by
    have := hgap i; simp only [c, t]; nlinarith
  have hcp : ∀ i, 0 < c i + t := fun i => by linarith [hc i]
  set K : ℝ := Real.exp (z * N / 2 - |z| * N * δ / 2)
  set e : ℝ := Real.exp (-(δ ^ 2 * m * N / 16))
  set G : ℝ := ∏ i, Real.sqrt (2 * π / c i)
  have hS := berlinKacShell_measurable ι δ
  have hg := gaussW_integrable c hc
  have hg1 := gaussW_integrable (fun i => c i - t) hcm
  have hg2 := gaussW_integrable (fun i => c i + t) hcp
  set e1 : ℝ := Real.exp (-t * N * (1 + δ) / 2)
  set e2 : ℝ := Real.exp (t * N * (1 - δ) / 2)
  have hh : Integrable fun s => e1 * gaussW (fun i => c i - t) s +
      e2 * gaussW (fun i => c i + t) s := (hg1.const_mul e1).add (hg2.const_mul e2)
  -- pointwise lower bound on the shell
  have hpt : ∀ s ∈ berlinKacShell ι δ,
      K * gaussW c s ≤ Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2) := by
    intro s hs
    rw [integrand_eq lam z s]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussW_nonneg c s)
    exact (shell_tilt_bounds δ z s hs).1
  -- integrability of the integrand on the shell (bounded by a Gaussian)
  set K' : ℝ := Real.exp (z * N / 2 + |z| * N * δ / 2)
  have hKg : IntegrableOn (fun s => K * gaussW c s) (berlinKacShell ι δ) :=
    (hg.const_mul K).integrableOn
  have hf : IntegrableOn (fun s : ι → ℝ => Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2))
      (berlinKacShell ι δ) := by
    refine Integrable.mono' (hg.const_mul K').integrableOn ?_ ?_
    · exact (by fun_prop : Continuous fun s : ι → ℝ =>
        Real.exp ((1 / 2) * ∑ i, lam i * s i ^ 2)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem hS fun s hs => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), integrand_eq lam z s]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (shell_tilt_bounds δ z s hs).2)
        (gaussW_nonneg c s)
  -- the complement of the shell carries little Gaussian mass
  have hcompl : ∫ s in (berlinKacShell ι δ)ᶜ, gaussW c s ≤ 2 * e * G := by
    calc ∫ s in (berlinKacShell ι δ)ᶜ, gaussW c s
        ≤ ∫ s in (berlinKacShell ι δ)ᶜ, (e1 * gaussW (fun i => c i - t) s +
            e2 * gaussW (fun i => c i + t) s) :=
          setIntegral_mono_on hg.integrableOn hh.integrableOn hS.compl
            fun s hs => gaussW_le_tilts c δ t ht0 s hs
      _ ≤ ∫ s, (e1 * gaussW (fun i => c i - t) s + e2 * gaussW (fun i => c i + t) s) :=
          setIntegral_le_integral hh (Filter.Eventually.of_forall fun s => by
            have := gaussW_nonneg (fun i => c i - t) s
            have := gaussW_nonneg (fun i => c i + t) s
            positivity)
      _ = e1 * ∏ i, Real.sqrt (2 * π / (c i - t)) +
            e2 * ∏ i, Real.sqrt (2 * π / (c i + t)) := by
          rw [integral_add (hg1.const_mul e1) (hg2.const_mul e2), integral_const_mul,
            integral_const_mul, gaussW_integral _ hcm, gaussW_integral _ hcp]
      _ ≤ e * G + e * G := add_le_add
          (upper_tail_ratio c m δ hm hgap hsaddle hδ0 hδ1)
          (lower_tail_ratio c m δ hm hgap hsaddle hδ0)
      _ = 2 * e * G := by ring
  have hsplit := integral_add_compl hS hg
  rw [gaussW_integral c hc] at hsplit
  have hshell : G - 2 * e * G ≤ ∫ s in berlinKacShell ι δ, gaussW c s := by
    simp only [G] at hcompl ⊢; linarith
  have hK : 0 ≤ K := (Real.exp_pos _).le
  calc (1 - 2 * e) * Real.exp (-(|z| * N * δ / 2)) * Real.exp (berlinKacGaussianAction lam z)
      = K * (G - 2 * e * G) := by
        rw [exp_gaussianAction lam z hz]
        simp only [K, G, c]
        rw [show z * N / 2 - |z| * N * δ / 2 = -(|z| * N * δ / 2) + z * N / 2 by ring,
          Real.exp_add]
        ring
    _ ≤ K * ∫ s in berlinKacShell ι δ, gaussW c s := mul_le_mul_of_nonneg_left hshell hK
    _ = ∫ s in berlinKacShell ι δ, K * gaussW c s := (integral_const_mul K _).symm
    _ ≤ berlinKacShellPartition lam δ := setIntegral_mono_on hKg hf hS hpt


/-- **Two-sided logarithmic estimate.** Under the saddle hypotheses and
`4 exp (-δ² m N / 16) ≤ 1`, the log shell integral equals the Gaussian action up to
`|z| N δ / 2 + log 2`. -/
theorem berlinKacShellPartition_log_near_action {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    (δ z m : ℝ) (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (berlinKacShellPartition lam δ) - berlinKacGaussianAction lam z| ≤
      |z| * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set A : ℝ := berlinKacGaussianAction lam z
  set a : ℝ := |z| * N * δ / 2
  set Z : ℝ := berlinKacShellPartition lam δ
  have hz : ∀ i, lam i < z := fun i => by linarith [hgap i]
  have hup := berlinKacShellPartition_le lam δ z hz
  have hlow := berlinKacShellPartition_ge lam δ z m hm hgap hsaddle hδ0 hδ1
  have hhalf : (1 / 2 : ℝ) * Real.exp (-a + A - Real.log 2 + Real.log 2) ≤ Z := by
    rw [show -a + A - Real.log 2 + Real.log 2 = -a + A by ring, Real.exp_add]
    refine le_trans ?_ hlow
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hhalf
  have hlow' : Real.exp (-a + A - Real.log 2) ≤ Z := by linarith
  have hZ : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hlow'
  have h1 : -a + A - Real.log 2 ≤ Real.log Z := by
    rw [← Real.exp_le_exp, Real.exp_log hZ]; exact hlow'
  have h2 : Real.log Z ≤ a + A := by
    rw [← Real.exp_le_exp, Real.exp_log hZ, Real.exp_add]; exact hup
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- Orthogonal matrices preserve the Euclidean dot product. -/
lemma orth_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (y w : ι → ℝ) : (U *ᵥ y) ⬝ᵥ (U *ᵥ w) = y ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- **Diagonalisation.** For a real symmetric coupling matrix the shell integral equals the
diagonal shell integral with the eigenvalues as couplings. -/
theorem berlinKacShell_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ : ℝ) :
    ∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * (s ⬝ᵥ (A *ᵥ s))) =
      berlinKacShellPartition hA.eigenvalues δ := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    simp [U, hstar]
  have hdet : |U.det| = 1 := by
    have h := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have : |U.det| * |U.det| = 1 := by rw [← abs_mul, h, abs_one]
    nlinarith [abs_nonneg U.det]
  have hmeasU : Measurable fun y : ι → ℝ => U *ᵥ y :=
    (Matrix.mulVecLin U).continuous_of_finiteDimensional.measurable
  have hmeasUT : Measurable fun y : ι → ℝ => Uᵀ *ᵥ y :=
    (Matrix.mulVecLin Uᵀ).continuous_of_finiteDimensional.measurable
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      left_inv := fun y => by simp [Matrix.mulVec_mulVec, hUU]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, hUU']
      measurable_toFun := hmeasU
      measurable_invFun := hmeasUT }
  have hdet0 : U.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; exact zero_ne_one hdet
  have hmp : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet0
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  have hS := berlinKacShell_measurable ι δ
  have hnorm : ∀ y : ι → ℝ, ∑ i, (U *ᵥ y) i ^ 2 = ∑ i, y i ^ 2 := by
    intro y
    have := orth_dot U hUU y y
    simpa [dotProduct, sq] using this
  have hquad : ∀ y : ι → ℝ, (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) = ∑ i, hA.eigenvalues i * y i ^ 2 := by
    intro y
    have h1 : A *ᵥ (U *ᵥ y) = U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
      calc A *ᵥ (U *ᵥ y) = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ (U *ᵥ y) := by
            rw [← hspec]
        _ = U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
              Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [h1, orth_dot U hUU]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmem : ∀ y : ι → ℝ, (U *ᵥ y ∈ berlinKacShell ι δ) ↔ y ∈ berlinKacShell ι δ := by
    intro y; simp only [berlinKacShell, Set.mem_ofPred_eq, hnorm]
  rw [berlinKacShellPartition, ← integral_indicator hS, ← integral_indicator hS,
    ← hmp.integral_comp']
  congr 1
  funext y
  change (berlinKacShell ι δ).indicator _ (U *ᵥ y) = _
  by_cases hy : y ∈ berlinKacShell ι δ
  · rw [Set.indicator_of_mem ((hmem y).2 hy), Set.indicator_of_mem hy, hquad]
  · rw [Set.indicator_of_notMem (fun h => hy ((hmem y).1 h)), Set.indicator_of_notMem hy]


lemma det_shift_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (z : ℝ) :
    (z • (1 : Matrix ι ι ℝ) - A).det = ∏ i, (z - hA.eigenvalues i) := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    simp [U, hstar]
  have hconj : z • (1 : Matrix ι ι ℝ) - A =
      U * Matrix.diagonal (fun i => z - hA.eigenvalues i) * Uᵀ := by
    have hd : Matrix.diagonal (fun i => z - hA.eigenvalues i) =
        z • (1 : Matrix ι ι ℝ) - Matrix.diagonal hA.eigenvalues := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    calc z • (1 : Matrix ι ι ℝ) - A
        = z • (1 : Matrix ι ι ℝ) - U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
          rw [← hspec]
      _ = U * Matrix.diagonal (fun i => z - hA.eigenvalues i) * Uᵀ := by
          rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, hUU']
  have hdet : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  linear_combination (∏ i, (z - hA.eigenvalues i)) * hdet

/-- **Upper bound, matrix form.** -/
theorem berlinKacShell_matrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ z : ℝ) (hz : ∀ i, hA.eigenvalues i < z) :
    ∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * (s ⬝ᵥ (A *ᵥ s))) ≤
      Real.exp (|z| * (Fintype.card ι : ℝ) * δ / 2) *
        Real.exp (z * (Fintype.card ι : ℝ) / 2) *
        Real.sqrt ((2 * π) ^ Fintype.card ι / (z • (1 : Matrix ι ι ℝ) - A).det) := by
  rw [berlinKacShell_matrix_eq A hA δ]
  refine (berlinKacShellPartition_le hA.eigenvalues δ z hz).trans (le_of_eq ?_)
  rw [exp_gaussianAction _ z hz, det_shift_eq_prod A hA z, ← mul_assoc]
  congr 1
  rw [← Real.sqrt_prod _ fun i _ => (div_pos (by positivity)
    (by linarith [hz i])).le, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

/-- **Two-sided logarithmic estimate, matrix form.** -/
theorem berlinKacShell_matrix_log_near_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (δ z m : ℝ) (hm : 0 < m)
    (hgap : ∀ i, m ≤ z - hA.eigenvalues i)
    (hsaddle : ∑ i, (z - hA.eigenvalues i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (∫ s in berlinKacShell ι δ, Real.exp ((1 / 2) * (s ⬝ᵥ (A *ᵥ s)))) -
        berlinKacGaussianAction hA.eigenvalues z| ≤
      |z| * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 := by
  rw [berlinKacShell_matrix_eq A hA δ]
  exact berlinKacShellPartition_log_near_action hA.eigenvalues δ z m hm hgap hsaddle hδ0 hδ1
    hlarge

end Coelestis.CriticalPhenomena
