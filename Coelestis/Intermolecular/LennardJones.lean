import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# IM-05 · Lennard-Jones potential: minimum, well depth and scaling

**Theory.** The Lennard-Jones 12-6 pair potential `V(r) = 4ε [(σ/r)¹² − (σ/r)⁶]` with `ε, σ > 0`
has its unique critical point at `r_m = 2^{1/6} σ`, a strict global minimum there with well depth
`V(r_m) = −ε`, its only zero at `r = σ`, a strictly decreasing repulsive wall on `(0, r_m]`, a
strictly increasing attractive tail on `[r_m, ∞)` with `V → 0`, and obeys the law of corresponding
states `V_{ε,σ}(r) = ε · V_{1,1}(r/σ)`.

**Setting.** As in `CoelestisStatements/Intermolecular/LennardJones.lean`: real separation `r`,
physical statements under `0 < r`, derivative = Mathlib's `deriv`.

**Proof sketch.** Put `x = (σ/r)⁶ > 0`, which is strictly decreasing in `r`, with `x = 1/2` exactly
at `r = r_m` (since `r_m⁶ = 2σ⁶`). Then `V = 4ε(x² − x) = ε[(2x − 1)² − 1]`, giving the minimum,
the well depth and (from `x² = x ⇔ x = 1`) the zero. Monotonicity follows from
`g(x_b) − g(x_a) = 4ε(x_b − x_a)(x_a + x_b − 1)`. The derivative is
`V'(r) = (24ε/r) x (1 − 2x)`, vanishing only at `x = 1/2`. The limit uses `σ/r → 0`. Scaling is
`1/(r/σ) = σ/r`.

Catalogue id IM-05 (propositions IM-05.1–IM-05.6).
-/

namespace Coelestis.Intermolecular

open Filter Topology

/-- The Lennard-Jones 12-6 pair potential `V(r) = 4ε [(σ/r)¹² − (σ/r)⁶]`. -/
noncomputable def ljPotential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- The equilibrium separation `r_m = 2^{1/6} σ`. -/
noncomputable def ljMinimum (σ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 6 : ℝ) * σ

/-- `V` as a quadratic in `x = (σ/r)⁶`. -/
private lemma ljPotential_eq_sq (ε σ r : ℝ) :
    ljPotential ε σ r = 4 * ε * (((σ / r) ^ 6) ^ 2 - (σ / r) ^ 6) := by
  unfold ljPotential; ring

private lemma two_rpow_sixth_pow : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma ljMinimum_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ljMinimum σ := by
  unfold ljMinimum; positivity

private lemma ljMinimum_pow_six (σ : ℝ) : ljMinimum σ ^ 6 = 2 * σ ^ 6 := by
  rw [ljMinimum, mul_pow, two_rpow_sixth_pow]

/-- `x(r) = (σ/r)⁶` equals `1/2` at `r_m`. -/
private lemma x_ljMinimum {σ : ℝ} (hσ : 0 < σ) : (σ / ljMinimum σ) ^ 6 = 1 / 2 := by
  rw [div_pow, ljMinimum_pow_six]
  have : σ ^ 6 ≠ 0 := by positivity
  field_simp

/-- `x(r) = (σ/r)⁶` is at least `1/2` exactly on `(0, r_m]`. -/
private lemma half_le_x_iff {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    1 / 2 ≤ (σ / r) ^ 6 ↔ r ≤ ljMinimum σ := by
  rw [← pow_le_pow_iff_left₀ hr.le (ljMinimum_pos hσ).le (by norm_num : (6 : ℕ) ≠ 0),
    ljMinimum_pow_six, div_pow, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private lemma x_le_half_iff {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    (σ / r) ^ 6 ≤ 1 / 2 ↔ ljMinimum σ ≤ r := by
  rw [← pow_le_pow_iff_left₀ (ljMinimum_pos hσ).le hr.le (by norm_num : (6 : ℕ) ≠ 0),
    ljMinimum_pow_six, div_pow, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private lemma x_eq_half_iff {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    (σ / r) ^ 6 = 1 / 2 ↔ r = ljMinimum σ := by
  rw [le_antisymm_iff, x_le_half_iff hσ hr, half_le_x_iff hσ hr, le_antisymm_iff, and_comm]

/-- `x(r) = (σ/r)⁶` is strictly decreasing in `r > 0`. -/
private lemma x_lt_of_lt {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) :
    (σ / b) ^ 6 < (σ / a) ^ 6 := by
  have hb : 0 < b := ha.trans hab
  apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
  exact div_lt_div_of_pos_left hσ ha hab

/-- Derivative: `V'(r) = (24ε/r) x (1 − 2x)` with `x = (σ/r)⁶`. -/
private lemma hasDerivAt_ljPotential (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ljPotential ε σ)
      (24 * ε / r * (σ / r) ^ 6 * (1 - 2 * (σ / r) ^ 6)) r := by
  have hq : HasDerivAt (fun r => σ / r) (-(σ / r ^ 2)) r := by
    have := (hasDerivAt_inv hr).const_mul σ
    simpa [div_eq_mul_inv, mul_neg] using this
  have h : HasDerivAt (fun r => 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6))
      (4 * ε * ((12 : ℕ) * (σ / r) ^ (12 - 1) * -(σ / r ^ 2) -
        (6 : ℕ) * (σ / r) ^ (6 - 1) * -(σ / r ^ 2))) r :=
    HasDerivAt.const_mul (4 * ε) (HasDerivAt.sub (hq.pow 12) (hq.pow 6))
  show HasDerivAt (fun r => 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)) _ r
  convert h using 1
  push_cast
  field_simp
  ring

/-- **Unique critical point.** -/
theorem ljPotential_deriv_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    deriv (ljPotential ε σ) r = 0 ↔ r = ljMinimum σ := by
  rw [(hasDerivAt_ljPotential ε σ hr.ne').deriv, ← x_eq_half_iff hσ hr]
  have hx : 0 < (σ / r) ^ 6 := by positivity
  have hc : 0 < 24 * ε / r := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_pos hc hx).ne'
    · linarith
  · intro h; rw [h]; ring

/-- **Well depth.** -/
theorem ljPotential_ljMinimum {ε σ : ℝ} (hσ : 0 < σ) :
    ljPotential ε σ (ljMinimum σ) = -ε := by
  rw [ljPotential_eq_sq, x_ljMinimum hσ]; ring

/-- **Strict global minimum.** -/
theorem ljPotential_ljMinimum_lt {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r)
    (hne : r ≠ ljMinimum σ) :
    ljPotential ε σ (ljMinimum σ) < ljPotential ε σ r := by
  rw [ljPotential_ljMinimum hσ, ljPotential_eq_sq]
  have hx : (σ / r) ^ 6 ≠ 1 / 2 := fun h => hne ((x_eq_half_iff hσ hr).1 h)
  have hsq : 0 < (2 * (σ / r) ^ 6 - 1) ^ 2 := by
    have : 2 * (σ / r) ^ 6 - 1 ≠ 0 := by intro h; apply hx; linarith
    positivity
  nlinarith [mul_pos hε hsq]

/-- **Zero crossing.** -/
theorem ljPotential_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    ljPotential ε σ r = 0 ↔ r = σ := by
  rw [ljPotential_eq_sq]
  have hx : 0 < (σ / r) ^ 6 := by positivity
  have hq : 0 ≤ σ / r := by positivity
  constructor
  · intro h
    have h1 : ((σ / r) ^ 6) * ((σ / r) ^ 6 - 1) = 0 := by
      have h4 : (4 * ε) ≠ 0 := by positivity
      have := (mul_eq_zero.1 h).resolve_left h4
      linear_combination this
    have h2 : (σ / r) ^ 6 = 1 := by
      have := (mul_eq_zero.1 h1).resolve_left hx.ne'
      linarith
    have h3 : σ / r = 1 := (pow_eq_one_iff_of_nonneg hq (by norm_num)).1 h2
    rw [div_eq_one_iff_eq hr.ne'] at h3
    exact h3.symm
  · intro h; subst h; rw [div_self hr.ne']; ring

/-- **Shape of the well.** -/
theorem ljPotential_shape {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    StrictAntiOn (ljPotential ε σ) (Set.Ioc 0 (ljMinimum σ)) ∧
      StrictMonoOn (ljPotential ε σ) (Set.Ici (ljMinimum σ)) ∧
      Tendsto (ljPotential ε σ) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    have hxa := x_lt_of_lt hσ ha.1 hab
    have hxb := (half_le_x_iff hσ hb.1).2 hb.2
    rw [ljPotential_eq_sq, ljPotential_eq_sq]
    nlinarith [mul_pos (mul_pos hε (sub_pos.2 hxa)) (by linarith : (0 : ℝ) < (σ / a) ^ 6 + (σ / b) ^ 6 - 1)]
  · intro a ha b hb hab
    have ha0 : 0 < a := (ljMinimum_pos hσ).trans_le ha
    have hxa := x_lt_of_lt hσ ha0 hab
    have hxa' := (x_le_half_iff hσ ha0).2 ha
    rw [ljPotential_eq_sq, ljPotential_eq_sq]
    nlinarith [mul_pos (mul_pos hε (sub_pos.2 hxa)) (by linarith : (0 : ℝ) < 1 - (σ / a) ^ 6 - (σ / b) ^ 6)]
  · have hq : Tendsto (fun r : ℝ => σ / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hc : Continuous (fun t : ℝ => 4 * ε * (t ^ 12 - t ^ 6)) := by fun_prop
    have := (hc.tendsto 0).comp hq
    show Tendsto (fun r => 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)) atTop (𝓝 0)
    simpa [Function.comp_def] using this

/-- **Corresponding states.** -/
theorem ljPotential_scaling (ε σ r : ℝ) :
    ljPotential ε σ r = ε * ljPotential 1 1 (r / σ) := by
  unfold ljPotential
  rw [one_div_div]
  ring

end Coelestis.Intermolecular
