import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PT-16 · Tricritical point of the sixth-order Landau expansion (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/Tricritical.lean`, under
the same names. Catalogue id PT-16.

**Proof sketch.** Write `x = η²` and `F(η) − a = g(x) = x(b + cx + ex²)`.

*Disordered phase.* If `b + cx + ex² > 0` for every `x > 0` (true for `b, c ≥ 0`, and for
`b > c²/(4e)` because `4e(b + cx + ex²) = (2ex + c)² + 4eb − c²`), then `F − a > 0` off `η = 0`.

*Ordered phase.* Let `r = √(c² − 3be)` and `x₀ = (−c + r)/(3e)`, the larger root of
`g'(x) = b + 2cx + 3ex²`. Then `F(η) − F(√x₀) = (η² − x₀)² (eη² + c + 2ex₀)` (polynomial division
using `g'(x₀) = 0`), and `c + 2ex₀ = (c + 2r)/3`. If `b < c²/(4e)` then `r > |c|/2`, so this factor
is positive, and if moreover `b < 0` (then `r > |c|`) or `c < 0`, `x₀ > 0`. Hence the global
minimizers are exactly `±√x₀`.

*Coexistence.* At `b = c²/(4e)`, `F(η) − a = e (η(η² − s²))²` with `s² = −c/(2e)`.
For `b < c²/(4e)` and `c < 0`, `x₀ > −c/(2e)` is equivalent to `2r > −c`. A selection of minimizers
continuous at `c²/(4e)` would be `0` there (limit from the right) and have square at least
`−c/(2e) > 0` (limit from the left).

*Exponents.* For `c = 0`, `x₀ = √(−3be)/(3e) = √(−b/(3e))`, so `√x₀ = (−b/(3e))^{1/4}`. For `c > 0`,
`x₀ = −b/(c + r)`, so `x₀ / (−b/(2c)) = 2c/(c + r) → 1` as `b → 0⁻`.
-/

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- Sixth-order Landau free energy `a + bη² + cη⁴ + eη⁶` of a scalar order parameter with the
symmetry `η ↦ −η`. -/
noncomputable def sexticLandauFreeEnergy (a b c e η : ℝ) : ℝ :=
  a + b * η ^ 2 + c * η ^ 4 + e * η ^ 6

/-- Candidate squared order parameter `x₀ = (−c + √(c² − 3be))/(3e)`: the larger root of
`b + 2cx + 3ex² = 0`, i.e. the stationarity condition `dF/d(η²) = 0`. -/
noncomputable def sexticOrderParameterSq (b c e : ℝ) : ℝ :=
  (-c + √(c ^ 2 - 3 * b * e)) / (3 * e)

/-- Candidate order parameter `η₀ = √x₀`; it is `0` whenever `x₀ ≤ 0`. -/
noncomputable def sexticOrderParameter (b c e : ℝ) : ℝ :=
  √(sexticOrderParameterSq b c e)

private theorem sexticLandauFreeEnergy_sub (a b c e η : ℝ) :
    sexticLandauFreeEnergy a b c e η - a = η ^ 2 * (b + c * η ^ 2 + e * (η ^ 2) ^ 2) := by
  simp only [sexticLandauFreeEnergy]; ring

private theorem sexticLandauFreeEnergy_zero (a b c e : ℝ) :
    sexticLandauFreeEnergy a b c e 0 = a := by
  simp [sexticLandauFreeEnergy]

/-- `η = 0` is the unique global minimizer when the quadratic factor is positive for `x > 0`. -/
private theorem isMinOn_zero_iff_of_pos {a b c e η : ℝ}
    (hq : ∀ x : ℝ, 0 < x → 0 < b + c * x + e * x ^ 2) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔ η = 0 := by
  constructor
  · intro h
    have h0 := h (mem_univ 0)
    simp only [mem_ofPred_eq, sexticLandauFreeEnergy_zero] at h0
    by_contra hη
    have hη2 : 0 < η ^ 2 := by positivity
    have := sexticLandauFreeEnergy_sub a b c e η
    nlinarith [mul_pos hη2 (hq _ hη2)]
  · rintro rfl ξ _
    simp only [mem_ofPred_eq, sexticLandauFreeEnergy_zero]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [sexticLandauFreeEnergy_zero]
    · have hξ2 : 0 < ξ ^ 2 := by positivity
      nlinarith [sexticLandauFreeEnergy_sub a b c e ξ, mul_pos hξ2 (hq _ hξ2)]

/-- **Disordered phase, `c ≥ 0`.** For `e > 0`, `b ≥ 0`, `c ≥ 0`, the only global minimizer of
`a + bη² + cη⁴ + eη⁶` is `η = 0`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_nonneg {a b c e η : ℝ} (he : 0 < e) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔ η = 0 :=
  isMinOn_zero_iff_of_pos fun x hx => by
    nlinarith [mul_nonneg hc hx.le, mul_pos he (pow_pos hx 2)]

/-- **Disordered phase, any `c`.** For `e > 0` and `b > c²/(4e)`, the only global minimizer is
`η = 0`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_gt {a b c e η : ℝ} (he : 0 < e)
    (hb : c ^ 2 / (4 * e) < b) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔ η = 0 := by
  have hdisc : c ^ 2 < 4 * e * b := by
    rw [div_lt_iff₀ (by linarith)] at hb; linarith
  exact isMinOn_zero_iff_of_pos fun x _ => by nlinarith [sq_nonneg (2 * e * x + c)]

/-- Minimizers from a stationary value `s² = x₀` with a positive cofactor. -/
private theorem isMinOn_iff_of_stationary {a b c e s η : ℝ} (he : 0 < e)
    (hstat : 3 * e * (s ^ 2) ^ 2 + 2 * c * s ^ 2 + b = 0) (hpos : 0 < c + 2 * e * s ^ 2) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔ η = s ∨ η = -s := by
  have key : ∀ ξ, sexticLandauFreeEnergy a b c e ξ - sexticLandauFreeEnergy a b c e s =
      (ξ ^ 2 - s ^ 2) ^ 2 * (e * ξ ^ 2 + c + 2 * e * s ^ 2) := by
    intro ξ
    simp only [sexticLandauFreeEnergy]
    linear_combination (ξ ^ 2 - s ^ 2) * hstat
  have hfac : ∀ ξ, 0 < e * ξ ^ 2 + c + 2 * e * s ^ 2 := fun ξ => by
    nlinarith [mul_nonneg he.le (sq_nonneg ξ)]
  constructor
  · intro h
    have h0 := h (mem_univ s)
    simp only [mem_ofPred_eq] at h0
    have hk := key η
    have hsq : (η ^ 2 - s ^ 2) ^ 2 * (e * η ^ 2 + c + 2 * e * s ^ 2) = 0 :=
      le_antisymm (by linarith) (mul_nonneg (sq_nonneg _) (hfac η).le)
    have h2 := (mul_eq_zero.mp hsq).resolve_right (hfac η).ne'
    have h3 : (η - s) * (η + s) = 0 := by
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left; linarith
    · right; linarith
  · intro h ξ _
    simp only [mem_ofPred_eq]
    have hη2 : η ^ 2 = s ^ 2 := by rcases h with h | h <;> rw [h]; ring
    have hk : sexticLandauFreeEnergy a b c e η - sexticLandauFreeEnergy a b c e s = 0 := by
      rw [key η, hη2]; ring
    nlinarith [key ξ, mul_nonneg (sq_nonneg (ξ ^ 2 - s ^ 2)) (hfac ξ).le]

/-- `√(c² − 3be) > |c|/2` exactly in the region `b < c²/(4e)`. -/
private theorem half_abs_lt_sqrt {b c e : ℝ} (he : 0 < e) (hb : b < c ^ 2 / (4 * e)) :
    |c| / 2 < √(c ^ 2 - 3 * b * e) := by
  have hdisc : 4 * e * b < c ^ 2 := by
    rw [lt_div_iff₀ (by linarith)] at hb; linarith
  apply lt_sqrt_of_sq_lt
  rw [div_pow, sq_abs]
  linarith

private theorem sexticOrderParameterSq_cofactor {b c e : ℝ} (he : 0 < e) :
    c + 2 * e * sexticOrderParameterSq b c e = (c + 2 * √(c ^ 2 - 3 * b * e)) / 3 := by
  unfold sexticOrderParameterSq; field_simp; ring

/-- Properties of `x₀` in the ordered region. -/
private theorem sexticOrderParameterSq_props {b c e : ℝ} (he : 0 < e)
    (hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e))) :
    0 < sexticOrderParameterSq b c e ∧ 0 < c + 2 * e * sexticOrderParameterSq b c e ∧
      3 * e * sexticOrderParameterSq b c e ^ 2 + 2 * c * sexticOrderParameterSq b c e + b = 0 := by
  have hb1 : b < c ^ 2 / (4 * e) := by
    rcases hord with hb | ⟨_, hb⟩
    · exact lt_of_lt_of_le hb (by positivity)
    · exact hb
  have hhalf := half_abs_lt_sqrt he hb1
  have hD : 0 ≤ c ^ 2 - 3 * b * e := by
    have hdisc : 4 * e * b < c ^ 2 := by
      rw [lt_div_iff₀ (by linarith)] at hb1; linarith
    nlinarith [sq_nonneg c]
  have hr2 : √(c ^ 2 - 3 * b * e) ^ 2 = c ^ 2 - 3 * b * e := sq_sqrt hD
  have hr0 : 0 ≤ √(c ^ 2 - 3 * b * e) := sqrt_nonneg _
  have habs := le_abs_self c
  have habs' := neg_abs_le c
  refine ⟨?_, ?_, ?_⟩
  · unfold sexticOrderParameterSq
    apply div_pos _ (by linarith)
    rcases hord with hb | ⟨hc, _⟩
    · have hlt : |c| < √(c ^ 2 - 3 * b * e) := by
        apply lt_sqrt_of_sq_lt
        rw [sq_abs]; nlinarith
      linarith
    · linarith
  · rw [sexticOrderParameterSq_cofactor he]; linarith
  · have hid : 3 * e * sexticOrderParameterSq b c e ^ 2 + 2 * c * sexticOrderParameterSq b c e + b =
        (√(c ^ 2 - 3 * b * e) ^ 2 - (c ^ 2 - 3 * b * e)) / (3 * e) := by
      unfold sexticOrderParameterSq; field_simp; ring
    rw [hid, hr2, sub_self, zero_div]

/-- **Ordered phase.** For `e > 0`, and either `b < 0` or (`c < 0` and `b < c²/(4e)`), the global
minimizers of `a + bη² + cη⁴ + eη⁶` are exactly `η = ±η₀` with
`η₀² = x₀ = (−c + √(c² − 3be))/(3e) > 0`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_ordered {a b c e η : ℝ} (he : 0 < e)
    (hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e))) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔
      η = sexticOrderParameter b c e ∨ η = -sexticOrderParameter b c e := by
  obtain ⟨hpos, hcof, hstat⟩ := sexticOrderParameterSq_props he hord
  have hs2 : sexticOrderParameter b c e ^ 2 = sexticOrderParameterSq b c e := sq_sqrt hpos.le
  apply isMinOn_iff_of_stationary he
  · rw [hs2]; exact hstat
  · rw [hs2]; exact hcof

/-- **Ordered phase, nonzero order parameter.** In the ordered region, `η₀ > 0` and
`η₀² = (−c + √(c² − 3be))/(3e)`. -/
theorem sexticOrderParameter_pos {b c e : ℝ} (he : 0 < e)
    (hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e))) :
    0 < sexticOrderParameter b c e ∧
      sexticOrderParameter b c e ^ 2 = (-c + √(c ^ 2 - 3 * b * e)) / (3 * e) := by
  obtain ⟨hpos, -, -⟩ := sexticOrderParameterSq_props he hord
  exact ⟨sqrt_pos.mpr hpos, sq_sqrt hpos.le⟩

/-! ### Second-order branch `c ≥ 0` -/

/-- **Equilibrium for `c ≥ 0`.** For `e > 0`, `c ≥ 0` and every `b`, `η₀(b)` is a global minimizer
(it is `0` for `b ≥ 0`). -/
theorem sexticOrderParameter_isMinOn {a c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) (b : ℝ) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ (sexticOrderParameter b c e) := by
  rcases lt_or_ge b 0 with hb | hb
  · exact (sexticLandauFreeEnergy_isMinOn_iff_of_ordered he (Or.inl hb)).mpr (Or.inl rfl)
  · refine (sexticLandauFreeEnergy_isMinOn_iff_of_nonneg he hb hc).mpr ?_
    unfold sexticOrderParameter sexticOrderParameterSq
    apply sqrt_eq_zero'.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
    have : √(c ^ 2 - 3 * b * e) ≤ √(c ^ 2) := sqrt_le_sqrt (by nlinarith)
    rw [sqrt_sq hc] at this
    linarith

/-- **Order parameter vanishes exactly for `b ≥ 0` when `c ≥ 0`.** -/
theorem sexticOrderParameter_eq_zero_iff {b c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) :
    sexticOrderParameter b c e = 0 ↔ 0 ≤ b := by
  constructor
  · intro h
    by_contra hb
    push Not at hb
    have := (sexticOrderParameter_pos (c := c) he (Or.inl hb)).1
    linarith
  · intro hb
    have hmin := sexticOrderParameter_isMinOn (a := 0) he hc b
    exact (sexticLandauFreeEnergy_isMinOn_iff_of_nonneg he hb hc).mp hmin

/-- `η₀(b)` is continuous in `b`. -/
theorem continuous_sexticOrderParameter (c e : ℝ) :
    Continuous fun b => sexticOrderParameter b c e := by
  unfold sexticOrderParameter sexticOrderParameterSq
  fun_prop

/-- **Continuous transition for `c ≥ 0`.** `η₀(b) → 0` as `b → 0⁻`. -/
theorem tendsto_sexticOrderParameter_left {c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) :
    Tendsto (fun b => sexticOrderParameter b c e) (𝓝[<] 0) (𝓝 0) := by
  have h := (continuous_sexticOrderParameter c e).tendsto 0
  rw [(sexticOrderParameter_eq_zero_iff he hc).mpr le_rfl] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Mean-field exponent `β = 1/2` for `c > 0`.** `η₀(b)² / (−b/(2c)) → 1` as `b → 0⁻`: near the
transition the sixth-order term is negligible and the quartic result `η₀² ≈ −b/(2c)` of PT-07
holds asymptotically. -/
theorem tendsto_sexticOrderParameter_sq_div {c e : ℝ} (he : 0 < e) (hc : 0 < c) :
    Tendsto (fun b => sexticOrderParameter b c e ^ 2 / (-b / (2 * c))) (𝓝[<] 0) (𝓝 1) := by
  have hcont : Continuous fun b : ℝ => c + √(c ^ 2 - 3 * b * e) := by fun_prop
  have h0 : c + √(c ^ 2 - 3 * 0 * e) = 2 * c := by
    rw [show c ^ 2 - 3 * 0 * e = c ^ 2 by ring, sqrt_sq hc.le]; ring
  have hlim : Tendsto (fun b : ℝ => 2 * c / (c + √(c ^ 2 - 3 * b * e))) (𝓝[<] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 2 * c)).div ((hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))) (by rw [h0]; positivity)
    rwa [h0, div_self (by positivity)] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : b < 0 := hb
  have hr0 : 0 ≤ √(c ^ 2 - 3 * b * e) := sqrt_nonneg _
  have hr2 : √(c ^ 2 - 3 * b * e) ^ 2 = c ^ 2 - 3 * b * e := sq_sqrt (by nlinarith)
  rw [(sexticOrderParameter_pos he (Or.inl hb')).2]
  have hden : 0 < c + √(c ^ 2 - 3 * b * e) := by linarith
  have hx : (-c + √(c ^ 2 - 3 * b * e)) / (3 * e) = -b / (c + √(c ^ 2 - 3 * b * e)) := by
    rw [div_eq_div_iff (by positivity) hden.ne']
    linear_combination hr2
  rw [hx]
  field_simp
  rw [div_self hb'.ne]

/-! ### First-order branch `c < 0` -/

/-- **Coexistence at `b = c²/(4e)`.** For `e > 0` and `c < 0`, the global minimizers are exactly
`η = 0` and `η = ±√(−c/(2e))`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_eq {a c e η : ℝ} (he : 0 < e) (hc : c < 0) :
    IsMinOn (sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e) univ η ↔
      η = 0 ∨ η = √(-c / (2 * e)) ∨ η = -√(-c / (2 * e)) := by
  set s := √(-c / (2 * e)) with hs
  have hs2 : s ^ 2 = -c / (2 * e) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have key : ∀ ξ, sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e ξ - a =
      e * (ξ * (ξ ^ 2 - s ^ 2)) ^ 2 := by
    intro ξ; rw [hs2]; simp only [sexticLandauFreeEnergy]; field_simp; ring
  constructor
  · intro h
    have h0 := h (mem_univ 0)
    simp only [mem_ofPred_eq, sexticLandauFreeEnergy_zero] at h0
    have hk := key η
    have hsq : e * (η * (η ^ 2 - s ^ 2)) ^ 2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg he.le (sq_nonneg _))
    have h2 := (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hsq).resolve_left he.ne')
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left; exact h3
    · right
      have h4 : (η - s) * (η + s) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · left; linarith
      · right; linarith
  · intro h ξ _
    simp only [mem_ofPred_eq]
    have hη : sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e η = a := by
      have hk := key η
      rcases h with rfl | rfl | rfl <;> nlinarith
    rw [hη]
    nlinarith [key ξ, mul_nonneg he.le (sq_nonneg (ξ * (ξ ^ 2 - s ^ 2)))]

/-- **Jump of the order parameter at coexistence.** For `e > 0`, `c < 0`, `b = c²/(4e)`: the
ordered state `η = √(−c/(2e))` is nonzero and has the same free energy as `η = 0`. -/
theorem sexticLandauFreeEnergy_coexistence {a c e : ℝ} (he : 0 < e) (hc : c < 0) :
    0 < √(-c / (2 * e)) ∧
      sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e (√(-c / (2 * e))) =
        sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e 0 := by
  have hm : 0 < -c / (2 * e) := div_pos (by linarith) (by linarith)
  refine ⟨sqrt_pos.mpr hm, ?_⟩
  have hs2 : √(-c / (2 * e)) ^ 2 = -c / (2 * e) := sq_sqrt hm.le
  have h4 : √(-c / (2 * e)) ^ 4 = (-c / (2 * e)) ^ 2 := by
    rw [show √(-c / (2 * e)) ^ 4 = (√(-c / (2 * e)) ^ 2) ^ 2 by ring, hs2]
  have h6 : √(-c / (2 * e)) ^ 6 = (-c / (2 * e)) ^ 3 := by
    rw [show √(-c / (2 * e)) ^ 6 = (√(-c / (2 * e)) ^ 2) ^ 3 by ring, hs2]
  simp only [sexticLandauFreeEnergy]
  rw [hs2, h4, h6]
  field_simp
  ring

/-- **Ordered side of the first-order transition.** For `e > 0`, `c < 0` and `b < c²/(4e)`, every
global minimizer satisfies `η² > −c/(2e)`: the order parameter stays above a fixed positive bound
right up to the transition. -/
theorem sexticLandauFreeEnergy_isMinOn_sq_gt {a b c e η : ℝ} (he : 0 < e) (hc : c < 0)
    (hb : b < c ^ 2 / (4 * e)) (hmin : IsMinOn (sexticLandauFreeEnergy a b c e) univ η) :
    -c / (2 * e) < η ^ 2 := by
  have hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e)) := Or.inr ⟨hc, hb⟩
  have hη2 : η ^ 2 = (-c + √(c ^ 2 - 3 * b * e)) / (3 * e) := by
    rw [← (sexticOrderParameter_pos he hord).2]
    rcases (sexticLandauFreeEnergy_isMinOn_iff_of_ordered he hord).mp hmin with h | h <;>
      rw [h]; ring
  have hhalf := half_abs_lt_sqrt he hb
  rw [abs_of_neg hc] at hhalf
  rw [hη2, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **First-order transition.** For `e > 0` and `c < 0`, no choice `η*(b)` of global minimizers
(one for each `b`) is continuous at `b = c²/(4e)`. -/
theorem not_continuousAt_sextic_minimizer {a c e : ℝ} (he : 0 < e) (hc : c < 0)
    (ηstar : ℝ → ℝ) (hmin : ∀ b, IsMinOn (sexticLandauFreeEnergy a b c e) univ (ηstar b)) :
    ¬ ContinuousAt ηstar (c ^ 2 / (4 * e)) := by
  intro hcont
  set b₁ := c ^ 2 / (4 * e)
  have hright : ηstar b₁ = 0 := by
    have h : Tendsto ηstar (𝓝[>] b₁) (𝓝 (ηstar b₁)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto ηstar (𝓝[>] b₁) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with b hb
      exact ((sexticLandauFreeEnergy_isMinOn_iff_of_gt he hb).mp (hmin b)).symm
    exact tendsto_nhds_unique h h0
  have hleft : -c / (2 * e) ≤ ηstar b₁ ^ 2 := by
    have h : Tendsto (fun b => ηstar b ^ 2) (𝓝[<] b₁) (𝓝 (ηstar b₁ ^ 2)) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).pow 2
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (sexticLandauFreeEnergy_isMinOn_sq_gt he hc hb (hmin b)).le
  have : 0 < -c / (2 * e) := div_pos (by linarith) (by linarith)
  rw [hright] at hleft
  norm_num at hleft
  linarith

/-- **Existence of equilibria.** For `e > 0` and any `b`, `c`, a global minimizer exists. -/
theorem exists_isMinOn_sexticLandauFreeEnergy (a b c : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ η, IsMinOn (sexticLandauFreeEnergy a b c e) univ η := by
  by_cases hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e))
  · exact ⟨_, (sexticLandauFreeEnergy_isMinOn_iff_of_ordered he hord).mpr (Or.inl rfl)⟩
  push Not at hord
  obtain ⟨hb, hc⟩ := hord
  rcases le_or_gt 0 c with hc0 | hc0
  · exact ⟨0, (sexticLandauFreeEnergy_isMinOn_iff_of_nonneg he hb hc0).mpr rfl⟩
  · rcases (hc hc0).lt_or_eq with hgt | heq
    · exact ⟨0, (sexticLandauFreeEnergy_isMinOn_iff_of_gt he hgt).mpr rfl⟩
    · rw [← heq]
      exact ⟨0, (sexticLandauFreeEnergy_isMinOn_iff_of_eq he hc0).mpr (Or.inl rfl)⟩

/-! ### Tricritical point `c = 0` -/

/-- **Tricritical order parameter.** For `e > 0`, `c = 0` and `b ≤ 0`,
`η₀ = (−b/(3e))^{1/4}`. -/
theorem sexticOrderParameter_tricritical {b e : ℝ} (he : 0 < e) (hb : b ≤ 0) :
    sexticOrderParameter b 0 e = (-b / (3 * e)) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ -b / (3 * e) := div_nonneg (by linarith) (by linarith)
  have hsq : sexticOrderParameterSq b 0 e = √(-b / (3 * e)) := by
    unfold sexticOrderParameterSq
    rw [show (0 : ℝ) ^ 2 - 3 * b * e = -b / (3 * e) * (3 * e) ^ 2 by field_simp; ring,
      sqrt_mul hy, sqrt_sq (by linarith)]
    field_simp
    ring
  rw [sexticOrderParameter, hsq, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hy]
  norm_num

/-- **Tricritical exponent `β = 1/4`.** With `b = b₀(T − T_c)`, `b₀ > 0`, `c = 0`, `e > 0`, for
`T ≤ T_c` the equilibrium order parameter is `η₀ = (b₀/(3e))^{1/4} (T_c − T)^{1/4}`. -/
theorem sexticOrderParameter_tricritical_temp {b₀ Tc e T : ℝ} (he : 0 < e) (hb₀ : 0 < b₀)
    (hT : T ≤ Tc) :
    sexticOrderParameter (b₀ * (T - Tc)) 0 e =
      (b₀ / (3 * e)) ^ (1 / 4 : ℝ) * (Tc - T) ^ (1 / 4 : ℝ) := by
  rw [sexticOrderParameter_tricritical he (mul_nonpos_of_nonneg_of_nonpos hb₀.le (by linarith)),
    ← mul_rpow (div_nonneg hb₀.le (by linarith)) (by linarith)]
  congr 1
  ring

end Coelestis.PhaseTransformations
