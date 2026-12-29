import Coelestis.GeneralRelativity.HawkingPenroseJacobiFocusing
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# GR-45 · Conjugate points obstruct maximization (scalar index form)

Along a timelike geodesic with one transverse direction (a timelike geodesic of a
two-dimensional spacetime), a variation with transverse displacement `η(t)` (unit-speed
parameter `t`, `η` vanishing at the endpoints) changes the proper time on `[a, c]` to second
order by `-I(η)`, where the index form is

`I(η) = ∫_a^c (η'(t)² - k(t) η(t)²) dt`, with `k = R_ab K^a K^b` the tidal curvature.

A segment that maximizes proper time therefore has `I(η) ≥ 0` for every admissible variation
(`IndexFormNonneg`). The admissible class is that of piecewise `C¹` fields: `η` continuous on
`[a, c]`, vanishing at both ends, differentiable with locally continuous derivative off a
finite set of break points, and with bounded derivative.

Obstruction step of the Hawking–Penrose argument (Hawking and Penrose 1970): if a nonzero
solution of `y'' + k y = 0` vanishes at `a` and `b` (a conjugate pair), then on every longer
interval `[a, c]`, `c > b`, some admissible variation has negative index form, so no segment
reaching past the conjugate point maximizes proper time. Proof (broken-field argument): extend
`y` by zero past `b` and subtract `ε y'(b) φ` with `φ(t) = (t - a)(c - t)`. Integration by parts
against the Jacobi equation gives `I(ỹ) = 0` and `I(ỹ, φ) = y'(b) φ(b)`, so
`I = ε y'(b)² (ε I(φ) - 2 φ(b)) < 0` for small `ε > 0`. The slope `y'(b)` is nonzero because
`y(b) = y'(b) = 0` would force `y ≡ 0` (energy estimate for `y² + y'²`).

This discharges the assumed obstruction `hObstruction` of
`hawking_penrose_incomplete_of_compact_time_level` (GR-45.2) in the scalar model, in addition
to the focusing input derived in `HawkingPenroseJacobiFocusing`: the remaining geometric inputs
are causal-line extraction `hLine` and the second-variation necessary condition for maximizing
complete geodesics. Not covered: the derivation of the second-variation formula from the
Lorentzian metric, the matrix index form for more than one transverse direction, null
geodesics.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory

/-- The scalar index form `∫_a^c (η'² - k η²)` of a transverse variation `η` with derivative `η'`. -/
noncomputable def jacobiIndexForm (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) : ℝ :=
  ∫ t in a..c, (η' t ^ 2 - k t * η t ^ 2)

/-- Piecewise `C¹` transverse variations on `[a, c]` with fixed endpoints: continuous, vanishing
at `a` and `c`, differentiable with derivative `η'` continuous at every interior point outside a
finite break set, and `η'` bounded on `[a, c]`. -/
def JacobiAdmissibleVariation (a c : ℝ) (η η' : ℝ → ℝ) : Prop :=
  ContinuousOn η (Icc a c) ∧ η a = 0 ∧ η c = 0 ∧
    (∃ B : Finset ℝ, ∀ t ∈ Ioo a c, t ∉ B → HasDerivAt η (η' t) t ∧ ContinuousAt η' t) ∧
    ∃ M : ℝ, ∀ t ∈ Icc a c, |η' t| ≤ M

/-- Second-order necessary condition for a segment `[a, c]` maximizing proper time: the index
form is nonnegative on every admissible variation. -/
def JacobiIndexFormNonneg (k : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → ℝ, JacobiAdmissibleVariation a c η η' → 0 ≤ jacobiIndexForm k a c η η'

/-- A function glued at `b` from pieces continuous on `[a, b]` and `[b, c]` is continuous on
`[a, c]`. -/
theorem jacobi_continuousOn_ite_le {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (hVal : f b = g b) :
    ContinuousOn (fun t => if t ≤ b then f t else g t) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hf.congr fun t ht => ite_eq_left ht.2
  · refine hg.congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      simp [hVal]
    · exact ite_eq_right (not_le.2 h)

/-- A function glued at `b` from pieces continuous on `[a, b]` and `[b, c]` is integrable on
`[a, c]`. -/
theorem jacobi_intervalIntegrable_ite_le {f g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) :
    IntervalIntegrable (fun t => if t ≤ b then f t else g t) volume a c := by
  refine IntervalIntegrable.trans (b := b) ?_ ?_
  · exact ContinuousOn.intervalIntegrable_of_Icc hab (hf.congr fun t ht => ite_eq_left ht.2)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc]
    exact (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht => (ite_eq_right (not_le.2 ht.1)).symm) measurableSet_Ioc

/-- Left of the break point the glued function has the derivative of its left piece. -/
theorem jacobi_hasDerivAt_ite_of_lt {f g : ℝ → ℝ} {b x f' : ℝ} (hx : x < b)
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => if t ≤ b then f t else g t) f' x :=
  hf.congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact ite_eq_left (le_of_lt ht))

/-- Right of the break point the glued function has the derivative of its right piece. -/
theorem jacobi_hasDerivAt_ite_of_gt {f g : ℝ → ℝ} {b x g' : ℝ} (hx : b < x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t => if t ≤ b then f t else g t) g' x :=
  hg.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact ite_eq_right (not_le.2 ht))

/-- Uniqueness at a zero: a nonzero solution of the scalar Jacobi equation crosses each zero
with nonzero slope (energy estimate for `y² + v²`). -/
theorem jacobi_slope_ne_zero_of_zero {k : ℝ → ℝ} (hk : Continuous k) {a b : ℝ}
    {y v : ℝ → ℝ}
    (hSol : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc a b) t)
    (hyb : y b = 0) (hNonzero : ∃ t ∈ Icc a b, y t ≠ 0) : v b ≠ 0 := by
  intro hvb
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hk.continuousOn (s := Icc a b))
  set L := |K| + 1 with hL
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => (y t * y t + v t * v t) * Real.exp (L * t) :=
    ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ → ℝ, E' = fun t =>
      (2 * (1 - k t) * (y t * v t) + L * (y t * y t + v t * v t)) * Real.exp (L * t) :=
    ⟨_, rfl⟩
  have hDer : ∀ t ∈ Icc a b, HasDerivWithinAt E (E' t) (Icc a b) t := by
    intro t ht
    obtain ⟨hy, hv⟩ := hSol t ht
    have hExp : HasDerivWithinAt (fun t => Real.exp (L * t)) (Real.exp (L * t) * (L * 1))
        (Icc a b) t :=
      (((hasDerivAt_id' t).const_mul L).exp).hasDerivWithinAt
    have := ((hy.mul hy).add (hv.mul hv)).mul hExp
    rw [hE, hE']
    convert this using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hDerNonneg : ∀ t ∈ Icc a b, 0 ≤ E' t := by
    intro t ht
    have hkt := hK t ht
    rw [Real.norm_eq_abs, abs_le] at hkt
    have hKabs := le_abs_self K
    have hKneg := neg_abs_le K
    have h1 : 0 ≤ L + (1 - k t) := by rw [hL]; linarith
    have h2 : 0 ≤ L - (1 - k t) := by rw [hL]; linarith
    rw [hE']
    refine mul_nonneg ?_ (Real.exp_pos _).le
    nlinarith [mul_nonneg h1 (sq_nonneg (y t + v t)), mul_nonneg h2 (sq_nonneg (y t - v t))]
  obtain ⟨t, ht, hyt⟩ := hNonzero
  have hInc := jacobi_le_increment (C := 0) ht.1 ht.2 le_rfl hDer fun s hs =>
    hDerNonneg s ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have hEb : E b = 0 := by rw [hE]; simp [hyb, hvb]
  have hEt : 0 < E t := by
    rw [hE]
    have : 0 < y t * y t := mul_self_pos.2 hyt
    exact mul_pos (by nlinarith [mul_self_nonneg (v t)]) (Real.exp_pos _)
  linarith

/-- Obstruction beyond a conjugate point (scalar index form): if a nonzero solution of
`y'' + k y = 0` vanishes at `a < b`, then for every `c > b` some piecewise `C¹` variation on
`[a, c]` with fixed endpoints has negative index form. -/
theorem jacobi_indexForm_neg_beyond_conjugate {k : ℝ → ℝ} (hk : Continuous k) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) {y v : ℝ → ℝ}
    (hSol : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc a b) t)
    (hya : y a = 0) (hyb : y b = 0) (hNonzero : ∃ t ∈ Icc a b, y t ≠ 0) :
    ∃ η η' : ℝ → ℝ, JacobiAdmissibleVariation a c η η' ∧ jacobiIndexForm k a c η η' < 0 := by
  have hac : a < c := hab.trans hbc
  set m := v b with hm
  have hm0 : m ≠ 0 := jacobi_slope_ne_zero_of_zero hk hSol hyb hNonzero
  have hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t := fun t ht => (hSol t ht).1
  have hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (-(k t * y t)) (Icc a b) t :=
    fun t ht => (hSol t ht).2
  have hyCont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hvCont : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousWithinAt
  have hyAt : ∀ t ∈ Ioo a b, HasDerivAt y (v t) t := fun t ht =>
    (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hvAt : ∀ t ∈ Ioo a b, HasDerivAt v (-(k t * y t)) t := fun t ht =>
    (hv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- the test field `φ(t) = (t - a)(c - t)` and its index form
  have hφ : ∀ t, HasDerivAt (fun t => (t - a) * (c - t)) (a + c - 2 * t) t := by
    intro t
    have := ((hasDerivAt_id' t).sub_const a).mul ((hasDerivAt_id' t).const_sub c)
    convert this using 1
    ring
  set Q := ∫ t in a..c, ((a + c - 2 * t) ^ 2 - k t * ((t - a) * (c - t)) ^ 2) with hQ
  set φb := (b - a) * (c - b) with hφb
  have hφbpos : 0 < φb := mul_pos (by linarith) (by linarith)
  set ε := φb / (|Q| + 1) with hε
  have hεpos : 0 < ε := div_pos hφbpos (by positivity)
  have hεQ : ε * Q < φb := by
    have h1 : ε * (|Q| + 1) = φb := by rw [hε]; field_simp
    have h2 : ε * Q ≤ ε * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) hεpos.le
    nlinarith
  -- the broken field and its derivative
  obtain ⟨η, hη⟩ : ∃ η : ℝ → ℝ,
      η = fun t => (if t ≤ b then y t else 0) - ε * m * ((t - a) * (c - t)) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ → ℝ,
      η' = fun t => (if t ≤ b then v t else 0) - ε * m * (a + c - 2 * t) := ⟨_, rfl⟩
  refine ⟨η, η', ⟨?_, ?_, ?_, ⟨{b}, ?_⟩, ?_⟩, ?_⟩
  · -- continuity
    rw [hη]
    exact (jacobi_continuousOn_ite_le hab.le hbc.le hyCont continuousOn_const hyb).sub
      (by fun_prop : Continuous fun t : ℝ => ε * m * ((t - a) * (c - t))).continuousOn
  · rw [hη]; simp [hab.le, hya]
  · rw [hη]; simp [not_le.2 hbc]
  · -- derivative and its continuity off the break point
    intro t ht htB
    have htb : t ≠ b := by simpa using htB
    have hφt := (hφ t).const_mul (ε * m)
    rcases lt_or_gt_of_ne htb with hlt | hgt
    · have htI : t ∈ Ioo a b := ⟨ht.1, hlt⟩
      constructor
      · rw [hη, hη']
        have := (jacobi_hasDerivAt_ite_of_lt (g := fun _ => 0) hlt (hyAt t htI)).sub hφt
        convert this using 1
        simp [hlt.le]
      · rw [hη']
        refine ((hvAt t htI).continuousAt.sub (by fun_prop :
          Continuous fun t : ℝ => ε * m * (a + c - 2 * t)).continuousAt).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [le_of_lt (show s < b from hs)]
    · constructor
      · rw [hη, hη']
        have := (jacobi_hasDerivAt_ite_of_gt (f := y) hgt (hasDerivAt_const t (0 : ℝ))).sub hφt
        convert this using 1
        simp [not_le.2 hgt]
      · rw [hη']
        refine ((by fun_prop : Continuous fun t : ℝ =>
          (0 : ℝ) - ε * m * (a + c - 2 * t)).continuousAt (x := t)).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [not_le.2 (show b < s from hs)]
  · -- bounded derivative
    obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hvCont
    refine ⟨|V| + |ε * m| * (c - a), fun t ht => ?_⟩
    rw [hη']
    have hlin : |a + c - 2 * t| ≤ c - a := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpiece : |(if t ≤ b then v t else 0)| ≤ |V| := by
      split_ifs with htb
      · have := hV t ⟨ht.1, htb⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self V)
      · simp
    calc |(if t ≤ b then v t else 0) - ε * m * (a + c - 2 * t)|
        ≤ |(if t ≤ b then v t else 0)| + |ε * m * (a + c - 2 * t)| := abs_sub _ _
      _ ≤ |V| + |ε * m| * (c - a) := by
          rw [abs_mul]
          exact add_le_add hpiece (mul_le_mul_of_nonneg_left hlin (abs_nonneg _))
  · -- the index form is negative
    obtain ⟨g₁, hg₁⟩ : ∃ g : ℝ → ℝ, g = fun t =>
        if t ≤ b then v t * v t - k t * (y t * y t) else 0 := ⟨_, rfl⟩
    obtain ⟨g₂, hg₂⟩ : ∃ g : ℝ → ℝ, g = fun t =>
        if t ≤ b then v t * (a + c - 2 * t) - k t * (y t * ((t - a) * (c - t))) else 0 :=
      ⟨_, rfl⟩
    obtain ⟨g₃, hg₃⟩ : ∃ g : ℝ → ℝ, g = fun t =>
        (a + c - 2 * t) ^ 2 - k t * ((t - a) * (c - t)) ^ 2 := ⟨_, rfl⟩
    have hSplit : (fun t => η' t ^ 2 - k t * η t ^ 2) =
        fun t => (g₁ t - (2 * ε * m) * g₂ t) + (ε * m) ^ 2 * g₃ t := by
      funext t
      rw [hη, hη', hg₁, hg₂, hg₃]
      beta_reduce
      split_ifs <;> ring
    have hg₃int : IntervalIntegrable g₃ volume a c := by
      rw [hg₃]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    have hg₁int : IntervalIntegrable g₁ volume a c := by
      rw [hg₁]
      exact jacobi_intervalIntegrable_ite_le hab.le hbc.le
        ((hvCont.mul hvCont).sub (hk.continuousOn.mul (hyCont.mul hyCont))) continuousOn_const
    have hg₂int : IntervalIntegrable g₂ volume a c := by
      rw [hg₂]
      exact jacobi_intervalIntegrable_ite_le hab.le hbc.le
        ((hvCont.mul (by fun_prop : Continuous fun t : ℝ => a + c - 2 * t).continuousOn).sub
          (hk.continuousOn.mul (hyCont.mul
            (by fun_prop : Continuous fun t : ℝ => (t - a) * (c - t)).continuousOn)))
        continuousOn_const
    -- `∫ g₁ = [y v]` and `∫ g₂ = [v φ]` by the fundamental theorem of calculus off `b`
    have hI₁ : ∫ t in a..c, g₁ t = 0 := by
      have := integral_eq_of_hasDerivAt_off_countable_of_le
        (fun t => if t ≤ b then y t * v t else 0) g₁ hac.le (countable_singleton b)
        (jacobi_continuousOn_ite_le hab.le hbc.le (hyCont.mul hvCont) continuousOn_const
          (by simp [hyb]))
        (by
          intro t ht
          have htb : t ≠ b := ht.2
          rcases lt_or_gt_of_ne htb with hlt | hgt
          · have hd := jacobi_hasDerivAt_ite_of_lt (g := fun _ => (0 : ℝ)) hlt
              ((hyAt t ⟨ht.1.1, hlt⟩).mul (hvAt t ⟨ht.1.1, hlt⟩))
            convert hd using 1
            rw [hg₁]; simp only [ite_eq_left hlt.le]; ring
          · have hd := jacobi_hasDerivAt_ite_of_gt (f := fun t => y t * v t) hgt
              (hasDerivAt_const t (0 : ℝ))
            convert hd using 1
            rw [hg₁]; simp [not_le.2 hgt])
        hg₁int
      rw [this]
      simp [not_le.2 hbc, hab.le, hya]
    have hI₂ : ∫ t in a..c, g₂ t = m * φb := by
      have := integral_eq_of_hasDerivAt_off_countable_of_le
        (fun t => if t ≤ b then v t * ((t - a) * (c - t)) else m * φb) g₂ hac.le
        (countable_singleton b)
        (jacobi_continuousOn_ite_le hab.le hbc.le
          (hvCont.mul (by fun_prop : Continuous fun t : ℝ => (t - a) * (c - t)).continuousOn)
          continuousOn_const (by rw [hm, hφb]))
        (by
          intro t ht
          have htb : t ≠ b := ht.2
          rcases lt_or_gt_of_ne htb with hlt | hgt
          · have hd := jacobi_hasDerivAt_ite_of_lt (g := fun _ => m * φb) hlt
              ((hvAt t ⟨ht.1.1, hlt⟩).mul (hφ t))
            convert hd using 1
            rw [hg₂]; simp only [ite_eq_left hlt.le]; ring
          · have hd := jacobi_hasDerivAt_ite_of_gt
              (f := fun t => v t * ((t - a) * (c - t))) hgt (hasDerivAt_const t (m * φb))
            convert hd using 1
            rw [hg₂]; simp [not_le.2 hgt])
        hg₂int
      rw [this]
      simp [not_le.2 hbc, hab.le]
    have hIndex : jacobiIndexForm k a c η η' = ε * m ^ 2 * (ε * Q - 2 * φb) := by
      unfold jacobiIndexForm
      rw [hSplit, intervalIntegral.integral_add (hg₁int.sub (hg₂int.const_mul _))
        (hg₃int.const_mul _), intervalIntegral.integral_sub hg₁int (hg₂int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI₁, hI₂]
      have hQ' : ∫ t in a..c, g₃ t = Q := by rw [hg₃, hQ]
      rw [hQ']
      ring
    rw [hIndex]
    have hm2 : 0 < m ^ 2 := by positivity
    have : ε * Q - 2 * φb < 0 := by linarith
    have := mul_pos hεpos hm2
    nlinarith

/-- A conjugate pair on a geodesic defined for all parameters rules out nonnegativity of the
index form on some segment. -/
theorem jacobi_not_indexFormNonneg_of_conjugatePair {k : ℝ → ℝ} (hk : Continuous k)
    (hConj : JacobiConjugatePair k) : ¬ ∀ a c, a < c → JacobiIndexFormNonneg k a c := by
  intro hNonneg
  obtain ⟨a, b, hab, y, v, hSol, hya, hyb, hNonzero⟩ := hConj
  obtain ⟨η, η', hAdm, hNeg⟩ := jacobi_indexForm_neg_beyond_conjugate hk hab
    (lt_add_one b) hSol hya hyb hNonzero
  exact absurd (hNonneg a (b + 1) (hab.trans (lt_add_one b)) η η' hAdm) (not_le.2 hNeg)

/-- GR-45.2 with both the focusing input and the conjugate-point obstruction derived in the
scalar Jacobi model: complete geodesics with continuous tidal curvature satisfying the
convergence and generic conditions carry conjugate points, and a complete maximizing geodesic
has nonnegative index form on every segment (second-variation necessary condition). The
causal-line extraction remains an explicit input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_index {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (tidal : G → ℝ → ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (tidal g))
    (hConvergence : ∀ g, complete g → ∀ t, 0 ≤ tidal g t)
    (hGeneric : ∀ g, complete g → ∃ t, 0 < tidal g t)
    (hSecondVariation : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → JacobiIndexFormNonneg (tidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g :=
  hawking_penrose_incomplete_of_compact_time_level hTime axis hAxis hCoordinate hOrdered
    hCompact complete (fun g => complete g ∧ JacobiConjugatePair (tidal g)) maximizing hLine
    (fun g hg => ⟨hg, jacobi_conjugatePair_of_generic (hContinuous g hg) (hConvergence g hg)
      (hGeneric g hg)⟩)
    (fun g hConj hMax => jacobi_not_indexFormNonneg_of_conjugatePair (hContinuous g hConj.1)
      hConj.2 (hSecondVariation g hConj.1 hMax))

end Coelestis.GeneralRelativity
