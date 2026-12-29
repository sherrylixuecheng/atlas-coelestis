import Coelestis.GeneralRelativity.HawkingPenroseCompactLevel
import CRNT.Analysis.LinearODE

/-!
# GR-45 · Conjugate points on complete geodesics from convergence and genericity (scalar Jacobi equation)

Along a causal geodesic with one transverse direction (a timelike geodesic of a
two-dimensional spacetime), Jacobi fields satisfy the scalar Jacobi equation
`y'' + k(t) y = 0`, where `k(t) = R_ab K^a K^b` is the tidal curvature along the tangent `K`.
The timelike convergence condition is `k ≥ 0`; the generic condition for one transverse
direction is `k(t₀) ≠ 0` at some parameter, hence `k(t₀) > 0`.

Focusing step of the Hawking–Penrose theorem (Hawking and Penrose 1970): if the geodesic is complete, the
Jacobi field with `y(t₀) = 1`, `y'(t₀) = 0` vanishes both before and after `t₀`, so the
geodesic carries a pair of conjugate points. Proof: while `y > 0` the field is concave,
`y'` is nonincreasing and `y ≤ 1`; on a short window after `t₀` where `k ≥ k(t₀)/2` the
field stays above `1/2`, so `y'` drops below `-k(t₀) δ / 4`, and `y` reaches zero within an
explicit time. Reflecting the parameter gives the earlier zero. Global solutions on compact
intervals come from `CRNT.exists_linear_ode_Icc`; the two halves are glued at `t₀`.

This discharges the assumed focusing input `hFocus` of
`hawking_penrose_incomplete_of_compact_time_level` (GR-45.2) in the scalar Jacobi model:
`hawking_penrose_incomplete_of_compact_time_level_jacobi` keeps the causal-line extraction
`hLine` and the conjugate-point obstruction `hObstruction` as hypotheses. Not covered:
the matrix Jacobi equation for more than one transverse direction (where the generic
condition enters through the shear term), and null geodesics.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology

/-- A pair of conjugate points of the scalar Jacobi equation `y'' + k y = 0`: a solution on
`[a, b]`, `a < b`, vanishing at both ends and nonzero somewhere. -/
def JacobiConjugatePair (k : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∃ y v : ℝ → ℝ,
    (∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc a b) t) ∧
    y a = 0 ∧ y b = 0 ∧ ∃ t ∈ Icc a b, y t ≠ 0

/-- Increment bound from an upper derivative bound on a subinterval. -/
theorem jacobi_increment_le {f f' : ℝ → ℝ} {a b p q C : ℝ} (hap : a ≤ p) (hpq : p ≤ q)
    (hqb : q ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hC : ∀ t ∈ Ioo p q, f' t ≤ C) : f q - f p ≤ C * (q - p) := by
  have hCont : ContinuousOn f (Icc p q) := fun t ht =>
    ((hf t ⟨hap.trans ht.1, ht.2.trans hqb⟩).continuousWithinAt).mono (Icc_subset_Icc hap hqb)
  have hMono : MonotoneOn (fun t => C * t - f t) (Icc p q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q) (f' := fun t => C - f' t)
      ((continuousOn_const.mul continuousOn_id).sub hCont) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have hfx := (hf x ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
      have hLin : HasDerivAt (fun t => C * t) C x := by
        simpa using (hasDerivAt_id x).const_mul C
      exact (hLin.sub hfx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      linarith [hC x hx]
  have hpq' : C * p - f p ≤ C * q - f q := hMono ⟨le_refl p, hpq⟩ ⟨hpq, le_refl q⟩ hpq
  linarith

/-- Increment bound from a lower derivative bound on a subinterval. -/
theorem jacobi_le_increment {f f' : ℝ → ℝ} {a b p q C : ℝ} (hap : a ≤ p) (hpq : p ≤ q)
    (hqb : q ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hC : ∀ t ∈ Ioo p q, C ≤ f' t) : C * (q - p) ≤ f q - f p := by
  have hNeg : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => -f t) (-f' t) (Icc a b) t :=
    fun t ht => (hf t ht).neg
  have hBound : ∀ t ∈ Ioo p q, -f' t ≤ -C := fun t ht => by linarith [hC t ht]
  have h : -f q - -f p ≤ -C * (q - p) := jacobi_increment_le hap hpq hqb hNeg hBound
  linarith

/-- Global solutions of the scalar Jacobi equation on `[t₀, t₀ + T]` for any initial data. -/
theorem jacobi_exists_forward {k : ℝ → ℝ} (hk : Continuous k) (t₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (y₀ v₀ : ℝ) :
    ∃ y v : ℝ → ℝ, y t₀ = y₀ ∧ v t₀ = v₀ ∧ ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt y (v t) (Icc t₀ (t₀ + T)) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc t₀ (t₀ + T)) t := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ x, A x = (x.2, 0) :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0, fun x => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ x, N x = (0, -x.1) :=
    ⟨(0 : ℝ × ℝ →L[ℝ] ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ), fun x => rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ, B = fun s => A + k (t₀ + s) • N :=
    ⟨_, rfl⟩
  have hB : ContinuousOn B (Icc 0 T) := by
    rw [hBdef]
    exact (continuous_const.add ((hk.comp (continuous_const.add continuous_id)).smul
      continuous_const)).continuousOn
  have hBApply : ∀ s (x : ℝ × ℝ), B s x = (x.2, -(k (t₀ + s) * x.1)) := by
    intro s x
    rw [hBdef, add_apply, smul_apply, hA, hN]
    ext <;> simp
  obtain ⟨φ, hφ0, hφ⟩ := CRNT.exists_linear_ode_Icc B hT hB (y₀, v₀)
  refine ⟨fun t => (φ (t - t₀)).1, fun t => (φ (t - t₀)).2, ?_, ?_, ?_⟩
  · show (φ (t₀ - t₀)).1 = y₀
    rw [sub_self, hφ0]
  · show (φ (t₀ - t₀)).2 = v₀
    rw [sub_self, hφ0]
  intro t ht
  have hs : t - t₀ ∈ Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hShift : HasDerivWithinAt (fun t => t - t₀) 1 (Icc t₀ (t₀ + T)) t :=
    ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
  have hMaps : MapsTo (fun t => t - t₀) (Icc t₀ (t₀ + T)) (Icc 0 T) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hComp := HasDerivWithinAt.scomp (h := fun t => t - t₀) t (hφ (t - t₀) hs) hShift hMaps
  rw [one_smul, hBApply] at hComp
  have hAdd : t₀ + (t - t₀) = t := by ring
  rw [hAdd] at hComp
  constructor
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hComp
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hComp

/-- Forward focusing: the Jacobi field with `y(t₀) = 1`, `y'(t₀) = 0` vanishes within an explicit
time when `k ≥ 0` and `k(t₀) > 0`. -/
theorem jacobi_forward_zero {k : ℝ → ℝ} (hk : Continuous k) (hNonneg : ∀ t, 0 ≤ k t)
    {t₀ : ℝ} (hPos : 0 < k t₀) :
    ∃ T > 0, ∀ y v : ℝ → ℝ, (∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt y (v t) (Icc t₀ (t₀ + T)) t ∧
      HasDerivWithinAt v (-(k t * y t)) (Icc t₀ (t₀ + T)) t) →
      y t₀ = 1 → v t₀ = 0 → ∃ b ∈ Ioc t₀ (t₀ + T), y b = 0 := by
  set k₀ := k t₀ with hk₀
  obtain ⟨ε, hε, hNear⟩ := Metric.continuous_iff.1 hk t₀ (k₀ / 2) (by positivity)
  set δ := min (ε / 2) (1 / (4 * (k₀ + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδk : 4 * k₀ * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (4 * (k₀ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδ1 : δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (k₀ + 1)) := min_le_right _ _
    have h2 : 1 / (4 * (k₀ + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hWindow : ∀ t, t₀ ≤ t → t ≤ t₀ + δ → k₀ / 2 ≤ k t ∧ k t ≤ 2 * k₀ := by
    intro t h1 h2
    have hd : dist t t₀ < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hNear t hd
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  set c := k₀ * δ / 4 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨δ + 2 / c, by positivity, ?_⟩
  intro y v hSol hy0 hv0
  set T := δ + 2 / c with hT
  have hTδ : δ < T := by have : 0 < 2 / c := by positivity
                         linarith
  have hy : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt y (v t) (Icc t₀ (t₀ + T)) t :=
    fun t ht => (hSol t ht).1
  have hv : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt v (-(k t * y t)) (Icc t₀ (t₀ + T)) t :=
    fun t ht => (hSol t ht).2
  by_contra hNoZero
  push Not at hNoZero
  -- the field stays positive on the whole interval
  have hPosY : ∀ s ∈ Icc t₀ (t₀ + T), 0 < y s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hCont : ContinuousOn y (Icc t₀ s) := fun u hu =>
      ((hy u ⟨hu.1, hu.2.trans hs.2⟩).continuousWithinAt).mono (Icc_subset_Icc le_rfl hs.2)
    obtain ⟨b, hb, hyb⟩ := intermediate_value_Icc' hs.1 hCont ⟨hle, by rw [hy0]; norm_num⟩
    have hbne : b ≠ t₀ := by rintro rfl; rw [hy0] at hyb; norm_num at hyb
    exact hNoZero b ⟨lt_of_le_of_ne hb.1 (Ne.symm hbne), hb.2.trans hs.2⟩ hyb
  have hIn : ∀ {p q t}, t₀ ≤ p → q ≤ t₀ + T → t ∈ Ioo p q → t ∈ Icc t₀ (t₀ + T) :=
    fun h1 h2 ht => ⟨h1.trans ht.1.le, ht.2.le.trans h2⟩
  -- `v` is nonincreasing
  have hvAnti : ∀ p q, t₀ ≤ p → p ≤ q → q ≤ t₀ + T → v q ≤ v p := by
    intro p q hp hpq hq
    have := jacobi_increment_le (C := 0) hp hpq hq hv fun t ht => by
      have := hPosY t (hIn hp hq ht)
      have := hNonneg t
      nlinarith
    linarith
  have hvNonpos : ∀ s ∈ Icc t₀ (t₀ + T), v s ≤ 0 := fun s hs => by
    have := hvAnti t₀ s le_rfl hs.1 hs.2; linarith
  have hyLe : ∀ s ∈ Icc t₀ (t₀ + T), y s ≤ 1 := fun s hs => by
    have := jacobi_increment_le (C := 0) le_rfl hs.1 hs.2 hy fun t ht =>
      hvNonpos t (hIn le_rfl hs.2 ht)
    linarith
  have hδT : t₀ + δ ≤ t₀ + T := by linarith
  -- on the window, `v ≥ -2 k₀ (t - t₀)`
  have hvLower : ∀ s, t₀ ≤ s → s ≤ t₀ + δ → -(2 * k₀) * (s - t₀) ≤ v s := by
    intro s h1 h2
    have := jacobi_le_increment (C := -(2 * k₀)) le_rfl h1 (h2.trans hδT) hv fun t ht => by
      have hmem := hIn le_rfl (h2.trans hδT) ht
      have hk := (hWindow t ht.1.le (ht.2.le.trans h2)).2
      have hyp := hPosY t hmem
      have hy1 := hyLe t hmem
      have := hNonneg t
      nlinarith
    linarith
  -- on the window, `y ≥ 1/2`
  have hyHalf : ∀ s, t₀ ≤ s → s ≤ t₀ + δ → 1 / 2 ≤ y s := by
    intro s h1 h2
    have := jacobi_le_increment (C := -(2 * k₀) * δ) le_rfl h1 (h2.trans hδT) hy fun t ht => by
      have := hvLower t ht.1.le (ht.2.le.trans h2)
      have : t - t₀ ≤ δ := by linarith [ht.2]
      nlinarith
    have hk0 : 0 ≤ k₀ := hPos.le
    have : (2 * k₀) * δ * (s - t₀) ≤ 1 / 2 := by
      have hs : s - t₀ ≤ δ := by linarith
      have h3 : (2 * k₀) * δ * (s - t₀) ≤ (2 * k₀) * δ * δ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      nlinarith
    linarith
  -- at the end of the window, `v ≤ -c`
  have hvEnd : v (t₀ + δ) ≤ -c := by
    have := jacobi_increment_le (C := -(k₀ / 4)) le_rfl (by linarith) hδT hv fun t ht => by
      have hk := (hWindow t ht.1.le ht.2.le).1
      have hyh := hyHalf t ht.1.le ht.2.le
      have : k₀ / 4 ≤ k t * y t := by nlinarith
      linarith
    rw [hv0, hc] at *
    nlinarith
  -- afterwards `y` decreases at rate at least `c`
  have hyEnd : y (t₀ + T) - y (t₀ + δ) ≤ -c * ((t₀ + T) - (t₀ + δ)) :=
    jacobi_increment_le (C := -c) (by linarith) hδT le_rfl hy fun t ht => by
      have := hvAnti (t₀ + δ) t (by linarith) ht.1.le ht.2.le
      linarith
  have hyδ := hyLe (t₀ + δ) ⟨by linarith, hδT⟩
  have hyT := hPosY (t₀ + T) ⟨by linarith, le_rfl⟩
  have hProd : c * ((t₀ + T) - (t₀ + δ)) = 2 := by
    rw [hT]; field_simp; ring
  nlinarith

/-- Glue two one-sided derivatives at an interior point. -/
theorem jacobi_hasDerivWithinAt_glue {f g f' g' : ℝ → ℝ} {a c b t : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) (ht : t ∈ Icc a b)
    (hf : ∀ s ∈ Icc a c, HasDerivWithinAt f (f' s) (Icc a c) s)
    (hg : ∀ s ∈ Icc c b, HasDerivWithinAt g (g' s) (Icc c b) s)
    (hVal : f c = g c) (hDer : f' c = g' c) :
    HasDerivWithinAt (fun s => if s ≤ c then f s else g s) (if t ≤ c then f' t else g' t)
      (Icc a b) t := by
  have hLeft : ∀ s ∈ Icc a c, (fun s => if s ≤ c then f s else g s) s = f s :=
    fun s hs => ite_eq_left hs.2
  have hRight : ∀ s ∈ Icc c b, (fun s => if s ≤ c then f s else g s) s = g s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; simp [hVal]
    · simp [not_le.2 h]
  rcases lt_trichotomy t c with htc | rfl | htc
  · rw [ite_eq_left htc.le]
    refine ((hf t ⟨ht.1, htc.le⟩).congr_of_mem hLeft ⟨ht.1, htc.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio c, isOpen_Iio, htc, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
  · rw [ite_eq_left le_rfl]
    have h1 := (hf t ⟨ht.1, le_rfl⟩).congr_of_mem hLeft ⟨ht.1, le_rfl⟩
    have h2 := (hg t ⟨le_rfl, ht.2⟩).congr_of_mem hRight ⟨le_rfl, ht.2⟩
    rw [← hDer] at h2
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hac hcb] at this
  · rw [ite_eq_right (not_le.2 htc)]
    refine ((hg t ⟨htc.le, ht.2⟩).congr_of_mem hRight ⟨htc.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi c, isOpen_Ioi, htc, fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩

/-- Focusing on a complete geodesic with one transverse direction: under the convergence
condition `k ≥ 0` and the generic condition `k(t₀) > 0`, the scalar Jacobi equation has a pair
of conjugate points. -/
theorem jacobi_conjugatePair_of_generic {k : ℝ → ℝ} (hk : Continuous k)
    (hNonneg : ∀ t, 0 ≤ k t) (hGeneric : ∃ t, 0 < k t) : JacobiConjugatePair k := by
  obtain ⟨t₀, hPos⟩ := hGeneric
  -- forward half
  obtain ⟨T₁, hT₁, hZero₁⟩ := jacobi_forward_zero hk hNonneg hPos
  obtain ⟨yf, vf, hyf0, hvf0, hSolf⟩ := jacobi_exists_forward hk t₀ hT₁.le 1 0
  obtain ⟨b, hb, hyfb⟩ := hZero₁ yf vf hSolf hyf0 hvf0
  -- backward half, by reflection `t ↦ 2 t₀ - t`
  obtain ⟨kr, hkr⟩ : ∃ kr : ℝ → ℝ, kr = fun s => k (2 * t₀ - s) := ⟨_, rfl⟩
  have hkrCont : Continuous kr := by rw [hkr]; exact hk.comp (continuous_const.sub continuous_id)
  have hkrPos : 0 < kr t₀ := by
    rw [hkr]; show 0 < k (2 * t₀ - t₀); rw [show 2 * t₀ - t₀ = t₀ by ring]; exact hPos
  have hkrNonneg : ∀ t, 0 ≤ kr t := fun t => by rw [hkr]; exact hNonneg _
  obtain ⟨T₂, hT₂, hZero₂⟩ := jacobi_forward_zero hkrCont hkrNonneg hkrPos
  obtain ⟨z, w, hz0, hw0, hSolr⟩ := jacobi_exists_forward hkrCont t₀ hT₂.le 1 0
  obtain ⟨b₂, hb₂, hzb⟩ := hZero₂ z w hSolr hz0 hw0
  obtain ⟨yb, hyb⟩ : ∃ yb : ℝ → ℝ, yb = fun t => z (2 * t₀ - t) := ⟨_, rfl⟩
  obtain ⟨vb, hvb⟩ : ∃ vb : ℝ → ℝ, vb = fun t => -w (2 * t₀ - t) := ⟨_, rfl⟩
  have hRefl : MapsTo (fun t => 2 * t₀ - t) (Icc (t₀ - T₂) t₀) (Icc t₀ (t₀ + T₂)) :=
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hSolb : ∀ t ∈ Icc (t₀ - T₂) t₀, HasDerivWithinAt yb (vb t) (Icc (t₀ - T₂) t₀) t ∧
      HasDerivWithinAt vb (-(k t * yb t)) (Icc (t₀ - T₂) t₀) t := by
    intro t ht
    have hRef : HasDerivWithinAt (fun t => 2 * t₀ - t) (-1) (Icc (t₀ - T₂) t₀) t := by
      simpa using ((hasDerivAt_id t).const_sub (2 * t₀)).hasDerivWithinAt
    obtain ⟨hz, hw⟩ := hSolr (2 * t₀ - t) (hRefl ht)
    have hzc := HasDerivWithinAt.scomp (h := fun t => 2 * t₀ - t) t hz hRef hRefl
    have hwc := (HasDerivWithinAt.scomp (h := fun t => 2 * t₀ - t) t hw hRef hRefl).neg
    have hkt : kr (2 * t₀ - t) = k t := by rw [hkr]; show k (2 * t₀ - (2 * t₀ - t)) = k t; congr 1; ring
    constructor
    · rw [hyb, hvb]
      convert hzc using 1 <;> first | rfl | simp
    · rw [hyb, hvb]
      convert hwc using 1 <;> first | rfl | (rw [hkt]; simp)
  -- the glued field on `[2 t₀ - b₂, b]`
  set a := 2 * t₀ - b₂ with ha
  have hat : a < t₀ := by linarith [hb₂.1]
  have haT : t₀ - T₂ ≤ a := by linarith [hb₂.2]
  refine ⟨a, b, hat.trans hb.1, fun t => if t ≤ t₀ then yb t else yf t,
    fun t => if t ≤ t₀ then vb t else vf t, ?_, ?_, ?_, ⟨t₀, ⟨hat.le, hb.1.le⟩, ?_⟩⟩
  · intro t ht
    have hbL : ∀ s ∈ Icc a t₀, s ∈ Icc (t₀ - T₂) t₀ := fun s hs => ⟨haT.trans hs.1, hs.2⟩
    have hbR : ∀ s ∈ Icc t₀ b, s ∈ Icc t₀ (t₀ + T₁) := fun s hs => ⟨hs.1, hs.2.trans hb.2⟩
    have hSubL : Icc a t₀ ⊆ Icc (t₀ - T₂) t₀ := Icc_subset_Icc haT le_rfl
    have hSubR : Icc t₀ b ⊆ Icc t₀ (t₀ + T₁) := Icc_subset_Icc le_rfl hb.2
    have hyb0 : yb t₀ = 1 := by
      rw [hyb]; show z (2 * t₀ - t₀) = 1; rw [show 2 * t₀ - t₀ = t₀ by ring, hz0]
    have hvb0 : vb t₀ = 0 := by
      rw [hvb]; show -w (2 * t₀ - t₀) = 0; rw [show 2 * t₀ - t₀ = t₀ by ring, hw0]; simp
    constructor
    · exact jacobi_hasDerivWithinAt_glue hat.le hb.1.le ht
        (fun s hs => ((hSolb s (hbL s hs)).1).mono hSubL)
        (fun s hs => ((hSolf s (hbR s hs)).1).mono hSubR)
        (by rw [hyb0, hyf0]) (by rw [hvb0, hvf0])
    · have := jacobi_hasDerivWithinAt_glue (f' := fun s => -(k s * yb s))
        (g' := fun s => -(k s * yf s)) hat.le hb.1.le ht
        (fun s hs => ((hSolb s (hbL s hs)).2).mono hSubL)
        (fun s hs => ((hSolf s (hbR s hs)).2).mono hSubR)
        (by rw [hvb0, hvf0]) (by rw [hyb0, hyf0])
      convert this using 1
      beta_reduce
      split_ifs <;> rfl
  · beta_reduce
    rw [ite_eq_left hat.le, hyb, ha]
    beta_reduce
    rw [show 2 * t₀ - (2 * t₀ - b₂) = b₂ by ring, hzb]
  · beta_reduce
    rw [ite_eq_right (not_le.2 hb.1), hyfb]
  · beta_reduce
    rw [ite_eq_left le_rfl, hyb]
    beta_reduce
    rw [show 2 * t₀ - t₀ = t₀ by ring, hz0]
    norm_num

/-- GR-45.2 with the focusing input derived: in the scalar Jacobi model, the convergence and
generic conditions along complete geodesics replace the assumed `hFocus`. The causal-line
extraction and the conjugate-point obstruction to maximization remain explicit inputs. -/
theorem hawking_penrose_incomplete_of_compact_time_level_jacobi {M G : Type*}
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
    (hObstruction : ∀ g, JacobiConjugatePair (tidal g) → ¬ maximizing g) :
    ∃ g, maximizing g ∧ ¬ complete g :=
  hawking_penrose_incomplete_of_compact_time_level hTime axis hAxis hCoordinate hOrdered
    hCompact complete (fun g => JacobiConjugatePair (tidal g)) maximizing hLine
    (fun g hg => jacobi_conjugatePair_of_generic (hContinuous g hg) (hConvergence g hg)
      (hGeneric g hg)) hObstruction

end Coelestis.GeneralRelativity
