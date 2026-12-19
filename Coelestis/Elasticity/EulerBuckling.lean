import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# EA-41 · Euler buckling of a pinned column (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/EulerBuckling.lean`, under the same
names. Catalogue id EA-41 (proposed).

**Setting.** A straight, linearly elastic column of length `L > 0` and bending stiffness `E I`
(`E, I > 0`), pinned at both ends and loaded by an axial compressive force `P > 0`. Small
deflections `w` obey `E I w'' + P w = 0` with `w(0) = w(L) = 0`. The deflection is a function on
all of `ℝ`, twice differentiable, satisfying the equation everywhere.

**Proof sketch.** Put `k = √(P/(E I)) > 0`, so `w'' = −k² w`. The function
`g = w − c sin(k x)` with `c k = w'(0)` has `g(0) = g'(0) = 0` and `g'' = −k² g`; its energy
`g'² + k² g²` has zero derivative, hence vanishes identically, so `g = 0` and `w = c sin(k x)`.
The boundary condition at `L` with `w ≠ 0` forces `sin(k L) = 0`, so `k L = n π` with `n ≥ 1`
(`k L > 0`), giving `P = n² π² E I / L²` and `w = c sin(n π x / L)`. Conversely the sine modes
solve the problem and are nonzero for `c ≠ 0` (value `c` at `x = L/(2n)`). The least such load is
`n = 1`: `P_cr = π² E I / L²`.
-/

namespace Coelestis.Elasticity

open Real

/-- `w` is a small-deflection equilibrium of a pinned–pinned column (bending stiffness `E I`,
length `L`, axial load `P`): `w` and `w'` are differentiable on `ℝ`, `E I w'' + P w = 0`
everywhere, and `w(0) = w(L) = 0`. -/
def IsPinnedColumnDeflection (E I L P : ℝ) (w : ℝ → ℝ) : Prop :=
  Differentiable ℝ w ∧ Differentiable ℝ (deriv w) ∧
    (∀ x, E * I * deriv (deriv w) x + P * w x = 0) ∧ w 0 = 0 ∧ w L = 0

/-- Energy argument: a solution of `g'' = −k² g` (`k > 0`) with `g(0) = g'(0) = 0` vanishes. -/
theorem harmonic_zero_of_initial_zero {k : ℝ} (hk : 0 < k) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (-(k ^ 2) * g x) x)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (x : ℝ) : g x = 0 := by
  have hE : ∀ y, HasDerivAt (fun t => g' t * g' t + k ^ 2 * (g t * g t)) 0 y := by
    intro y
    exact (((hg' y).mul (hg' y)).add (((hg y).mul (hg y)).const_mul (k ^ 2))).congr_deriv
      (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun y => (hE y).differentiableAt)
    (fun y => (hE y).deriv) x 0
  simp only [hg0, hg'0, mul_zero, add_zero] at hconst
  have hk2 : 0 < k ^ 2 := by positivity
  have h3 : k ^ 2 * (g x * g x) = 0 := by
    linarith [mul_self_nonneg (g' x), mul_nonneg hk2.le (mul_self_nonneg (g x))]
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hk2.ne')

/-- Derivative of a sine mode `c sin(a x)`. -/
theorem hasDerivAt_sineMode (a c x : ℝ) :
    HasDerivAt (fun y => c * Real.sin (a * y)) (c * a * Real.cos (a * x)) x :=
  ((((hasDerivAt_id' x).const_mul a).sin).const_mul c).congr_deriv (by ring)

/-- Derivative of `c a cos(a x)`. -/
theorem hasDerivAt_cosineMode (a c x : ℝ) :
    HasDerivAt (fun y => c * a * Real.cos (a * y)) (-(c * a ^ 2) * Real.sin (a * x)) x :=
  ((((hasDerivAt_id' x).const_mul a).cos).const_mul (c * a)).congr_deriv (by ring)

/-- Every sine mode `c sin(n π x / L)` is a deflection of the pinned column under the load
`P = n² π² E I / L²`. -/
theorem pinnedColumn_mode_isDeflection {E I L : ℝ} (hL : 0 < L) (n : ℕ) (c : ℝ) :
    IsPinnedColumnDeflection E I L ((n : ℝ) ^ 2 * π ^ 2 * E * I / L ^ 2)
      (fun x => c * Real.sin ((n : ℝ) * π / L * x)) := by
  have hL0 : L ≠ 0 := hL.ne'
  unfold IsPinnedColumnDeflection
  set a : ℝ := (n : ℝ) * π / L with ha
  have hd1 : deriv (fun x => c * Real.sin (a * x)) = fun x => c * a * Real.cos (a * x) :=
    funext fun x => (hasDerivAt_sineMode a c x).deriv
  have hd2 : deriv (fun x => c * a * Real.cos (a * x)) =
      fun x => -(c * a ^ 2) * Real.sin (a * x) :=
    funext fun x => (hasDerivAt_cosineMode a c x).deriv
  refine ⟨fun x => (hasDerivAt_sineMode a c x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hd1]
    exact fun x => (hasDerivAt_cosineMode a c x).differentiableAt
  · intro x
    simp only [hd1, hd2]
    rw [ha]
    ring
  · simp
  · have haL : a * L = (n : ℝ) * π := by
      rw [ha, div_mul_cancel₀ _ hL0]
    simp only [haL, Real.sin_nat_mul_pi, mul_zero]

/-- A sine mode with `n ≥ 1` and `c ≠ 0` is not identically zero. -/
theorem pinnedColumn_mode_ne_zero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : c ≠ 0) : (fun x => c * Real.sin ((n : ℝ) * π / L * x)) ≠ 0 := by
  intro h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx := congrFun h (L / (2 * n))
  have harg : (n : ℝ) * π / L * (L / (2 * n)) = π / 2 := by
    rw [show (n : ℝ) * π / L * (L / (2 * n)) = π / 2 * ((n * L) / (n * L)) by ring,
      div_self (mul_pos hnR hL).ne', mul_one]
  simp only [Pi.zero_apply, harg, Real.sin_pi_div_two, mul_one] at hx
  exact hc hx

/-- Classification: a nonzero deflection under `P > 0` forces `P = n² π² E I / L²` for some
`n ≥ 1`, and the deflection is then `c sin(n π x / L)` with `c ≠ 0`. -/
theorem pinnedColumn_classification {E I L P : ℝ} (hE : 0 < E) (hI : 0 < I) (hL : 0 < L)
    (hP : 0 < P) {w : ℝ → ℝ} (hw : IsPinnedColumnDeflection E I L P w) (hne : w ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ P = (n : ℝ) ^ 2 * π ^ 2 * E * I / L ^ 2 ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x, w x = c * Real.sin ((n : ℝ) * π / L * x) := by
  unfold IsPinnedColumnDeflection at hw
  obtain ⟨hwd, hwd', hode, hw0, hwL⟩ := hw
  have hEI : E * I ≠ 0 := (mul_pos hE hI).ne'
  have hq : 0 < P / (E * I) := div_pos hP (mul_pos hE hI)
  set k : ℝ := Real.sqrt (P / (E * I))
  have hk : 0 < k := Real.sqrt_pos.mpr hq
  have hk0 : k ≠ 0 := hk.ne'
  have hk2 : k ^ 2 = P / (E * I) := Real.sq_sqrt hq.le
  -- the equation in normal form `w'' = −k² w`
  have hw'' : ∀ x, deriv (deriv w) x = -(k ^ 2) * w x := by
    intro x
    have h := hode x
    rw [hk2]
    calc deriv (deriv w) x = E * I * deriv (deriv w) x / (E * I) := by
          rw [mul_div_cancel_left₀ _ hEI]
      _ = -(P * w x) / (E * I) := by
          rw [show E * I * deriv (deriv w) x = -(P * w x) by linarith]
      _ = -(P / (E * I)) * w x := by ring
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * k = deriv w 0 := ⟨deriv w 0 / k, div_mul_cancel₀ _ hk0⟩
  -- uniqueness: `w = c sin(k x)`
  have hshape : ∀ x, w x = c * Real.sin (k * x) := by
    intro x
    have hzero : w x - c * Real.sin (k * x) = 0 := harmonic_zero_of_initial_zero hk
      (g := fun y => w y - c * Real.sin (k * y))
      (g' := fun y => deriv w y - c * k * Real.cos (k * y))
      (fun y => ((hwd y).hasDerivAt.sub (hasDerivAt_sineMode k c y)))
      (fun y => ((hwd' y).hasDerivAt.sub (hasDerivAt_cosineMode k c y)).congr_deriv
        (by
          show deriv (deriv w) y - -(c * k ^ 2) * Real.sin (k * y) =
            -(k ^ 2) * (w y - c * Real.sin (k * y))
          rw [hw'' y]
          ring))
      (by simp [hw0])
      (by
        show deriv w 0 - c * k * Real.cos (k * 0) = 0
        rw [mul_zero, Real.cos_zero, mul_one, hc, sub_self]) x
    linarith [hzero]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (funext fun x => by simpa using hshape x)
  -- boundary condition at `L`
  have hsin : Real.sin (k * L) = 0 := by
    have h := hshape L
    rw [hwL] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact absurd h' hc0
    · exact h'
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hkL : 0 < k * L := mul_pos hk hL
  have hmpos : (0 : ℝ) < m := by
    by_contra hcon
    push_neg at hcon
    nlinarith [Real.pi_pos]
  have hm0 : 0 ≤ m := by exact_mod_cast hmpos.le
  lift m to ℕ using hm0
  push_cast at hm hmpos
  have hkval : k = (m : ℝ) * π / L := (eq_div_iff hL.ne').mpr hm.symm
  have hm1 : 1 ≤ m := by
    have hm' : 0 < m := by exact_mod_cast hmpos
    omega
  refine ⟨m, hm1, ?_, c, hc0, ?_⟩
  · have hPk : P = k ^ 2 * (E * I) := by
      rw [hk2, div_mul_cancel₀ _ hEI]
    rw [hPk, hkval]
    ring
  · intro x
    rw [hshape x, hkval]

/-- Euler buckling of a pinned column: for `P > 0` a nonzero deflection exists iff
`P = n² π² E I / L²` for some integer `n ≥ 1`. -/
theorem pinnedColumn_nontrivial_iff {E I L P : ℝ} (hE : 0 < E) (hI : 0 < I) (hL : 0 < L)
    (hP : 0 < P) :
    (∃ w : ℝ → ℝ, IsPinnedColumnDeflection E I L P w ∧ w ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ P = (n : ℝ) ^ 2 * π ^ 2 * E * I / L ^ 2 := by
  constructor
  · rintro ⟨w, hw, hne⟩
    obtain ⟨n, hn, hPn, -⟩ := pinnedColumn_classification hE hI hL hP hw hne
    exact ⟨n, hn, hPn⟩
  · rintro ⟨n, hn, hPn⟩
    subst hPn
    exact ⟨_, pinnedColumn_mode_isDeflection hL n 1, pinnedColumn_mode_ne_zero hL hn one_ne_zero⟩

/-- Euler critical load: `P_cr = π² E I / L²` is the least positive load admitting a nonzero
deflection of the pinned column. -/
theorem euler_critical_load {E I L : ℝ} (hE : 0 < E) (hI : 0 < I) (hL : 0 < L) :
    IsLeast {P : ℝ | 0 < P ∧ ∃ w : ℝ → ℝ, IsPinnedColumnDeflection E I L P w ∧ w ≠ 0}
      (π ^ 2 * E * I / L ^ 2) := by
  have hpos : 0 < π ^ 2 * E * I / L ^ 2 :=
    div_pos (mul_pos (mul_pos (pow_pos Real.pi_pos 2) hE) hI) (pow_pos hL 2)
  constructor
  · show 0 < π ^ 2 * E * I / L ^ 2 ∧
      ∃ w : ℝ → ℝ, IsPinnedColumnDeflection E I L (π ^ 2 * E * I / L ^ 2) w ∧ w ≠ 0
    refine ⟨hpos, (pinnedColumn_nontrivial_iff hE hI hL hpos).mpr ⟨1, le_rfl, ?_⟩⟩
    norm_num
  · rintro P ⟨hP, hex⟩
    obtain ⟨n, hn, hPn⟩ := (pinnedColumn_nontrivial_iff hE hI hL hP).mp hex
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [hPn]
    calc π ^ 2 * E * I / L ^ 2 = 1 * (π ^ 2 * E * I / L ^ 2) := by ring
      _ ≤ (n : ℝ) ^ 2 * (π ^ 2 * E * I / L ^ 2) := mul_le_mul_of_nonneg_right hn2 hpos.le
      _ = (n : ℝ) ^ 2 * π ^ 2 * E * I / L ^ 2 := by ring

end Coelestis.Elasticity
