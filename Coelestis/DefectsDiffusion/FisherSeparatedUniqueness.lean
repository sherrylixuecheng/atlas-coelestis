import Coelestis.DefectsDiffusion.FisherQuasisteady
import Coelestis.DefectsDiffusion.FisherCoupledTemporalMode

/-!
# DD-09 · Uniqueness of the decaying separated mode

For a positive temporal rate s, take a separated grain profile
exp(st) V(x) W(z) and normalize V(0)=1. The bulk heat equation and decay
in the transverse direction determine V and its wall derivative. This
fixes the leakage coefficient in the storage equation for W, so decay and
prescribed surface concentration determine W as well. The theorem applies to
separated exponentially driven data with smooth extensions of the profiles
to the real line. The converse constructs those factors, and amplitude scaling
verifies the corresponding bulk and wall PDEs. General histories remain open.
-/

set_option autoImplicit false
namespace Coelestis.DefectsDiffusion

open Filter
open scoped Topology

/-- The two decaying factors and the transverse wall flux are uniquely
forced by the separated coupled Fisher equations. -/
theorem fisher_separated_mode_unique (s D Dgb η c₀ : ℝ)
    (hs : 0 < s) (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (hc₀ : 0 < c₀)
    (V dV W dW : ℝ → ℝ) (hV0 : V 0 = 1) (hW0 : W 0 = c₀)
    (hVDecay : Tendsto V atTop (𝓝 0)) (hWDecay : Tendsto W atTop (𝓝 0))
    (hV' : ∀ x, HasDerivAt V (dV x) x)
    (hBulk : ∀ x, HasDerivAt dV ((s / D) * V x) x)
    (hW' : ∀ z, HasDerivAt W (dW z) z)
    (hWall : ∀ z, HasDerivAt dW (((s - η * D * dV 0) / Dgb) * W z) z) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    (∀ x, V x = Real.exp (-a * x)) ∧ dV 0 = -a ∧
      (∀ z, W z = c₀ * Real.exp (-b * z)) := by
  let a := Real.sqrt (s / D)
  let b := Real.sqrt ((s + η * D * a) / Dgb)
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hs hD)
  have ha₂ : a ^ 2 = s / D := Real.sq_sqrt (div_nonneg hs.le hD.le)
  have hV (x : ℝ) : V x = Real.exp (-a * x) := by
    simpa only [one_mul] using
      (fisher_quasisteady_profile a 1 ha zero_lt_one V dV hV'
        (by simpa only [ha₂] using hBulk) hV0 hVDecay x).1
  have hFlux : dV 0 = -a := by
    have hExp : HasDerivAt V (-a) 0 := by
      rw [show V = (fun x => Real.exp (-a * x)) from funext hV]
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (-a)).exp)
    exact (hV' 0).unique hExp
  have hLeak : 0 ≤ η * D * a := mul_nonneg (mul_nonneg hη hD.le) ha.le
  have hRate : 0 < (s + η * D * a) / Dgb :=
    div_pos (add_pos_of_pos_of_nonneg hs hLeak) hDgb
  have hb : 0 < b := Real.sqrt_pos.2 hRate
  have hb₂ : b ^ 2 = (s + η * D * a) / Dgb := Real.sq_sqrt hRate.le
  have hCoef : (s - η * D * dV 0) / Dgb = b ^ 2 := by
    rw [hFlux, hb₂]
    ring
  change (∀ x, V x = Real.exp (-a * x)) ∧ dV 0 = -a ∧
    (∀ z, W z = c₀ * Real.exp (-b * z))
  refine ⟨hV, hFlux, fun z => ?_⟩
  exact (fisher_quasisteady_profile b c₀ hb hc₀ W dW hW'
    (by simpa only [hCoef] using hWall) hW0 hWDecay z).1

/-- The normalized decaying separated factors satisfy the Fisher equations
exactly when they are the transverse and longitudinal exponentials. -/
theorem fisher_separated_mode_factors_iff (s D Dgb η c₀ : ℝ)
    (hs : 0 < s) (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (hc₀ : 0 < c₀)
    (V W : ℝ → ℝ) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    (V 0 = 1 ∧ W 0 = c₀ ∧ Tendsto V atTop (𝓝 0) ∧ Tendsto W atTop (𝓝 0) ∧
      ∃ dV dW : ℝ → ℝ,
        (∀ x, HasDerivAt V (dV x) x) ∧
        (∀ x, HasDerivAt dV ((s / D) * V x) x) ∧
        (∀ z, HasDerivAt W (dW z) z) ∧
        (∀ z, HasDerivAt dW (((s - η * D * dV 0) / Dgb) * W z) z)) ↔
    V = (fun x => Real.exp (-a * x)) ∧ W = (fun z => c₀ * Real.exp (-b * z)) := by
  let a := Real.sqrt (s / D)
  let b := Real.sqrt ((s + η * D * a) / Dgb)
  constructor
  · rintro ⟨hV0, hW0, hVDecay, hWDecay, dV, dW, hV', hBulk, hW', hWall⟩
    obtain ⟨hV, _, hW⟩ :=
      fisher_separated_mode_unique s D Dgb η c₀ hs hD hDgb hη hc₀
        V dV W dW hV0 hW0 hVDecay hWDecay hV' hBulk hW' hWall
    exact ⟨funext hV, funext hW⟩
  · rintro ⟨rfl, rfl⟩
    have ha : 0 < a := Real.sqrt_pos.2 (div_pos hs hD)
    have haSq : a ^ 2 = s / D := Real.sq_sqrt (div_nonneg hs.le hD.le)
    have hWallRate : 0 < (s + η * D * a) / Dgb :=
      div_pos (add_pos_of_pos_of_nonneg hs (mul_nonneg (mul_nonneg hη hD.le) ha.le)) hDgb
    have hb : 0 < b := Real.sqrt_pos.2 hWallRate
    have hbSq : b ^ 2 = (s + η * D * a) / Dgb := Real.sq_sqrt hWallRate.le
    have decay (k : ℝ) (hk : 0 < k) :
        Tendsto (fun x : ℝ => Real.exp (-k * x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, id_eq] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    have expDeriv (k y : ℝ) :
        HasDerivAt (fun x => Real.exp (-k * x)) (-k * Real.exp (-k * y)) y := by
      simpa only [mul_one, mul_comm] using (((hasDerivAt_id' y).const_mul (-k)).exp)
    let dV := fun x => -a * Real.exp (-a * x)
    let dW := fun z => -b * (c₀ * Real.exp (-b * z))
    have dV0 : dV 0 = -a := by simp [dV]
    have hWDecay : Tendsto (fun z => c₀ * Real.exp (-b * z)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (decay b hb).const_mul c₀
    have hW' (z : ℝ) : HasDerivAt (fun y => c₀ * Real.exp (-b * y)) (dW z) z :=
      ((expDeriv b z).const_mul c₀).congr_deriv (by dsimp [dW]; ring)
    refine ⟨by simp, by simp, decay a ha, hWDecay, dV, dW, expDeriv a, ?_, hW', ?_⟩
    · intro x
      apply ((expDeriv a x).const_mul (-a)).congr_deriv
      calc
        -a * (-a * Real.exp (-a * x)) = a ^ 2 * Real.exp (-a * x) := by ring
        _ = (s / D) * Real.exp (-a * x) := by rw [haSq]
    · intro z
      apply ((hW' z).const_mul (-b)).congr_deriv
      have hCoeff : (s - η * D * dV 0) / Dgb = b ^ 2 := by rw [dV0, hbSq]; ring
      rw [hCoeff]
      dsimp [dW]
      ring

/-- The factorized mode of amplitude c₀ has the prescribed inlet amplitude
and satisfies the bulk heat equation and the dynamic wall equation. -/
theorem fisher_separated_mode_coupled_solution (s D Dgb η c₀ : ℝ)
    (hs : 0 < s) (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (hc₀ : 0 < c₀)
    (t x z : ℝ) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    let C := fun T X Z => c₀ * fisherTemporalMode s a b T X Z
    C t x z = Real.exp (s * t) * Real.exp (-a * x) * (c₀ * Real.exp (-b * z)) ∧
    C t 0 0 = c₀ * Real.exp (s * t) ∧ 0 < C t 0 0 ∧
    (HasDerivAt (fun T => C T x z)
      (D * deriv (fun X => deriv (fun Y => C t Y z) X) x) t) ∧
    (HasDerivAt (fun T => C T 0 z)
      (Dgb * deriv (fun Z => deriv (C t 0) Z) z +
        η * D * deriv (fun X => C t X z) 0) t) := by
  let a := Real.sqrt (s / D)
  let b := Real.sqrt ((s + η * D * a) / Dgb)
  let C := fisherTemporalMode s a b
  have hInlet : c₀ * C t 0 0 = c₀ * Real.exp (s * t) := by
    simp [C, fisherTemporalMode]
  have h := fisher_coupled_temporal_mode s D Dgb η hs hD hDgb hη t x z
  refine ⟨?_, hInlet, ?_, ?_, ?_⟩
  · simp only [fisherTemporalMode, sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  · change 0 < c₀ * C t 0 0
    rw [hInlet]
    exact mul_pos hc₀ (Real.exp_pos _)
  · simp only [deriv_const_mul_field]
    convert h.1.const_mul c₀ using 1
    ring
  · simp only [deriv_const_mul_field]
    convert h.2.const_mul c₀ using 1
    ring

end Coelestis.DefectsDiffusion
