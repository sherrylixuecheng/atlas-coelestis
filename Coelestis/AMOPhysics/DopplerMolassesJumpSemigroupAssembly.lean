import Coelestis.AMOPhysics.DopplerMolassesWeakEquilibriumAssembly
import CRNT.Stochastic.MinimalSemigroupChapmanKolmogorov
import Mathlib.Tactic

/-!
# AM-14 · Mass-one transition function for the exact axial recoil jumps

Keep the positive Doppler-shifted weak-saturation rates of the six
independent beams. For a finite normalized nonnegative emission law,
each absorption/emission channel has an actual momentum increment
and its physical rate multiplied by the emission weight. Recoil
scale ε is accompanied by the same time acceleration ε⁻² as in the
generator limit.

The scattering formula gives the state-uniform escape bound
`3 Γ s / ε²`. The minimal jump transition function therefore has
mass-one rows and satisfies Chapman–Kolmogorov. Its backward equation
uses the actual scaled molasses generator. An active channel gives
positive transition probability to its target at every positive
time by its one-jump contribution. No trajectory law on path space,
stationary-law convergence, or stochastic diffusion limit is asserted.
Catalogue id: AM-14.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Coelestis.AMOPhysics

/-- The new momentum from one actual absorption and emission event. -/
noncomputable def molassesScaledRecoilTarget (ℏ k ε p u : ℝ) (b : Fin 6) : ℝ :=
  p + ((ε * ℏ) * k * molassesBeamAxial b + (ε * ℏ) * k * u)

/-- The total rate of actual recoil events after time acceleration,
for normalized emission weights. -/
noncomputable def molassesScaledEscapeRate (Γ k s δ M ε p : ℝ) : ℝ :=
  ∑ b : Fin 6, molassesExactBeamRate Γ k s δ M ε p b / ε ^ 2

/-- The six exact beam rates have a state-uniform bound that remains
finite at each fixed positive recoil scale. -/
theorem molasses_scaled_escape_rate_bound (Γ k s δ M ε p : ℝ)
    (hLinewidth : 0 < Γ) (hIntensity : 0 < s) (hScale : 0 < ε) :
    0 ≤ molassesScaledEscapeRate Γ k s δ M ε p ∧
      molassesScaledEscapeRate Γ k s δ M ε p ≤ 3 * Γ * s / ε ^ 2 := by
  have hUpper (b : Fin 6) : molassesExactBeamRate Γ k s δ M ε p b ≤ Γ * s / 2 := by
    unfold molassesExactBeamRate beamScatteringRate
    have hDen : 1 ≤ 1 + (2 * (δ - k * molassesBeamAxial b * (ε * p / M)) / Γ) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hDen)
      (by positivity : 0 ≤ Γ * s / 2)
  unfold molassesScaledEscapeRate
  constructor
  · exact Finset.sum_nonneg fun b _ => div_nonneg
      (molasses_exact_beam_rate_pos Γ k s δ M ε p b hLinewidth hIntensity).le (sq_pos_of_pos hScale).le
  · calc
      _ ≤ ∑ _ : Fin 6, (Γ * s / 2) / ε ^ 2 :=
        Finset.sum_le_sum fun b _ => div_le_div_of_nonneg_right (hUpper b) (sq_nonneg ε)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma recoil_positive_transition {α : Type} [DecidableEq α]
    (J : CRNT.JumpSystem α) (t : ℝ) (ht : 0 < t) (p : α) (i : J.ι)
    (hi : 0 < J.rate i p) : 0 < J.Pmin t p (J.next i p) := by
  let q := J.next i p
  have hLower : J.P 1 t p q ≤ J.Pmin t p q := by
    unfold CRNT.JumpSystem.Pmin
    have hAbove : BddAbove (Set.range (fun n : ℕ => J.P n t p q)) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact J.P_le_one n t ht.le p q⟩
    exact le_ciSup hAbove (1 : ℕ)
  refine lt_of_lt_of_le ?_ hLower
  rw [J.P_succ 0 t p q]
  let F (v : ℝ) := Real.exp (-(J.q p * v)) *
    ∑ j, J.rate j p * J.P 0 (t - v) (J.next j p) q
  have hF : Continuous F := by
    unfold F
    refine (by fun_prop : Continuous fun v : ℝ => Real.exp (-(J.q p * v))).mul ?_
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((J.continuous_P 0 (J.next j p) q).comp (continuous_const.sub continuous_id))
  have hFn (v : ℝ) (hv : v ≤ t) : 0 ≤ F v := by
    unfold F
    exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (J.rate_nonneg j p) (J.P_nonneg 0 (t - v) (sub_nonneg.mpr hv) (J.next j p) q))
  have hF0 : 0 < F 0 := by
    have hSingle : 0 < J.rate i p * J.P 0 t (J.next i p) q := by
      rw [J.P_zero]
      simpa [q] using mul_pos hi (Real.exp_pos (-(J.q (J.next i p) * t)))
    have hSum : 0 < ∑ j, J.rate j p * J.P 0 t (J.next j p) q :=
      hSingle.trans_le (Finset.single_le_sum (fun j _ =>
        mul_nonneg (J.rate_nonneg j p) (J.P_nonneg 0 t ht.le (J.next j p) q)) (Finset.mem_univ i))
    simpa only [F, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] using hSum
  have hInt : 0 < ∫ v in (0 : ℝ)..t, F v :=
    intervalIntegral.integral_pos ht hF.continuousOn (fun v hv => hFn v hv.2)
      ⟨0, ⟨le_rfl, ht.le⟩, hF0⟩
  exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_nonneg _) (by split <;> positivity)) hInt

/-- The actual six-beam recoil model has a nonexplosive transition
function with the calculated backward generator. Each channel with
positive emission weight reaches its target with positive probability
at every positive time. -/
theorem molasses_exact_jump_semigroup {ι : Type} [Fintype ι]
    (ℏ Γ k s δ M ε : ℝ) (w u : ι → ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hMass : 0 < M) (hScale : 0 < ε) (hWeight : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1) :
    ∃ P : ℝ → ℝ → ℝ → ℝ,
      (∀ p q : ℝ, P 0 p q = if p = q then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ p q : ℝ, 0 ≤ P t p q) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ, HasSum (P t p) 1) ∧
      (∀ t v : ℝ, 0 ≤ t → 0 ≤ v → ∀ p q : ℝ,
        HasSum (fun r => P t p r * P v r q) (P (t + v) p q)) ∧
      (∀ t : ℝ, 0 < t → ∀ p q : ℝ,
        HasDerivAt (fun v => P v p q)
          (molassesScaledGenerator ℏ Γ k s δ M w u (fun r => P t r q) ε p) t) ∧
      (∀ t : ℝ, 0 < t → ∀ (p : ℝ) (b : Fin 6) (j : ι), 0 < w j →
        0 < P t p (molassesScaledRecoilTarget ℏ k ε p (u j) b)) := by
  classical
  let J : CRNT.JumpSystem ℝ :=
    { ι := Fin 6 × ι
      fintype := inferInstance
      rate := fun i p => molassesExactBeamRate Γ k s δ M ε p i.1 * w i.2 / ε ^ 2
      rate_nonneg := fun i p => div_nonneg (mul_nonneg
        (molasses_exact_beam_rate_pos Γ k s δ M ε p i.1 hLinewidth hIntensity).le (hWeight i.2))
        (sq_nonneg ε)
      next := fun i p => molassesScaledRecoilTarget ℏ k ε p (u i.2) i.1 }
  have hExit (p : ℝ) : J.q p = molassesScaledEscapeRate Γ k s δ M ε p := by
    change (∑ i : Fin 6 × ι, molassesExactBeamRate Γ k s δ M ε p i.1 * w i.2 / ε ^ 2) = _
    rw [Fintype.sum_prod_type]
    unfold molassesScaledEscapeRate
    refine Finset.sum_congr rfl fun b _ => ?_
    calc
      _ = (molassesExactBeamRate Γ k s δ M ε p b / ε ^ 2) * ∑ j, w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hSum, mul_one]
  have hUniform (p : ℝ) : J.q p ≤ 3 * Γ * s / ε ^ 2 := by
    rw [hExit]
    exact (molasses_scaled_escape_rate_bound Γ k s δ M ε p hLinewidth hIntensity hScale).2
  have hGenerator (f : ℝ → ℝ) (p : ℝ) :
      (∑ i, J.rate i p * (f (J.next i p) - f p)) =
        molassesScaledGenerator ℏ Γ k s δ M w u f ε p := by
    change (∑ i : Fin 6 × ι, (molassesExactBeamRate Γ k s δ M ε p i.1 * w i.2 / ε ^ 2) *
      (f (molassesScaledRecoilTarget ℏ k ε p (u i.2) i.1) - f p)) = _
    rw [Fintype.sum_prod_type]
    unfold molassesScaledGenerator molassesJumpGenerator
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    unfold molassesScaledRecoilTarget
    ring
  refine ⟨J.Pmin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    rw [J.Pmin_eq 0 le_rfl p q]
    simp
  · intro t ht p q
    exact J.Pmin_nonneg t ht p q
  · intro t ht p
    exact J.hasSum_Pmin_one (Λ := 3 * Γ * s / ε ^ 2) (a := p) (fun q _ => hUniform q) ht
  · intro t v ht hv p q
    exact J.hasSum_Pmin_add ht hv p q
  · intro t ht p q
    refine (J.hasDerivAt_Pmin t ht p q).congr_deriv ?_
    rw [← hGenerator (fun r => J.Pmin t r q) p]
    unfold CRNT.JumpSystem.q
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  · intro t ht p b j hw
    have hActive : 0 < J.rate (show J.ι from (b, j)) p := by
      change 0 < molassesExactBeamRate Γ k s δ M ε p b * w j / ε ^ 2
      exact div_pos (mul_pos (molasses_exact_beam_rate_pos Γ k s δ M ε p b hLinewidth hIntensity) hw)
        (sq_pos_of_pos hScale)
    exact recoil_positive_transition J t ht p (show J.ι from (b, j)) hActive

end Coelestis.AMOPhysics
