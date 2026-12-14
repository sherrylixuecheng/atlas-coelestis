import Coelestis.CriticalPhenomena.CurieWeiss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MR-04 · Weiss molecular field (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/WeissMolecularField.lean`,
under the same names. Catalogue id MR-04.

**Proof sketch.** Put `m = M / (n μ)`, `h = μ B / (k_B T)` and `J = γ n μ² / (k_B T) = T_c / T`.
Then the Weiss equation `M = n μ tanh(μ (B + γ M) / (k_B T))` is exactly CP-01's Curie–Weiss
equation `m = tanh(β (J m + h))` with `β = 1`, and `J ≤ 1 ⟺ T_c ≤ T`, `J > 1 ⟺ T < T_c`.
CP-01's `curieWeiss_existsUnique` and `curieWeiss_selfConsistent_unique` give the unique
magnetization curve, `curieWeiss_exists_ne_zero_zeroField_iff` the Curie temperature and
`curieWeiss_zeroField_eq_zero` the vanishing zero-field magnetization above `T_c`.
The Curie law is the chain rule with `tanh' (0) = 1` (from `tanh = sinh / cosh`).
For the Curie–Weiss law, `artanh` inverts `tanh`, so every curve satisfies `f (M B) = B` with
`f(x) = (k_B T / μ) artanh(x / (n μ)) − γ x`, and `f'(0) = (T − T_c) / C ≠ 0`.
`m ≤ artanh m` for `m ∈ [0, 1)` (Mathlib's `sum_range_le_artanh`) gives
`|M B| ≤ C |B| / (T − T_c)`, hence continuity of `M` at `0`, and the inverse-function rule
`HasDerivAt.of_local_left_inverse` gives `M'(0) = f'(0)⁻¹ = C / (T − T_c)`.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real Set Filter Topology Coelestis.CriticalPhenomena

/-- Curie constant `C = n μ² / k_B` of `n` spin-½ moments `μ` per unit volume. -/
noncomputable def curieConstant (n μ kB : ℝ) : ℝ := n * μ ^ 2 / kB

/-- Weiss Curie temperature `T_c = γ C` for the molecular-field constant `γ`. -/
noncomputable def weissCurieTemperature (n μ kB γ : ℝ) : ℝ := γ * curieConstant n μ kB

/-- Weiss self-consistency equation for the magnetization `M` at applied field `B` and
temperature `T`: `M = n μ tanh(μ (B + γ M) / (k_B T))`. -/
def WeissSelfConsistent (n μ kB γ T B M : ℝ) : Prop :=
  M = n * μ * tanh (μ * (B + γ * M) / (kB * T))

private theorem hasDerivAt_tanh_zero : HasDerivAt tanh 1 0 := by
  have h := (hasDerivAt_sinh 0).div (hasDerivAt_cosh 0) (by simp)
  have he : sinh / cosh = tanh := by
    funext x; rw [Pi.div_apply, tanh_eq_sinh_div_cosh]
  rw [he] at h
  simpa using h

/-- **Curie law.** Without molecular field (`γ = 0`) the magnetization
`M(B) = n μ tanh(μ B / (k_B T))` solves the self-consistency equation at every field, and its
zero-field susceptibility is `dM/dB = C / T`. -/
theorem curie_law {n μ kB T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB) (hT : 0 < T) :
    (∀ B, WeissSelfConsistent n μ kB 0 T B (n * μ * tanh (μ * B / (kB * T)))) ∧
      HasDerivAt (fun B => n * μ * tanh (μ * B / (kB * T))) (curieConstant n μ kB / T) 0 := by
  refine ⟨fun B => ?_, ?_⟩
  · unfold WeissSelfConsistent; rw [zero_mul, add_zero]
  have hin : HasDerivAt (fun B : ℝ => μ * B / (kB * T)) (μ / (kB * T)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul μ).div_const (kB * T)
  have ht : HasDerivAt tanh 1 (μ * 0 / (kB * T)) := by
    rw [mul_zero, zero_div]; exact hasDerivAt_tanh_zero
  have h : HasDerivAt (fun B => n * μ * tanh (μ * B / (kB * T))) (n * μ * (1 * (μ / (kB * T)))) 0 :=
    (ht.comp (0 : ℝ) hin).const_mul (n * μ)
  refine h.congr_deriv ?_
  unfold curieConstant
  field_simp

/-- The Weiss equation in CP-01's Curie–Weiss variables (`β = 1`). -/
private theorem weiss_iff {n μ kB γ T B M : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) :
    WeissSelfConsistent n μ kB γ T B M ↔
      M / (n * μ) = tanh (1 * (γ * n * μ ^ 2 / (kB * T) * (M / (n * μ)) + μ * B / (kB * T))) := by
  have hnμ : n * μ ≠ 0 := by positivity
  have harg : 1 * (γ * n * μ ^ 2 / (kB * T) * (M / (n * μ)) + μ * B / (kB * T)) =
      μ * (B + γ * M) / (kB * T) := by
    field_simp
    ring
  rw [harg, WeissSelfConsistent]
  rw [div_eq_iff hnμ, mul_comm]

private theorem coupling_eq {n μ kB γ T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    γ * n * μ ^ 2 / (kB * T) = weissCurieTemperature n μ kB γ / T := by
  unfold weissCurieTemperature curieConstant
  field_simp

/-- **Self-consistent magnetization.** For `T ≥ T_c` there is exactly one magnetization curve:
a unique function `M` with `M(B) = n μ tanh(μ (B + γ M(B)) / (k_B T))` for every field `B`. -/
theorem weiss_existsUnique_curve {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) (hTc : weissCurieTemperature n μ kB γ ≤ T) :
    ∃! M : ℝ → ℝ, ∀ B, WeissSelfConsistent n μ kB γ T B (M B) := by
  have hnμ : n * μ ≠ 0 := by positivity
  have hJ : (1 : ℝ) * (γ * n * μ ^ 2 / (kB * T)) ≤ 1 := by
    rw [one_mul, coupling_eq hkB hT, div_le_one hT]; exact hTc
  have hex := fun B : ℝ =>
    curieWeiss_existsUnique (J := γ * n * μ ^ 2 / (kB * T)) (h := μ * B / (kB * T))
      one_pos hJ
  refine ⟨fun B => n * μ * (hex B).exists.choose, fun B => ?_, fun M hM => ?_⟩
  · rw [weiss_iff hn hμ hkB hT, mul_div_cancel_left₀ _ hnμ]
    exact (hex B).exists.choose_spec
  · funext B
    have h1 := (weiss_iff hn hμ hkB hT).1 (hM B)
    have h2 := (hex B).exists.choose_spec
    have h3 := curieWeiss_selfConsistent_unique hJ h1 h2
    rw [← h3]
    field_simp

/-- **Curie temperature.** In zero field a non-zero (spontaneous) magnetization solving the
self-consistency equation exists iff `T < T_c = γ C`. -/
theorem weiss_spontaneous_iff {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) :
    (∃ M, M ≠ 0 ∧ WeissSelfConsistent n μ kB γ T 0 M) ↔ T < weissCurieTemperature n μ kB γ := by
  have hnμ : n * μ ≠ 0 := by positivity
  have key := curieWeiss_exists_ne_zero_zeroField_iff (J := γ * n * μ ^ 2 / (kB * T)) one_pos
  have hcrit : 1 < 1 * (γ * n * μ ^ 2 / (kB * T)) ↔ T < weissCurieTemperature n μ kB γ := by
    rw [one_mul, coupling_eq hkB hT, one_lt_div hT]
  rw [← hcrit, ← key]
  have hz : ∀ M, WeissSelfConsistent n μ kB γ T 0 M ↔
      M / (n * μ) = tanh (1 * (γ * n * μ ^ 2 / (kB * T) * (M / (n * μ)))) := by
    intro M; rw [weiss_iff hn hμ hkB hT, mul_zero, zero_div, add_zero]
  constructor
  · rintro ⟨M, hM0, hM⟩
    exact ⟨M / (n * μ), div_ne_zero hM0 hnμ, (hz M).1 hM⟩
  · rintro ⟨m, hm0, hm⟩
    refine ⟨n * μ * m, mul_ne_zero hnμ hm0, (hz _).2 ?_⟩
    rwa [mul_div_cancel_left₀ _ hnμ]

/-- `m ≤ a` for `m = tanh a ≥ 0`, and `a ≤ m` for `m = tanh a ≤ 0`. -/
private theorem tanh_le_self {a : ℝ} (ha : 0 ≤ tanh a) : tanh a ≤ a := by
  have h := sum_range_le_artanh ha (tanh_lt_one a) 1
  rw [Finset.sum_range_one, artanh_tanh] at h
  simpa using h

private theorem self_le_tanh {a : ℝ} (ha : tanh a ≤ 0) : a ≤ tanh a := by
  have h := tanh_le_self (a := -a) (by rw [tanh_neg]; linarith)
  rw [tanh_neg] at h; linarith

private theorem artanh_eq_half_log_sub {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    artanh x = (log (1 + x) - log (1 - x)) / 2 := by
  have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
  have h2 : (1 - x) ≠ 0 := by linarith [hx.2]
  rw [artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩, log_div h1 h2]; ring

/-- **Curie–Weiss law.** Above the Curie temperature (`T > T_c`, `T > 0`), every magnetization
curve vanishes in zero field and has the zero-field susceptibility
`χ = dM/dB |_{B=0} = C / (T − T_c)`. -/
theorem curieWeiss_susceptibility {n μ kB γ T : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB)
    (hT : 0 < T) (hTc : weissCurieTemperature n μ kB γ < T) {M : ℝ → ℝ}
    (hM : ∀ B, WeissSelfConsistent n μ kB γ T B (M B)) :
    M 0 = 0 ∧
      HasDerivAt M (curieConstant n μ kB / (T - weissCurieTemperature n μ kB γ)) 0 := by
  have hnμ : 0 < n * μ := by positivity
  have hJ : (1 : ℝ) * (γ * n * μ ^ 2 / (kB * T)) ≤ 1 := by
    rw [one_mul, coupling_eq hkB hT, div_le_one hT]; exact hTc.le
  -- zero-field magnetization
  have hM0 : M 0 = 0 := by
    have h := (weiss_iff hn hμ hkB hT).1 (hM 0)
    simp only [mul_zero, zero_div, add_zero] at h
    have := curieWeiss_zeroField_eq_zero one_pos hJ h
    rwa [div_eq_zero_iff, or_iff_left hnμ.ne'] at this
  refine ⟨hM0, ?_⟩
  set Tc := weissCurieTemperature n μ kB γ with hTcdef
  have hD : kB * T - γ * n * μ ^ 2 = kB * (T - Tc) := by
    rw [hTcdef]; unfold weissCurieTemperature curieConstant; field_simp
  have hDpos : 0 < kB * (T - Tc) := mul_pos hkB (by linarith)
  -- linear bound |M B| ≤ K |B|
  set K := curieConstant n μ kB / (T - Tc) with hK
  have hKeq : K = n * μ ^ 2 / (kB * (T - Tc)) := by
    rw [hK]; unfold curieConstant; field_simp
  have hbound : ∀ B, |M B| ≤ K * |B| := by
    intro B
    have hB := hM B
    set a := μ * (B + γ * M B) / (kB * T) with ha
    have hkT : 0 < kB * T := by positivity
    rw [hKeq, div_mul_eq_mul_div, le_div_iff₀ hDpos]
    rcases le_total 0 (tanh a) with hpos | hneg
    · have hle := tanh_le_self hpos
      have hMB : 0 ≤ M B := by rw [hB]; positivity
      -- M B / (n μ) ≤ a
      have h1 : M B ≤ n * μ * a := by rw [hB]; exact mul_le_mul_of_nonneg_left hle hnμ.le
      have h2 : M B * (kB * T) ≤ n * μ * (μ * (B + γ * M B)) := by
        have := mul_le_mul_of_nonneg_right h1 hkT.le
        rw [ha] at this
        calc M B * (kB * T) ≤ n * μ * (μ * (B + γ * M B) / (kB * T)) * (kB * T) := this
          _ = n * μ * (μ * (B + γ * M B)) := by field_simp
      rw [abs_of_nonneg hMB, ← hD]
      have h3 : M B * (kB * T - γ * n * μ ^ 2) ≤ n * μ ^ 2 * B := by nlinarith
      calc M B * (kB * T - γ * n * μ ^ 2) ≤ n * μ ^ 2 * B := h3
        _ ≤ n * μ ^ 2 * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity)
    · have hle := self_le_tanh hneg
      have hMB : M B ≤ 0 := by
        rw [hB]; exact mul_nonpos_of_nonneg_of_nonpos hnμ.le hneg
      have h1 : n * μ * a ≤ M B := by rw [hB]; exact mul_le_mul_of_nonneg_left hle hnμ.le
      have h2 : n * μ * (μ * (B + γ * M B)) ≤ M B * (kB * T) := by
        have := mul_le_mul_of_nonneg_right h1 hkT.le
        rw [ha] at this
        calc n * μ * (μ * (B + γ * M B)) = n * μ * (μ * (B + γ * M B) / (kB * T)) * (kB * T) := by
              field_simp
          _ ≤ M B * (kB * T) := this
      rw [abs_of_nonpos hMB, ← hD]
      have h3 : n * μ ^ 2 * B ≤ M B * (kB * T - γ * n * μ ^ 2) := by nlinarith
      calc -M B * (kB * T - γ * n * μ ^ 2) ≤ -(n * μ ^ 2 * B) := by linarith
        _ ≤ n * μ ^ 2 * |B| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs B) (by positivity)
  have hcont : ContinuousAt M 0 := by
    refine continuousAt_of_locally_lipschitz one_pos K fun B _ => ?_
    simpa [Real.dist_eq, hM0] using hbound B
  -- the left inverse f with f (M B) = B
  set f : ℝ → ℝ := fun x =>
    kB * T / μ * ((log (1 + x / (n * μ)) - log (1 - x / (n * μ))) / 2) - γ * x with hf
  have hfM : ∀ B, f (M B) = B := by
    intro B
    have hB := hM B
    set a := μ * (B + γ * M B) / (kB * T) with ha
    have hm : M B / (n * μ) = tanh a := by rw [div_eq_iff hnμ.ne', mul_comm]; exact hB
    have hI : M B / (n * μ) ∈ Ioo (-1 : ℝ) 1 := by
      rw [hm]; exact ⟨neg_one_lt_tanh a, tanh_lt_one a⟩
    have hart : (log (1 + M B / (n * μ)) - log (1 - M B / (n * μ))) / 2 = a := by
      rw [← artanh_eq_half_log_sub hI, hm, artanh_tanh]
    simp only [hf]
    rw [hart, ha]
    field_simp
    ring
  -- derivative of f at 0
  have hg : HasDerivAt (fun x : ℝ => x / (n * μ)) (1 / (n * μ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const (n * μ)
  have hL1 : HasDerivAt (fun x : ℝ => log (1 + x / (n * μ))) ((1 / (n * μ)) / (1 + 0 / (n * μ))) 0 :=
    (hg.const_add 1).log (by simp)
  have hL2 : HasDerivAt (fun x : ℝ => log (1 - x / (n * μ))) (-(1 / (n * μ)) / (1 - 0 / (n * μ))) 0 :=
    (hg.const_sub 1).log (by simp)
  have hfd := (((hL1.sub hL2).div_const 2).const_mul (kB * T / μ)).sub
    ((hasDerivAt_id (0 : ℝ)).const_mul γ)
  have hfd' : HasDerivAt f (kB * (T - Tc) / (n * μ ^ 2)) (M 0) := by
    rw [hM0]
    refine (show HasDerivAt f _ 0 from hfd).congr_deriv ?_
    rw [← hD]
    field_simp
    ring
  have hne : kB * (T - Tc) / (n * μ ^ 2) ≠ 0 := by positivity
  have := HasDerivAt.of_local_left_inverse hcont hfd' hne (Eventually.of_forall hfM)
  convert this using 1
  rw [hKeq, inv_div]

end Coelestis.MaterialsResponse
