import CoelestisShared.StarkSummability
import Mathlib.Analysis.Analytic.Order

/-!
# Wannier–Stark Hilbert basis certificates

The Bessel rungs are square summable and pairwise orthogonal. Their common-norm
normalization gives an orthonormal family with dense span. The statement and
proof modules use these verified witnesses to construct the same Hilbert basis.
-/

set_option autoImplicit false
open Complex Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace CoelestisShared.StarkBasis

/-- The Wannier–Stark state centred on site `n`: `ψ⁽ⁿ⁾ₘ = J_{m−n}(2t/Δ)`. -/
private noncomputable def starkState (t Δ : ℝ) (n : ℤ) (m : ℤ) : ℂ :=
  Complex.besselJ ((m - n : ℤ) : ℂ) (2 * (t : ℂ) / (Δ : ℂ))

/-- Bessel recurrence in hopping form: at `x = 2t/Δ`,
`t (J_{a+1}(x) + J_{a−1}(x)) = a Δ J_a(x)`. -/
private theorem besselJ_starkStep (t Δ : ℝ) (hΔ : Δ ≠ 0) (a : ℤ) :
    (t : ℂ) * (Complex.besselJ ((a + 1 : ℤ) : ℂ) (2 * (t : ℂ) / (Δ : ℂ)) +
        Complex.besselJ ((a - 1 : ℤ) : ℂ) (2 * (t : ℂ) / (Δ : ℂ))) =
      (a : ℂ) * (Δ : ℂ) * Complex.besselJ (a : ℂ) (2 * (t : ℂ) / (Δ : ℂ)) := by
  have hrec := Complex.two_mul_self_mul_besselJ (a : ℂ) (2 * (t : ℂ) / (Δ : ℂ))
  have hΔinv : (Δ : ℂ) * (Δ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔ)
  have e1 : ((a + 1 : ℤ) : ℂ) = (a : ℂ) + 1 := by rw [Int.cast_add, Int.cast_one]
  have e2 : ((a - 1 : ℤ) : ℂ) = (a : ℂ) - 1 := by rw [Int.cast_sub, Int.cast_one]
  rw [e1, e2]
  linear_combination (-(Δ : ℂ) / 2) * hrec -
    (t : ℂ) * (Complex.besselJ ((a : ℂ) + 1) (2 * (t : ℂ) / (Δ : ℂ)) +
      Complex.besselJ ((a : ℂ) - 1) (2 * (t : ℂ) / (Δ : ℂ))) * hΔinv

/-- The Bessel eigenfunction as a vector in the lattice Hilbert space. -/
noncomputable def starkL2State (t Δ : ℝ) (n : ℤ) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨starkState t Δ n, memℓp_gen (by
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num]
    simpa only [Real.rpow_natCast, starkState] using
      StarkSummability.translatedBesselSummableSq (2 * (t : ℂ) / (Δ : ℂ)) n)⟩

/-- Distinct Bessel rungs have zero overlap, by summing the discrete
Wronskian identity over the entire lattice. -/
theorem stark_overlap_eq_zero (t Δ : ℝ) (hΔ : Δ ≠ 0) (n k : ℤ) (hnk : n ≠ k) :
    (∑' m : ℤ, conj (starkState t Δ n m) * starkState t Δ k m) = 0 := by
  let u : ℤ → ℂ := fun m => conj (starkState t Δ n m)
  let v : ℤ → ℂ := starkState t Δ k
  let W : ℤ → ℂ := fun m => u m * v (m + 1) - u (m + 1) * v m
  have hs (j a : ℤ) : Summable (fun m : ℤ => ‖starkState t Δ j (m + a)‖) :=
    (StarkSummability.besselSummable (2 * (t : ℂ) / (Δ : ℂ))).comp_injective
      (show Function.Injective (fun m : ℤ => m + a - j) from by
        intro x y h
        dsimp at h
        omega)
  have hprod (a b : ℤ) : Summable (fun m : ℤ => u (m + a) * v (m + b)) := by
    apply Summable.of_norm
    have h := ((hs n a).mul_norm (hs k b)).comp_injective
      (show Function.Injective (fun m : ℤ => (m, m)) from
        fun _ _ h => congrArg Prod.fst h)
    simpa only [u, v, Function.comp_def, norm_mul, Complex.norm_conj, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using! h
  have hW : Summable W := by
    simpa only [W, add_zero] using (hprod 0 1).sub (hprod 1 0)
  let shift : ℤ ≃ ℤ :=
    { toFun := fun m => m - 1
      invFun := fun m => m + 1
      left_inv := by intro m; dsimp; omega
      right_inv := by intro m; dsimp; omega }
  have hWshift : Summable (fun m : ℤ => W (m - 1)) := hW.comp_injective shift.injective
  have hshift : (∑' m : ℤ, W (m - 1)) = ∑' m : ℤ, W m := Equiv.tsum_eq shift W
  have hStep (j m : ℤ) :
      (t : ℂ) * (starkState t Δ j (m + 1) + starkState t Δ j (m - 1)) =
        ((m : ℂ) - (j : ℂ)) * (Δ : ℂ) * starkState t Δ j m := by
    simpa only [starkState, show m + 1 - j = m - j + 1 by omega,
      show m - 1 - j = m - j - 1 by omega, Int.cast_sub] using
      besselJ_starkStep t Δ hΔ (m - j)
  have hWronskian (m : ℤ) :
      (t : ℂ) * (W m - W (m - 1)) =
        (((n : ℂ) - (k : ℂ)) * (Δ : ℂ)) * (u m * v m) := by
    have hu := congrArg (starRingEnd ℂ) (hStep n m)
    change conj ((t : ℂ) * (starkState t Δ n (m + 1) + starkState t Δ n (m - 1))) =
      conj (((m : ℂ) - (n : ℂ)) * (Δ : ℂ) * starkState t Δ n m) at hu
    simp only [map_mul, map_add, map_sub, map_intCast, Complex.conj_ofReal] at hu
    change (t : ℂ) * (u (m + 1) + u (m - 1)) =
      ((m : ℂ) - (n : ℂ)) * (Δ : ℂ) * u m at hu
    have hv := hStep k m
    change (t : ℂ) * (v (m + 1) + v (m - 1)) =
      ((m : ℂ) - (k : ℂ)) * (Δ : ℂ) * v m at hv
    change (t : ℂ) * ((u m * v (m + 1) - u (m + 1) * v m) -
      (u (m - 1) * v (m - 1 + 1) - u (m - 1 + 1) * v (m - 1))) = _
    rw [show m - 1 + 1 = m by omega]
    linear_combination u m * hv - v m * hu
  have hsum : (((n : ℂ) - (k : ℂ)) * (Δ : ℂ)) *
      (∑' m : ℤ, u m * v m) = 0 := by
    rw [← tsum_mul_left, ← tsum_congr hWronskian, tsum_mul_left,
      hW.tsum_sub hWshift, hshift, sub_self, mul_zero]
  have hne : ((n : ℂ) - (k : ℂ)) * (Δ : ℂ) ≠ 0 := by
    have hInt : (n : ℂ) ≠ (k : ℂ) := by exact_mod_cast hnk
    exact mul_ne_zero (sub_ne_zero.mpr hInt) (Complex.ofReal_ne_zero.mpr hΔ)
  exact (mul_eq_zero.mp hsum).resolve_left hne

/-- The Wannier–Stark ladder forms a pairwise orthogonal family in the
site Hilbert space. -/
theorem stark_l2_orthogonal (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    Pairwise (fun n k : ℤ => ⟪starkL2State t Δ n, starkL2State t Δ k⟫_ℂ = 0) := by
  intro n k hnk
  rw [lp.inner_eq_tsum]
  simpa only [RCLike.inner_apply', starkL2State] using stark_overlap_eq_zero t Δ hΔ n k hnk

/-- Integer-order Bessel functions cannot all vanish at one point. -/
theorem bessel_integer_family_nonzero (z : ℂ) : ∃ n : ℤ, besselJ (n : ℂ) z ≠ 0 := by
  by_contra! h
  let J : ℤ → ℂ → ℂ := fun n => besselJ (n : ℂ)
  have hAnalytic (n : ℤ) : AnalyticOnNhd ℂ (J n) Set.univ :=
    analyticOnNhd_besselJ_int n
  have hDiff (n : ℤ) (d : ℕ) : ContDiffAt ℂ d (J n) z :=
    ((hAnalytic n) z (Set.mem_univ z)).contDiffAt
  have hZero (d : ℕ) (n : ℤ) : iteratedDeriv d (J n) z = 0 := by
    induction d generalizing n with
    | zero => simpa only [iteratedDeriv_zero] using h n
    | succ d ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (J n) = fun x => (1 / 2 : ℂ) * (J (n - 1) x - J (n + 1) x) := by
        funext x
        have he := two_mul_deriv_besselJ_int n x
        simp only [J, Int.cast_sub, Int.cast_add, Int.cast_one] at he ⊢
        linear_combination he / 2
      rw [hd]
      change iteratedDeriv d (fun x => (1 / 2 : ℂ) * (J (n - 1) - J (n + 1)) x) z = 0
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub (hDiff (n - 1) d) (hDiff (n + 1) d),
        ih, ih, sub_self, mul_zero]
  have hOrd : analyticOrderAt (J 0) z = ⊤ := by
    cases ho : analyticOrderAt (J 0) z using ENat.recTopCoe with
    | top => rfl
    | coe n =>
      have hh := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        ((hAnalytic 0) z (Set.mem_univ z)) (n := n + 1)).2 (fun i _ => hZero i 0)
      rw [ho] at hh
      have hle : n + 1 ≤ n := by exact_mod_cast hh
      exact (Nat.not_succ_le_self n hle).elim
  have heq : J 0 = fun _ : ℂ => 0 :=
    (hAnalytic 0).eq_of_eventuallyEq (by fun_prop)
      (analyticOrderAt_eq_top.mp hOrd)
  have hz := congrFun heq (0 : ℂ)
  simpa [J, besselJ_zero] using hz

private theorem starkL2_norm_translate (t Δ : ℝ) (n : ℤ) :
    ‖starkL2State t Δ n‖ = ‖starkL2State t Δ 0‖ := by
  have hh : ⟪starkL2State t Δ n, starkL2State t Δ n⟫_ℂ =
      ⟪starkL2State t Δ 0, starkL2State t Δ 0⟫_ℂ := by
    let e : ℤ ≃ ℤ :=
      { toFun := fun m => m - n
        invFun := fun m => m + n
        left_inv := by intro m; dsimp; omega
        right_inv := by intro m; dsimp; omega }
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    simpa [e, starkL2State, starkState] using
      Equiv.tsum_eq e (fun m => inner ℂ (starkL2State t Δ 0 m) (starkL2State t Δ 0 m))
  have hr := congrArg Complex.re hh
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hr

private theorem starkL2_norm_pos (t Δ : ℝ) : 0 < ‖starkL2State t Δ 0‖ := by
  obtain ⟨n, hn⟩ := bessel_integer_family_nonzero (2 * (t : ℂ) / (Δ : ℂ))
  apply norm_pos_iff.mpr
  intro h
  apply hn
  have he := congrArg (fun v : lp (fun _ : ℤ => ℂ) 2 => v n) h
  simpa [starkL2State, starkState, lp.coeFn_zero] using he

/-- Each rung divided by the common positive norm. -/
noncomputable def starkUnitState (t Δ : ℝ) (n : ℤ) : lp (fun _ : ℤ => ℂ) 2 :=
  ((‖starkL2State t Δ 0‖⁻¹ : ℝ) : ℂ) • starkL2State t Δ n

/-- The normalized ladder is orthonormal. -/
theorem stark_unit_orthonormal (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    Orthonormal ℂ (starkUnitState t Δ) := by
  constructor
  · intro n
    have hp := starkL2_norm_pos t Δ
    calc
      ‖starkUnitState t Δ n‖ = ‖starkL2State t Δ 0‖⁻¹ * ‖starkL2State t Δ n‖ := by
        rw [starkUnitState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
      _ = 1 := by rw [starkL2_norm_translate t Δ n, inv_mul_cancel₀ hp.ne']
  · intro n k hnk
    rw [starkUnitState, starkUnitState, inner_smul_left, inner_smul_right,
      stark_l2_orthogonal t Δ hΔ hnk, mul_zero, mul_zero]

/-- Each site vector lies in the closed linear span of the normalized
Bessel ladder. Hence that span is the entire lattice Hilbert space. -/
theorem stark_unit_closed_span (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (starkUnitState t Δ))).topologicalClosure := by
  let v := starkUnitState t Δ
  let S := Submodule.span ℂ (Set.range v)
  let C := S.topologicalClosure
  have hO : Orthonormal ℂ v := stark_unit_orthonormal t Δ hΔ
  have hmem (n : ℤ) : v n ∈ C := Submodule.le_topologicalClosure S
    (Submodule.subset_span ⟨n, rfl⟩)
  have hRow (m : ℤ) : Summable (fun n : ℤ => ‖v n m‖) := by
    have hs := (StarkSummability.besselSummable (2 * (t : ℂ) / (Δ : ℂ))).comp_injective
      (show Function.Injective (fun n : ℤ => m - n) from by intro a b h; dsimp at h; omega)
    simpa [v, starkUnitState, starkL2State, starkState, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, norm_mul] using
      hs.mul_left ‖((‖starkL2State t Δ 0‖⁻¹ : ℝ) : ℂ)‖
  have hrowShift (m n : ℤ) : v (-m) (-n) = v n m := by
    change ((‖starkL2State t Δ 0‖⁻¹ : ℝ) : ℂ) * starkState t Δ (-m) (-n) =
      ((‖starkL2State t Δ 0‖⁻¹ : ℝ) : ℂ) * starkState t Δ n m
    simp only [starkState, show -n - -m = m - n by omega]
  have hGram (m k : ℤ) :
      (∑' n : ℤ, conj (v n m) * v n k) = if k = m then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp hO) (-m) (-k)
    rw [lp.inner_eq_tsum] at h
    simp only [RCLike.inner_apply'] at h
    have he := Equiv.tsum_eq (Equiv.neg ℤ) (fun n => conj (v (-m) n) * v (-k) n)
    change (∑' n : ℤ, conj (v (-m) (-n)) * v (-k) (-n)) = _ at he
    simp only [hrowShift] at he
    rw [he, h]
    by_cases hk : k = m
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hSingle (m : ℤ) : lp.single 2 m (1 : ℂ) ∈ C := by
    let f := fun n : ℤ => conj (v n m) • v n
    have hsum : Summable f := by
      apply Summable.of_norm
      simpa only [f, norm_smul, Complex.norm_conj, hO.norm_eq_one, mul_one] using hRow m
    have hvalue : (∑' n : ℤ, f n) = lp.single 2 m (1 : ℂ) := by
      apply Subtype.ext
      funext k
      have he := (hsum.hasSum.mapL (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k)).tsum_eq
      change (∑' n : ℤ, conj (v n m) * v n k) = (∑' n : ℤ, f n) k at he
      change (∑' n : ℤ, f n) k = lp.single (E := fun _ : ℤ => ℂ) 2 m (1 : ℂ) k
      rw [← he, hGram]
      by_cases hk : k = m
      · subst k
        simp [lp.single_apply_self]
      · simp [hk, lp.single_apply_ne]
    rw [← hvalue]
    exact tsum_mem (s := C.toAddSubmonoid) S.isClosed_topologicalClosure
      (fun n => C.smul_mem _ (hmem n))
  intro x _
  have hSum := lp.hasSum_single (p := 2) (by norm_num) x
  rw [← hSum.tsum_eq]
  refine tsum_mem (s := C.toAddSubmonoid) S.isClosed_topologicalClosure (fun m => ?_)
  have he := lp.single_smul (E := fun _ : ℤ => ℂ) 2 m (x m) (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at he
  exact he.symm ▸ C.smul_mem _ (hSingle m)

end CoelestisShared.StarkBasis

namespace Coelestis.SolidElectronic

/-- The integer ladder, with the common normalization, is a Hilbert basis. -/
noncomputable def starkHilbertBasis (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  HilbertBasis.mk (CoelestisShared.StarkBasis.stark_unit_orthonormal t Δ hΔ)
    (CoelestisShared.StarkBasis.stark_unit_closed_span t Δ hΔ)

end Coelestis.SolidElectronic
