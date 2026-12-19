import Coelestis.SolidElectronic.StarkLadderOrthogonal
import Mathlib.Analysis.Analytic.Order

/-!
# BS-18 · Completeness of the translated Bessel ladder

The common norm of the translated rungs is positive, since simultaneous
vanishing of all integer-order Bessel functions at one point would force
every derivative of the entire function J₀ to vanish there. Normalizing
the rungs gives orthonormal columns. The change of index n ↦ -n turns
their row overlaps into column overlaps at the negative site indices.
Absolute summability of each row then expands every site vector in the
ladder, so the normalized rungs are a Hilbert basis.
-/

set_option autoImplicit false
open Complex Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace Coelestis.SolidElectronic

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
    have hs := (stark_bessel_summable (2 * (t : ℂ) / (Δ : ℂ))).comp_injective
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

/-- The integer ladder, with the common normalization, is a Hilbert basis. -/
noncomputable def starkHilbertBasis (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  HilbertBasis.mk (stark_unit_orthonormal t Δ hΔ) (stark_unit_closed_span t Δ hΔ)

end Coelestis.SolidElectronic
