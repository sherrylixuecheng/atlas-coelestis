import Coelestis.Plasma.WoltjerHelicalModes
import Coelestis.Plasma.WoltjerPeriodicHelicity

/-!
# Parseval and magnetic helicity for real Fourier polynomials (PL-92)

Real sine and cosine modes are indexed by distinct nonzero integer
frequencies with at most one member of each ±frequency pair. The basic
periodic integral annihilates all nonconstant trigonometric characters.
Product-to-sum identities then give the factor 1/2 for the real
coefficient pairing on a unit period cell. Inserting the Coulomb-gauge
potential transfers the finite modal helicity bound to the spatial
integral of the synthesized fields. Infinite Fourier completeness and
nonperiodic domains require separate analysis.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators

namespace Coelestis.Plasma

private abbrev Point := Fin 3 → ℝ
private abbrev Frequency := Fin 3 → ℤ

private noncomputable def phase (m : Frequency) (x : Point) : ℝ :=
  woltjerWaveVector m ⬝ᵥ x

private theorem phase_contDiff (m : Frequency) : ContDiff ℝ 1 (phase m) := by
  unfold phase dotProduct
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ 1 (fun x : Point => x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  exact contDiff_const.mul h

private theorem phase_add (m n : Frequency) (x : Point) :
    phase (m + n) x = phase m x + phase n x := by
  have h : woltjerWaveVector (m + n) = woltjerWaveVector m + woltjerWaveVector n := by
    funext i
    simp [woltjerWaveVector, add_mul]
  simp [phase, h, add_dotProduct]

private theorem phase_sub (m n : Frequency) (x : Point) :
    phase (m - n) x = phase m x - phase n x := by
  have h : woltjerWaveVector (m - n) = woltjerWaveVector m - woltjerWaveVector n := by
    funext i
    simp [woltjerWaveVector, sub_mul]
  simp [phase, h, sub_dotProduct]

private theorem phase_zero (x : Point) : phase 0 x = 0 := by
  have h : woltjerWaveVector 0 = 0 := by funext i; simp [woltjerWaveVector]
  simp [phase, h]

private theorem phase_shift (m : Frequency) (i : Fin 3) (x : Point) :
    phase m (x + Pi.single i 1) = phase m x + (m i : ℝ) * (2 * Real.pi) := by
  rw [phase, dotProduct_add, dotProduct_single_one]
  rfl

private theorem phase_diff (m : Frequency) (x : Point) :
    HasFDerivAt (phase m)
      (∑ i, woltjerWaveVector m i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
      x := by
  unfold phase dotProduct
  exact HasFDerivAt.fun_sum fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).const_mul _

private theorem phase_diff_single (m : Frequency) (i : Fin 3) :
    (∑ j, woltjerWaveVector m j • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) j) (Pi.single i 1) = woltjerWaveVector m i := by
  simp [Pi.single_apply]

private theorem torusIntegral_const (c : ℝ) : torusIntegral (fun _ => c) = c := by
  simp [torusIntegral, measureReal_def, Real.volume_Icc_pi]

private theorem torusIntegral_mul (c : ℝ) (f : Point → ℝ) :
    torusIntegral (fun x => c * f x) = c * torusIntegral f :=
  integral_const_mul c f

private theorem torusIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → Point → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    torusIntegral (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, torusIntegral (f i) := by
  exact integral_finsetSum s (fun i hi => (hf i hi).integrableOn_Icc)

private theorem torusIntegral_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    torusIntegral (fun x => f x + g x) = torusIntegral f + torusIntegral g :=
  integral_add hf.integrableOn_Icc hg.integrableOn_Icc

private theorem mean_cos (m : Frequency) :
    torusIntegral (fun x => Real.cos (phase m x)) = if m = 0 then 1 else 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    simp only [phase_zero, Real.cos_zero, ite_true]
    exact torusIntegral_const 1
  rw [ite_eq_right hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have hNonzero : woltjerWaveVector m i ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hi) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have h := torusIntegral_partial_eq_zero i (fun x => Real.sin (phase m x))
    (phase_contDiff m).sin (fun j x => by
      change Real.sin (phase m (x + Pi.single j 1)) = Real.sin (phase m x)
      rw [phase_shift, Real.sin_add_int_mul_two_pi])
  have hDeriv (x : Point) :
      torusPartial i (fun y => Real.sin (phase m y)) x =
        woltjerWaveVector m i * Real.cos (phase m x) := by
    unfold torusPartial
    rw [(phase_diff m x).sin.fderiv]
    rw [smul_apply, phase_diff_single, smul_eq_mul]
    ring
  rw [show torusPartial i _ = _ from funext hDeriv] at h
  rw [torusIntegral_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hNonzero

private theorem mean_sin (m : Frequency) :
    torusIntegral (fun x => Real.sin (phase m x)) = 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    simp only [phase_zero, Real.sin_zero]
    exact torusIntegral_const 0
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have hNonzero : -woltjerWaveVector m i ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hi) (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have h := torusIntegral_partial_eq_zero i (fun x => Real.cos (phase m x))
    (phase_contDiff m).cos (fun j x => by
      change Real.cos (phase m (x + Pi.single j 1)) = Real.cos (phase m x)
      rw [phase_shift, Real.cos_add_int_mul_two_pi])
  have hDeriv (x : Point) :
      torusPartial i (fun y => Real.cos (phase m y)) x =
        -woltjerWaveVector m i * Real.sin (phase m x) := by
    unfold torusPartial
    rw [(phase_diff m x).cos.fderiv]
    rw [smul_apply, phase_diff_single, smul_eq_mul]
    ring
  rw [show torusPartial i _ = _ from funext hDeriv] at h
  rw [torusIntegral_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hNonzero

private theorem mean_trig_pair (m n : Frequency) (hOpp : m ≠ -n) :
    (torusIntegral (fun x => Real.cos (phase m x) * Real.cos (phase n x)) =
      if m = n then 1 / 2 else 0) ∧
    (torusIntegral (fun x => Real.sin (phase m x) * Real.sin (phase n x)) =
      if m = n then 1 / 2 else 0) ∧
    (torusIntegral (fun x => Real.sin (phase m x) * Real.cos (phase n x)) = 0) := by
  classical
  have hPlus : m + n ≠ 0 := fun h => hOpp (eq_neg_of_add_eq_zero_left h)
  have hcos (q : Frequency) : Continuous (fun x => Real.cos (phase q x)) :=
    (phase_contDiff q).cos.continuous
  have hsin (q : Frequency) : Continuous (fun x => Real.sin (phase q x)) :=
    (phase_contDiff q).sin.continuous
  have hCC : (fun x => Real.cos (phase m x) * Real.cos (phase n x)) =
      fun x => (1 / 2 : ℝ) * (Real.cos (phase (m - n) x) + Real.cos (phase (m + n) x)) := by
    funext x
    rw [phase_sub, phase_add, ← Real.two_mul_cos_mul_cos]
    ring
  have hSS : (fun x => Real.sin (phase m x) * Real.sin (phase n x)) =
      fun x => (1 / 2 : ℝ) * (Real.cos (phase (m - n) x) - Real.cos (phase (m + n) x)) := by
    funext x
    rw [phase_sub, phase_add, ← Real.two_mul_sin_mul_sin]
    ring
  have hSC : (fun x => Real.sin (phase m x) * Real.cos (phase n x)) =
      fun x => (1 / 2 : ℝ) * (Real.sin (phase (m - n) x) + Real.sin (phase (m + n) x)) := by
    funext x
    rw [phase_sub, phase_add, ← Real.two_mul_sin_mul_cos]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hCC, torusIntegral_mul, torusIntegral_add (hcos _) (hcos _), mean_cos, mean_cos, ite_eq_right hPlus]
    by_cases h : m = n <;> simp [h, sub_eq_zero]
  · rw [hSS, torusIntegral_mul, torusIntegral_sub (hcos _) (hcos _), mean_cos, mean_cos, ite_eq_right hPlus]
    by_cases h : m = n <;> simp [h, sub_eq_zero]
  · rw [hSC, torusIntegral_mul, torusIntegral_add (hsin _) (hsin _), mean_sin, mean_sin]
    simp

private noncomputable def amp (m : Frequency) (a b : ℝ) (x : Point) : ℝ :=
  a * Real.cos (phase m x) + b * Real.sin (phase m x)

private theorem amp_cont (m : Frequency) (a b : ℝ) : Continuous (amp m a b) := by
  exact ((phase_contDiff m).cos.continuous.const_mul a).add
    ((phase_contDiff m).sin.continuous.const_mul b)

private theorem mean_amp (m n : Frequency) (hOpp : m ≠ -n) (a b c d : ℝ) :
    torusIntegral (fun x => amp m a b x * amp n c d x) =
      if m = n then (a * c + b * d) / 2 else 0 := by
  classical
  obtain ⟨hCC, hSS, hSC⟩ := mean_trig_pair m n hOpp
  have hCS : torusIntegral (fun x => Real.cos (phase m x) * Real.sin (phase n x)) = 0 := by
    have hOpp' : n ≠ -m := by
      intro h
      apply hOpp
      simpa using (congrArg Neg.neg h).symm
    have e : (fun x => Real.cos (phase m x) * Real.sin (phase n x)) =
        fun x => Real.sin (phase n x) * Real.cos (phase m x) := funext fun x => mul_comm _ _
    rw [e]
    exact (mean_trig_pair n m hOpp').2.2
  have hc (q : Frequency) : Continuous (fun x => Real.cos (phase q x)) :=
    (phase_contDiff q).cos.continuous
  have hs (q : Frequency) : Continuous (fun x => Real.sin (phase q x)) :=
    (phase_contDiff q).sin.continuous
  let p := fun x => a * c * (Real.cos (phase m x) * Real.cos (phase n x))
  let q := fun x => a * d * (Real.cos (phase m x) * Real.sin (phase n x))
  let r := fun x => b * c * (Real.sin (phase m x) * Real.cos (phase n x))
  let s := fun x => b * d * (Real.sin (phase m x) * Real.sin (phase n x))
  have hp : Continuous p := ((hc m).mul (hc n)).const_mul _
  have hq : Continuous q := ((hc m).mul (hs n)).const_mul _
  have hr : Continuous r := ((hs m).mul (hc n)).const_mul _
  have hs' : Continuous s := ((hs m).mul (hs n)).const_mul _
  have hExpand : (fun x => amp m a b x * amp n c d x) = fun x =>
      (p + q + r) x + s x := by
    funext x
    dsimp [p, q, r, s, amp]
    ring
  rw [hExpand, torusIntegral_add ((hp.add hq).add hr) hs']
  change torusIntegral (fun x => (p + q) x + r x) + torusIntegral s = _
  rw [torusIntegral_add (hp.add hq) hr]
  change torusIntegral (fun x => p x + q x) + torusIntegral r + torusIntegral s = _
  rw [torusIntegral_add hp hq]
  dsimp only [p, q, r, s]
  rw [torusIntegral_mul, torusIntegral_mul, torusIntegral_mul, torusIntegral_mul,
    hCC, hSS, hSC, hCS]
  by_cases h : m = n <;> simp [h]; ring

/-- Bilinear Parseval identity for finite real Fourier polynomials
having no zero frequency, repetitions, or opposite frequencies. -/
theorem woltjer_torus_polynomial_parseval {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (B D : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    let k := fun j => woltjerWaveVector (m j)
    torusIntegral (fun x => woltjerSynthesis k B x ⬝ᵥ woltjerSynthesis k D x) =
      (∑ j, woltjerModeInner (B j) (D j)) / 2 := by
  classical
  dsimp only
  let f := fun j (i : Fin 3) => amp (m j) ((B j).1 i) ((B j).2 i)
  let g := fun j (i : Fin 3) => amp (m j) ((D j).1 i) ((D j).2 i)
  have hExpand : (fun x => woltjerSynthesis (fun j => woltjerWaveVector (m j)) B x ⬝ᵥ
      woltjerSynthesis (fun j => woltjerWaveVector (m j)) D x) =
      fun x => ∑ j, ∑ l, ∑ i, f j i x * g l i x := by
    funext x
    change (∑ i : Fin 3, (∑ j, f j i x) * (∑ l, g l i x)) = _
    calc
      _ = ∑ i, ∑ j, ∑ l, f j i x * g l i x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ j, ∑ i, ∑ l, f j i x * g l i x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hTerm (j l : ι) (i : Fin 3) : Continuous (fun x => f j i x * g l i x) :=
    (amp_cont _ _ _).mul (amp_cont _ _ _)
  rw [hExpand, torusIntegral_sum Finset.univ _
    (fun j _ => continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun i _ => hTerm j l i)]
  simp_rw [torusIntegral_sum Finset.univ _ (fun l _ => continuous_finsetSum _ fun i _ => hTerm _ l i),
    torusIntegral_sum Finset.univ _ (fun i _ => hTerm _ _ i)]
  have hPair (j l : ι) (i : Fin 3) : torusIntegral (fun x => f j i x * g l i x) =
      if j = l then ((B j).1 i * (D l).1 i + (B j).2 i * (D l).2 i) / 2 else 0 := by
    rw [mean_amp (m j) (m l) (hOpp j l)]
    by_cases h : j = l
    · simp [h]
    · have hmjl : m j ≠ m l := fun hEq => h (hInj hEq)
      simp [h, hmjl]
  simp_rw [hPair]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, ← Finset.sum_div, Finset.sum_add_distrib, woltjerModeInner, dotProduct]
  · intro l _ h
    simp [h.symm]
  · simp

/-- The absolute unit-cell magnetic helicity of a transverse finite
Fourier polynomial is bounded by its integrated squared field divided by 2π. -/
theorem woltjer_torus_polynomial_helicity_bound {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (ha : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).1 = 0)
    (hb : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).2 = 0) :
    let k := fun j => woltjerWaveVector (m j)
    let Afield := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
    let Bfield := woltjerSynthesis k B
    |torusIntegral (fun x => Afield x ⬝ᵥ Bfield x)| ≤
      torusIntegral (fun x => Bfield x ⬝ᵥ Bfield x) / (2 * Real.pi) := by
  have hm (j : ι) : m j ≠ 0 := fun h => hOpp j j (by simp [h])
  dsimp only
  rw [woltjer_torus_polynomial_parseval m hInj hOpp,
    woltjer_torus_polynomial_parseval m hInj hOpp, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    div_right_comm _ 2 (2 * Real.pi)]
  exact div_le_div_of_nonneg_right (woltjer_unitTorus_modal_helicity_bound m B hm ha hb) (by norm_num)

end Coelestis.Plasma
