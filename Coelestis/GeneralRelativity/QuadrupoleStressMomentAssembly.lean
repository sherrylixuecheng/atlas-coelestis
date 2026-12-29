import Coelestis.GeneralRelativity.QuadrupoleRadiation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# GR-09 · Compact-source stress and quadrupole moments

Use flat Cartesian coordinates with light speed one, smooth energy density,
momentum density and symmetric spatial stress, and one compact spatial set
outside which the source vanishes at all times. The two local stress-energy
continuity equations imply that the first energy quadrupole derivative is
the symmetric first momentum moment and that the second is twice the spatial
stress integral. Compact support controls the spatial integration by parts
and both differentiated integrals.

This identifies the TT projection of the leading, common-retarded-time stress
source with the second-derivative quadrupole expression. The approximation
that replaces the full retarded kernel by that leading source expression,
and the wave energy flux law, remain inputs to the wave-zone model.
See David Tong, *General Relativity*, §5.3.1, (5.245)–(5.246).
Catalogue id: GR-09.
-/

set_option autoImplicit false

open MeasureTheory Matrix
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Cartesian partial derivative in the `k`-th spatial direction. -/
noncomputable def quadrupoleSpatialDerivative (k : Fin 3) (f : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

/-- The actual second spatial moment of flat-coordinate energy density. -/
noncomputable def quadrupoleEnergyMoment (ρ : ℝ → (Fin 3 → ℝ) → ℝ)
    (i j : Fin 3) (t : ℝ) : ℝ :=
  ∫ x, (x i * x j) * ρ t x

private lemma compact_space_integral_hasDerivAt
    (f : ℝ → (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hSupp : ∀ t x, x ∉ K → f t x = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, deriv (fun s => f s x) t) t := by
  let df (s : ℝ) (x : Fin 3 → ℝ) := fderiv ℝ (Function.uncurry f) (s, x) (1, 0)
  have hdf (s : ℝ) (x : Fin 3 → ℝ) : HasDerivAt (fun r => f r x) (df s x) s :=
    ((hf.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt_of_eq s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)) rfl)
  have hc (s : ℝ) : Continuous (f s) := hf.continuous.comp (Continuous.prodMk_right s)
  have hdc : Continuous (Function.uncurry df) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hdc.continuousOn
  have hBound (x : Fin 3 → ℝ) (s : ℝ) (hs : s ∈ Metric.ball t 1) :
      ‖df s x‖ ≤ K.indicator (fun _ => C) x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hC (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩
    · have hZero : (fun r => f r x) = fun _ => 0 := funext fun r => hSupp r x hx
      have h := (hdf s x).deriv
      rw [hZero, deriv_const] at h
      rw [Set.indicator_of_notMem hx, ← h, norm_zero]
  have hBoundInt : Integrable (K.indicator fun _ => C) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := f) (F' := df) (x₀ := t) (bound := K.indicator fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (fun x => hSupp t x)))
    (hdc.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    (ae_of_all _ hBound) hBoundInt (ae_of_all _ fun x s _ => hdf s x)).2
  have hEq (x : Fin 3 → ℝ) : deriv (fun s => f s x) t = df t x := (hdf t x).deriv
  simpa only [hEq] using h

private lemma weighted_conservation_hasDerivAt
    (f : ℝ → (Fin 3 → ℝ) → ℝ) (g : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hg : ∀ k, ContDiff ℝ ∞ (Function.uncurry (g k)))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hfK : ∀ t x, x ∉ K → f t x = 0) (hgK : ∀ k t x, x ∉ K → g k t x = 0)
    (hConserve : ∀ t x, deriv (fun s => f s x) t +
      ∑ k, quadrupoleSpatialDerivative k (g k t) x = 0)
    (w : (Fin 3 → ℝ) → ℝ) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, w x * f s x)
      (∑ k, ∫ x, quadrupoleSpatialDerivative k w x * g k t x) t := by
  have hwf : ContDiff ℝ ∞ (Function.uncurry (fun s x => w x * f s x)) :=
    (hw.comp contDiff_snd).mul hf
  have hTime := compact_space_integral_hasDerivAt _ hwf K hK
    (fun s x hx => by rw [hfK s x hx, mul_zero]) t
  have hDeriv (x : Fin 3 → ℝ) : deriv (fun s => w x * f s x) t =
      -(∑ k, w x * quadrupoleSpatialDerivative k (g k t) x) := by
    have h : Differentiable ℝ (fun s => f s x) :=
      (hf.differentiable (by simp)).comp (by fun_prop : Differentiable ℝ (fun s : ℝ => (s, x)))
    rw [deriv_const_mul (w x) (h t), ← Finset.mul_sum]
    rw [show deriv (fun s => f s x) t = -(∑ k, quadrupoleSpatialDerivative k (g k t) x) from
      eq_neg_of_add_eq_zero_left (hConserve t x), mul_neg]
  have hSlice (k : Fin 3) : ContDiff ℝ ∞ (g k t) :=
    (hg k).comp (by fun_prop : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => (t, x)))
  have hCompact (k : Fin 3) : HasCompactSupport (g k t) :=
    HasCompactSupport.intro hK (fun x => hgK k t x)
  have hIntLeft (k : Fin 3) : Integrable (fun x => w x * quadrupoleSpatialDerivative k (g k t) x) := by
    have hc : Continuous (quadrupoleSpatialDerivative k (g k t)) :=
      ((hSlice k).continuous_fderiv (by simp)).clm_apply continuous_const
    have hDCompact : HasCompactSupport (quadrupoleSpatialDerivative k (g k t)) :=
      (hCompact k).of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _)
    exact (hw.continuous.mul hc).integrable_of_hasCompactSupport (hDCompact.mul_left)
  have hParts (k : Fin 3) : (∫ x, w x * quadrupoleSpatialDerivative k (g k t) x) =
      -(∫ x, quadrupoleSpatialDerivative k w x * g k t x) := by
    have hc : Continuous (quadrupoleSpatialDerivative k w) :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hc.mul (hSlice k).continuous).integrable_of_hasCompactSupport ((hCompact k).mul_left))
      (hIntLeft k)
      ((hw.continuous.mul (hSlice k).continuous).integrable_of_hasCompactSupport ((hCompact k).mul_left))
      (fun x _ => hw.differentiable (by simp) x) (fun x _ => (hSlice k).differentiable (by simp) x)
  have hTarget : (∫ x, deriv (fun s => w x * f s x) t) =
      ∑ k, ∫ x, quadrupoleSpatialDerivative k w x * g k t x := by
    simp_rw [hDeriv]
    rw [integral_neg, integral_finsetSum _ (fun k _ => hIntLeft k)]
    simp only [hParts, Finset.sum_neg_distrib, neg_neg]
  rwa [hTarget] at hTime

private lemma quadrupole_coord_deriv (k i : Fin 3) (x : Fin 3 → ℝ) :
    quadrupoleSpatialDerivative k (fun z => z i) x = if k = i then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) x (Pi.single k 1) = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply, eq_comm]

private lemma quadrupole_coord_product_deriv (k i j : Fin 3) (x : Fin 3 → ℝ) :
    quadrupoleSpatialDerivative k (fun z => z i * z j) x =
      (if k = i then x j else 0) + (if k = j then x i else 0) := by
  have hi : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z i) x :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
  have hj : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z j) x :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
  unfold quadrupoleSpatialDerivative
  rw [fderiv_fun_mul hi hj]
  change x i * quadrupoleSpatialDerivative k (fun z => z j) x +
    x j * quadrupoleSpatialDerivative k (fun z => z i) x = _
  simp only [quadrupole_coord_deriv, mul_ite, mul_one, mul_zero, add_comm]

/-- The conservation-law derivatives of the compact-source energy quadrupole. -/
theorem quadrupole_stress_moment_derivatives
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (J : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (S : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (hρ : ContDiff ℝ ∞ (Function.uncurry ρ))
    (hJ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (J i)))
    (hS : ∀ i j, ContDiff ℝ ∞ (Function.uncurry (S i j)))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hρK : ∀ t x, x ∉ K → ρ t x = 0)
    (hJK : ∀ i t x, x ∉ K → J i t x = 0)
    (hSK : ∀ i j t x, x ∉ K → S i j t x = 0)
    (hSymm : ∀ i j t x, S i j t x = S j i t x)
    (hEnergy : ∀ t x, deriv (fun s => ρ s x) t +
      ∑ k, quadrupoleSpatialDerivative k (J k t) x = 0)
    (hMomentum : ∀ i t x, deriv (fun s => J i s x) t +
      ∑ k, quadrupoleSpatialDerivative k (S k i t) x = 0)
    (i j : Fin 3) (t : ℝ) :
    HasDerivAt (quadrupoleEnergyMoment ρ i j)
      (∫ x, x j * J i t x + x i * J j t x) t ∧
    HasDerivAt (deriv (quadrupoleEnergyMoment ρ i j))
      (2 * ∫ x, S i j t x) t := by
  have hCoord (m : Fin 3) : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => x m) :=
    (ContinuousLinearMap.proj m : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff
  have hMomInt (k m : Fin 3) (s : ℝ) : Integrable (fun x => x m * J k s x) := by
    have hc : Continuous (J k s) := (hJ k).continuous.comp (Continuous.prodMk_right s)
    exact ((hCoord m).continuous.mul hc).integrable_of_hasCompactSupport
      ((HasCompactSupport.intro hK (fun x => hJK k s x)).mul_left)
  have hMomentTerm (k : Fin 3) (s : ℝ) :
      (∫ x, quadrupoleSpatialDerivative k (fun z => z i * z j) x * J k s x) =
        (if k = i then (∫ x, x j * J k s x) else 0) +
        (if k = j then (∫ x, x i * J k s x) else 0) := by
    have hFactor (x : Fin 3 → ℝ) :
        quadrupoleSpatialDerivative k (fun z => z i * z j) x * J k s x =
          (if k = i then 1 else 0) * (x j * J k s x) +
          (if k = j then 1 else 0) * (x i * J k s x) := by
      rw [quadrupole_coord_product_deriv]
      split_ifs <;> ring
    simp_rw [hFactor]
    rw [integral_add ((hMomInt k j s).const_mul _) ((hMomInt k i s).const_mul _),
      integral_const_mul, integral_const_mul]
    split_ifs <;> ring
  have hFirst (s : ℝ) : HasDerivAt (quadrupoleEnergyMoment ρ i j)
      (∫ x, x j * J i s x + x i * J j s x) s := by
    have h := weighted_conservation_hasDerivAt ρ J hρ hJ K hK hρK hJK hEnergy
      (fun x => x i * x j) ((hCoord i).mul (hCoord j)) s
    simp only [hMomentTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    rw [integral_add (hMomInt i j s) (hMomInt j i s)]
    exact h
  have hStress (k m : Fin 3) :
      HasDerivAt (fun s => ∫ x, x m * J k s x) (∫ x, S m k t x) t := by
    have h := weighted_conservation_hasDerivAt (J k) (fun l => S l k) (hJ k)
      (fun l => hS l k) K hK (hJK k) (fun l => hSK l k) (hMomentum k)
      (fun x => x m) (hCoord m) t
    have hTerm (l : Fin 3) :
        (∫ x, quadrupoleSpatialDerivative l (fun z => z m) x * S l k t x) =
          if l = m then (∫ x, S l k t x) else 0 := by
      by_cases hm : l = m <;> simp [quadrupole_coord_deriv, hm]
    simpa only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hDeriv : deriv (quadrupoleEnergyMoment ρ i j) =
      fun s => (∫ x, x j * J i s x) + (∫ x, x i * J j s x) := by
    funext s
    rw [(hFirst s).deriv, integral_add (hMomInt i j s) (hMomInt j i s)]
  refine ⟨hFirst t, ?_⟩
  rw [hDeriv]
  have hSecond := (hStress i j).fun_add (hStress j i)
  simp_rw [hSymm j i t] at hSecond
  simpa only [two_mul] using hSecond

/-- The leading TT stress-source expression at one retarded time equals the
TT projection of the actual energy-quadrupole second derivative. In the
physical interpretation `r > 0` is the observation radius. -/
theorem quadrupole_tt_stress_eq_moment
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (J : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (S : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (hρ : ContDiff ℝ ∞ (Function.uncurry ρ))
    (hJ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (J i)))
    (hS : ∀ i j, ContDiff ℝ ∞ (Function.uncurry (S i j)))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hρK : ∀ t x, x ∉ K → ρ t x = 0)
    (hJK : ∀ i t x, x ∉ K → J i t x = 0)
    (hSK : ∀ i j t x, x ∉ K → S i j t x = 0)
    (hSymm : ∀ i j t x, S i j t x = S j i t x)
    (hEnergy : ∀ t x, deriv (fun s => ρ s x) t +
      ∑ k, quadrupoleSpatialDerivative k (J k t) x = 0)
    (hMomentum : ∀ i t x, deriv (fun s => J i s x) t +
      ∑ k, quadrupoleSpatialDerivative k (S k i t) x = 0)
    (G r t : ℝ) (n : QuadrupoleDirection) :
    (4 * G / r) • quadrupoleTT n (fun i j => ∫ x, S i j (t - r) x) =
      (2 * G / r) • quadrupoleTT n
        (fun i j => deriv (deriv (quadrupoleEnergyMoment ρ i j)) (t - r)) := by
  let stress : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ∫ x, S i j (t - r) x
  have hM : (fun i j => deriv (deriv (quadrupoleEnergyMoment ρ i j)) (t - r) :
      Matrix (Fin 3) (Fin 3) ℝ) = (2 : ℝ) • stress := by
    funext i j
    exact (quadrupole_stress_moment_derivatives ρ J S hρ hJ hS K hK hρK hJK hSK
      hSymm hEnergy hMomentum i j (t - r)).2.deriv
  change (4 * G / r) • quadrupoleTT n stress =
    (2 * G / r) • quadrupoleTT n (fun i j => deriv (deriv (quadrupoleEnergyMoment ρ i j)) (t - r))
  rw [hM]
  have hTT (a : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
      quadrupoleTT n (a • M) = a • quadrupoleTT n M := by
    simp only [quadrupoleTT, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      smul_sub, smul_smul, mul_div_assoc]
  rw [hTT 2 stress, smul_smul]
  congr 1
  ring

end Coelestis.GeneralRelativity
