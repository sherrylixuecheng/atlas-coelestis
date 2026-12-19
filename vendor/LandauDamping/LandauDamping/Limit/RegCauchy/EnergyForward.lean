import LandauDamping.Limit.RegCauchy.EnergyGevrey
import LandauDamping.Limit.CauchyRepair.EnergyHorizon

/-!
# Forward-horizon regularized energy

The regularized equation differentiates the difference energy at positive times.  At the
endpoints, compact-time Gevrey envelopes give dominated continuity of the same energy.  This
is exactly the forward-horizon input needed by the Grönwall argument; no two-sided derivative
at time zero is required.

Source implementation; Lean validation is deferred until the combined R9/R10 packet lands.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal Topology

noncomputable section
variable {d : ℕ}

/-- The actual two-scale squared Sobolev energy is continuous on a closed forward horizon.
The dominating functions are obtained by absorbing the Sobolev polynomial into the local
positive-radius Gevrey envelopes of the two solutions. -/
theorem regProfileDifference_energy_continuousOn (P : LDParameters d) (q : ℝ)
    {eps eps' : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W)
    (hgev : ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound l P.s G (S.a s alpha) ∧
          GevBound l P.s G (regProfileRhs eps W S.f0 s (S.a s) alpha))
    (hgev' : ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound l P.s G (S'.a s alpha) ∧
          GevBound l P.s G (regProfileRhs eps' W S'.f0 s (S'.a s) alpha))
    {T : ℝ} {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    ContinuousOn (fun t => sobolevNormQ q
      (mixedCoeffUncurry (S.a t alpha - S'.a t alpha)) ^ 2) (Set.Icc 0 T) := by
  obtain ⟨l, G, hl, hb⟩ := hgev T
  obtain ⟨l', G', hl', hb'⟩ := hgev' T
  have hl0 : 0 < l := lt_trans (lam_pos P 0) hl
  have hl0' : 0 < l' := lt_trans (lam_pos P 0) hl'
  obtain ⟨C, hC, hbound⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P
      (r := q) (mu := 0) hl0 G
  obtain ⟨C', hC', hbound'⟩ :=
    exists_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P
      (r := q) (mu := 0) hl0' G'
  let Ga : CoeffIndex d d → ℝ := fun p =>
    (C * Real.exp (-(l / 4 * mixedBracket p.1 p.2 ^ P.s))) ^ 2
  let Gb : CoeffIndex d d → ℝ := fun p =>
    (C' * Real.exp (-(l' / 4 * mixedBracket p.1 p.2 ^ P.s))) ^ 2
  have hGa : Integrable Ga (coeffMeasure d d) := by
    have hrewrite : Ga = fun p => C ^ 2 *
        Real.exp (-(l / 2 * mixedBracket p.1 p.2 ^ P.s)) := by
      funext p
      have hexp : Real.exp (-(l / 4 * mixedBracket p.1 p.2 ^ P.s)) ^ 2
          = Real.exp (-(l / 2 * mixedBracket p.1 p.2 ^ P.s)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      dsimp [Ga]
      rw [mul_pow, hexp]
    rw [hrewrite]
    exact integrable_const_mul_exp_neg_mixedBracket_rpow (sq_nonneg C)
      (by linarith) (s_pos P)
  have hGb : Integrable Gb (coeffMeasure d d) := by
    have hrewrite : Gb = fun p => C' ^ 2 *
        Real.exp (-(l' / 2 * mixedBracket p.1 p.2 ^ P.s)) := by
      funext p
      have hexp : Real.exp (-(l' / 4 * mixedBracket p.1 p.2 ^ P.s)) ^ 2
          = Real.exp (-(l' / 2 * mixedBracket p.1 p.2 ^ P.s)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      dsimp [Gb]
      rw [mul_pow, hexp]
    rw [hrewrite]
    exact integrable_const_mul_exp_neg_mixedBracket_rpow (sq_nonneg C')
      (by linarith) (s_pos P)
  apply continuousOn_sq_sobolevNormQ_sub_of_dominated q
    (fun t => S.a t alpha) (fun t => S'.a t alpha) (Set.Icc 0 T)
    (fun t _ => S.hmeas t alpha) (fun t _ => S'.hmeas t alpha)
    (fun k eta t ht =>
      ((S.heqn t ht.1 alpha halpha k eta).continuousAt).continuousWithinAt)
    (fun k eta t ht =>
      ((S'.heqn t ht.1 alpha halpha k eta).continuousAt).continuousWithinAt)
    Ga Gb hGa hGb
  · intro t ht p
    have hw : sobolevGevreyWeight q 0 P.s p.1 p.2 = sobolevWeight q p.1 p.2 := by
      simp [sobolevGevreyWeight, sobolevWeight]
    have hh : sobolevWeight q p.1 p.2 * ‖S.a t alpha p.1 p.2‖
        ≤ C * Real.exp (-(l / 4 * mixedBracket p.1 p.2 ^ P.s)) := by
      simpa only [hw, sub_zero] using
        hbound (S.a t alpha) (hb t ht alpha halpha).1 p.1 p.2
    have hnonneg : 0 ≤ sobolevWeight q p.1 p.2 * ‖S.a t alpha p.1 p.2‖ :=
      mul_nonneg (sobolevWeight_pos q p.1 p.2).le (norm_nonneg _)
    have hmajor : 0 ≤ C * Real.exp (-(l / 4 * mixedBracket p.1 p.2 ^ P.s)) :=
      mul_nonneg hC (Real.exp_pos _).le
    simpa only [Ga] using (sq_le_sq₀ hnonneg hmajor).2 hh
  · intro t ht p
    have hw : sobolevGevreyWeight q 0 P.s p.1 p.2 = sobolevWeight q p.1 p.2 := by
      simp [sobolevGevreyWeight, sobolevWeight]
    have hh : sobolevWeight q p.1 p.2 * ‖S'.a t alpha p.1 p.2‖
        ≤ C' * Real.exp (-(l' / 4 * mixedBracket p.1 p.2 ^ P.s)) := by
      simpa only [hw, sub_zero] using
        hbound' (S'.a t alpha) (hb' t ht alpha halpha).1 p.1 p.2
    have hnonneg : 0 ≤ sobolevWeight q p.1 p.2 * ‖S'.a t alpha p.1 p.2‖ :=
      mul_nonneg (sobolevWeight_pos q p.1 p.2).le (norm_nonneg _)
    have hmajor : 0 ≤ C' * Real.exp (-(l' / 4 * mixedBracket p.1 p.2 ^ P.s)) :=
      mul_nonneg hC' (Real.exp_pos _).le
    simpa only [Gb] using (sq_le_sq₀ hnonneg hmajor).2 hh

/-- Forward-horizon form of the Cauchy Grönwall engine.  Continuity is supplied on the
closed interval, while the derivative and energy inequality are required only in its interior.
The conclusion, including a nonzero initial energy and a nonzero forcing term, is unchanged. -/
theorem sqXlow_le_gronwallBound_forward (P : LDParameters d) {q0 T C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (Sd : ℝ → ℝ)
    (hcont : ContinuousOn (fun s => sqXlow P q0 (h s)) (Set.Icc (0 : ℝ) T))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s => sqXlow P q0 (h s)) (Sd t) t)
    (hbd : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Sd t ≤ 2 * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (h t alpha))
        * (C * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (h t alpha)) + R)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, sqXlow P q0 (h t)
      ≤ gronwallBound (sqXlow P q0 (h 0)) (cauchyGronRate P C)
          (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2) t := by
  have hN0 : (0 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Nat.cast_nonneg _
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      Sd t ≤ cauchyGronRate P C * sqXlow P q0 (h t)
        + ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2 := by
    intro t ht
    have hS0 : 0 ≤ sqXlow P q0 (h t) := sqXlow_nonneg P q0 (h t)
    have hX0 : 0 ≤ xlowNorm P q0 (fun alpha => mixedCoeffUncurry (h t alpha)) :=
      xlowNorm_nonneg P q0 _
    have hX := xlowNorm_le_card_mul_sqXlow P q0 (h t)
    have hsqN : Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) ^ 2 =
        ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Real.sq_sqrt hN0
    have hsqS : Real.sqrt (sqXlow P q0 (h t)) ^ 2 = sqXlow P q0 (h t) :=
      Real.sq_sqrt hS0
    have hrN := Real.sqrt_nonneg ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
    have hrS := Real.sqrt_nonneg (sqXlow P q0 (h t))
    have hXsq : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (h t alpha)) ^ 2 ≤
        ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * sqXlow P q0 (h t) := by
      nlinarith
    have hyoung : 2 * R * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (h t alpha)) ≤
        sqXlow P q0 (h t) +
          ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (sqXlow P q0 (h t)) -
        R * Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ))]
    have hCX : C * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (h t alpha)) ^ 2 ≤
        C * (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * sqXlow P q0 (h t)) :=
      mul_le_mul_of_nonneg_left hXsq hC
    have hb := hbd t ht
    rw [cauchyGronRate]
    nlinarith
  let K : ℝ := cauchyGronRate P C
  let E : ℝ := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * R ^ 2
  have hK : 0 < K := cauchyGronRate_pos P hC
  have hK0 : K ≠ 0 := ne_of_gt hK
  let g : ℝ → ℝ := fun t => Real.exp (-K * t) * (sqXlow P q0 (h t) + E / K)
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) T) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-K * t))).continuousOn.mul
      (hcont.add continuousOn_const)
  have hgderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt g (Real.exp (-K * t) * (Sd t - K * sqXlow P q0 (h t) - E)) t := by
    intro t ht
    have he := ((hasDerivAt_id t).const_mul (-K)).exp
    refine (he.mul ((hderiv t ht).add_const (E / K))).congr_deriv ?_
    simp only [id_eq, mul_one, Pi.add_apply]
    field_simp [hK0] <;> ring
  have hganti : AntitoneOn g (Set.Icc (0 : ℝ) T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hgcont
      (f' := fun t => Real.exp (-K * t) * (Sd t - K * sqXlow P q0 (h t) - E))
    · intro t ht
      exact (hgderiv t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      have hb := hbound t (by simpa only [interior_Icc] using ht)
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      simp only [K, E]
      linarith
  intro t ht
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hg := hganti (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hexpmul : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
    rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
  have hepos : 0 < Real.exp (K * t) := Real.exp_pos _
  have hlinear : sqXlow P q0 (h t) ≤
      sqXlow P q0 (h 0) * Real.exp (K * t) + E / K * (Real.exp (K * t) - 1) := by
    dsimp [g] at hg
    rw [mul_zero, Real.exp_zero, one_mul] at hg
    have hmul := mul_le_mul_of_nonneg_right hg hepos.le
    have hLHS : Real.exp (-K * t) * (sqXlow P q0 (h t) + E / K) * Real.exp (K * t)
        = sqXlow P q0 (h t) + E / K := by
      calc Real.exp (-K * t) * (sqXlow P q0 (h t) + E / K) * Real.exp (K * t)
          = Real.exp (-K * t) * Real.exp (K * t) * (sqXlow P q0 (h t) + E / K) := by ring
        _ = sqXlow P q0 (h t) + E / K := by rw [hexpmul, one_mul]
    rw [hLHS] at hmul
    nlinarith [hmul]
  change sqXlow P q0 (h t) ≤ gronwallBound (sqXlow P q0 (h 0)) K E t
  rw [gronwallBound_of_K_ne_0 hK0]
  exact hlinear

end
end Limit
end LandauDamping
