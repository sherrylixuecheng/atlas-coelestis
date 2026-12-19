import Coelestis.GeneralRelativity.ConformalMassSourceRigidity
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# GR-16 · Rigidity for harmonic conformal factors on Cartesian space

A real twice differentiable conformal factor tends uniformly to a constant
outside large cubes. A small positive multiple of the squared Euclidean
length moves any strict excess into the interior of a compact cube. The
second derivative of the perturbed factor is nonpositive along each
coordinate at such a maximum, contradicting nonnegative Laplacian. Apply
the comparison to both signs. In the conformally Euclidean ADM setting,
zero mass therefore forces the normalized factor to be identically one.
-/

set_option autoImplicit false

open Filter Set MeasureTheory SignType
open scoped Topology

namespace Coelestis.GeneralRelativity

private theorem cartesian_second_nonpos_at_max {g g' : ℝ → ℝ} {d : ℝ}
    (hMax : IsLocalMax g 0) (hd : ∀ s, HasDerivAt g (g' s) s)
    (hdd : HasDerivAt g' d 0) : d ≤ 0 := by
  by_contra! hPos
  have hAtZero : deriv g 0 = 0 := hMax.deriv_eq_zero
  have hDeriv : deriv g = g' := funext fun s => (hd s).deriv
  have hSlope : ∀ᶠ s : ℝ in 𝓝 0, sign (deriv g s) = sign (s - 0) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos
      (by rwa [hDeriv, hdd.deriv]) hAtZero
  have hRight : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < deriv g s ∧ g s ≤ g 0 := by
    filter_upwards [nhdsWithin_le_nhds hSlope, nhdsWithin_le_nhds hMax,
      self_mem_nhdsWithin] with s hs hmax (hpos : 0 < s)
    have hSign : sign (deriv g s) = 1 := hs.trans (sign_eq_one_iff.mpr (by simpa using hpos))
    exact ⟨sign_eq_one_iff.mp hSign, hmax⟩
  obtain ⟨b, hb, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {s : ℝ | 0 < deriv g s ∧ g s ≤ g 0} ∈ 𝓝[>] 0 from hRight)
  change 0 < b at hb
  let r := b / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hInc : StrictMonoOn g (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    intro s hs
    rw [interior_Icc] at hs
    exact (hSmall ⟨hs.1, hs.2.trans hrb⟩).1
  exact (not_lt_of_ge (hSmall ⟨hr, hrb⟩).2)
    (hInc ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr)

private theorem cartesian_subharmonic_le_limit (u : (Fin 3 → ℝ) → ℝ) (L : ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hSub : ∀ x, 0 ≤ conformalLaplacian u x)
    (hInfinity : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x - L| < ε)
    (x₀ : Fin 3 → ℝ) : u x₀ ≤ L := by
  by_contra! hExcess
  let δ := (u x₀ - L) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨R₀, hR₀⟩ := hInfinity δ hδ
  let R := max (max R₀ ‖x₀‖) 1 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right (max R₀ ‖x₀‖) (1 : ℝ)]
  have hR₀R : R₀ ≤ R := by
    dsimp [R]
    linarith [(le_max_left R₀ ‖x₀‖).trans (le_max_left (max R₀ ‖x₀‖) (1 : ℝ))]
  have hxR : ‖x₀‖ ≤ R := by
    dsimp [R]
    linarith [(le_max_right R₀ ‖x₀‖).trans (le_max_left (max R₀ ‖x₀‖) (1 : ℝ))]
  let ε := δ / (3 * R ^ 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε * (3 * R ^ 2) = δ := by
    dsimp [ε]
    have hn : (3 : ℝ) * R ^ 2 ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hn
  let Q (x : Fin 3 → ℝ) : ℝ := ∑ i, (x i) ^ 2
  let U : (Fin 3 → ℝ) → ℝ := fun x => u x + ε * Q x
  have hxQ : 0 ≤ Q x₀ := Finset.sum_nonneg (fun i _ => sq_nonneg (x₀ i))
  have hUx : u x₀ ≤ U x₀ := le_add_of_nonneg_right (mul_nonneg hε.le hxQ)
  have hQcont : Continuous Q := continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have hUcont : Continuous U := hu.continuous.add (continuous_const.mul hQcont)
  obtain ⟨y, hy, hMax⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) R).exists_isMaxOn
    ⟨x₀, mem_closedBall_zero_iff.mpr hxR⟩ hUcont.continuousOn
  have hMaximum : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) R, U x ≤ U y :=
    isMaxOn_iff.mp hMax
  have hBoundary (x : Fin 3 → ℝ) (hx : ‖x‖ = R) : U x < u x₀ := by
    have hSmall := (abs_lt.mp (hR₀ x (by rw [hx]; exact hR₀R))).2
    have hQbound : Q x ≤ 3 * R ^ 2 := by
      calc
        Q x ≤ ∑ _i : Fin 3, R ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := (norm_le_pi_norm x i).trans_eq hx
          rw [Real.norm_eq_abs] at h
          calc
            (x i) ^ 2 = |x i| ^ 2 := (sq_abs _).symm
            _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h _
        _ = 3 * R ^ 2 := by simp [nsmul_eq_mul]
    have hεQ := mul_le_mul_of_nonneg_left hQbound hε.le
    rw [hεR] at hεQ
    change u x + ε * Q x < u x₀
    dsimp [δ] at *
    linarith
  have hyR : ‖y‖ < R := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy) (fun hEq => ?_)
    exact (hBoundary y hEq).not_ge (hUx.trans (hMaximum x₀ (mem_closedBall_zero_iff.mpr hxR)))
  have hCoord (i : Fin 3) :
      conformalPartial (conformalPartial u i) i y + 2 * ε ≤ 0 := by
    let e : Fin 3 → ℝ := Pi.single i 1
    let p : ℝ → (Fin 3 → ℝ) := fun s => y + s • e
    have hLine (s : ℝ) : HasDerivAt p e s := by
      simpa [p] using ((hasDerivAt_id' s).smul_const e).const_add y
    have hPzero : p 0 = y := by simp [p]
    have hLocal : IsLocalMax (fun s => U (p s)) 0 := by
      have hClose : ∀ᶠ s : ℝ in 𝓝 0, p s ∈ Metric.ball (0 : Fin 3 → ℝ) R :=
        (hLine 0).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [hPzero]; exact mem_ball_zero_iff.mpr hyR))
      filter_upwards [hClose] with s hs
      simpa only [hPzero] using hMaximum (p s) (Metric.ball_subset_closedBall hs)
    have hPoly (s : ℝ) : Q (p s) = Q y + 2 * y i * s + s ^ 2 := by
      have hSplit (j : Fin 3) :
          (p s j) ^ 2 = (y j) ^ 2 + if j = i then 2 * y i * s + s ^ 2 else 0 := by
        by_cases h : j = i
        · subst j
          simp [p, e] <;> ring
        · simp [p, e, Pi.single_eq_of_ne h, h]
      simp only [Q, hSplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, add_assoc]
    have hQuad (s : ℝ) :
        HasDerivAt (fun r => Q (p r)) (2 * y i + 2 * s) s := by
      simp_rw [hPoly]
      simpa using (((hasDerivAt_id' s).const_mul (2 * y i)).const_add (Q y)).fun_add
        ((hasDerivAt_id' s).fun_pow 2)
    have hFirst (s : ℝ) :
        HasDerivAt (fun r => U (p r))
          (conformalPartial u i (p s) + ε * (2 * y i + 2 * s)) s :=
      ((hu (p s)).hasFDerivAt.comp_hasDerivAt s (hLine s)).add ((hQuad s).const_mul ε)
    have hSecond : HasDerivAt (fun s => conformalPartial u i (p s) +
        ε * (2 * y i + 2 * s))
        (conformalPartial (conformalPartial u i) i y + 2 * ε) 0 := by
      have hPart := ((hDiff i (p 0)).hasFDerivAt.comp_hasDerivAt 0 (hLine 0))
      have hLinear := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * y i)).const_mul ε
      simpa [Function.comp_def, conformalPartial, e, hPzero, mul_comm ε 2] using
        hPart.fun_add hLinear
    exact cartesian_second_nonpos_at_max hLocal hFirst hSecond
  have hSum := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hCoord i)
  rw [Finset.sum_add_distrib] at hSum
  change conformalLaplacian u y + (∑ _i : Fin 3, 2 * ε) ≤ 0 at hSum
  simp [nsmul_eq_mul] at hSum
  linarith [hSub y]

/-- A harmonic factor approaching one uniformly at infinity is one everywhere. -/
theorem conformal_harmonic_factor_eq_one (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hHarmonic : ∀ x, conformalLaplacian u x = 0)
    (hInfinity : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x - 1| < ε) :
    ∀ x, u x = 1 := by
  intro x
  refine le_antisymm (cartesian_subharmonic_le_limit u 1 hu hDiff
    (fun y => (hHarmonic y).ge) hInfinity x) ?_
  have hPartial (v : (Fin 3 → ℝ) → ℝ) (i : Fin 3) :
      conformalPartial (fun y => -v y) i = fun y => -conformalPartial v i y := by
    funext y
    simp [conformalPartial, fderiv_fun_neg]
  have hNeg (y : Fin 3 → ℝ) : conformalLaplacian (fun z => -u z) y = 0 := by
    simp_rw [conformalLaplacian, hPartial, Finset.sum_neg_distrib]
    have h := hHarmonic y
    unfold conformalLaplacian at h
    rw [h, neg_zero]
  have hDiffNeg (i : Fin 3) : Differentiable ℝ (conformalPartial (fun y => -u y) i) := by
    rw [hPartial]
    exact (hDiff i).neg
  have hInfNeg (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, ∀ y : Fin 3 → ℝ, R ≤ ‖y‖ → |-u y - (-1)| < ε := by
    obtain ⟨R, hR⟩ := hInfinity ε hε
    exact ⟨R, fun y hy => by
      rw [show -u y - (-1) = -(u y - 1) by ring, abs_neg]
      exact hR y hy⟩
  have h := cartesian_subharmonic_le_limit (fun y => -u y) (-1) hu.neg hDiffNeg
    (fun y => (hNeg y).ge) hInfNeg x
  linarith

/-- In the normalized, conformally Euclidean ADM class the exact cube-flux
limit vanishes precisely for the flat conformal factor. -/
theorem conformal_cube_mass_eq_zero_iff_flat (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hContinuous : Continuous (conformalLaplacian u))
    (hIntegrable : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0)
    (hInfinity : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → |u x - 1| < ε)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2)
    (m : ℝ) (hMass : Tendsto (conformalCubeAdmMass u) atTop (𝓝 m)) :
    m = 0 ↔ ∀ x, u x = 1 := by
  rw [(conformal_cube_mass_rigidity u hu hDiff hContinuous hIntegrable
    hSuperharmonic A hA η hη hLimit hFace m hMass).1]
  refine ⟨fun h => conformal_harmonic_factor_eq_one u hu hDiff h hInfinity, ?_⟩
  intro h
  rw [show u = (fun _ => 1) from funext h]
  have hPartial (i : Fin 3) : conformalPartial (fun _ => (1 : ℝ)) i = fun _ => 0 := by
    funext x
    simp [conformalPartial]
  intro x
  simp only [conformalLaplacian, hPartial]
  simp [conformalPartial]

end Coelestis.GeneralRelativity
