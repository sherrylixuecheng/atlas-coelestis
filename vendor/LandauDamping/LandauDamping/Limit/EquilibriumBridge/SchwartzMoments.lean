import LandauDamping.Limit.EquilibriumBridge.SchwartzDatum

/-!
# The `(2π)^{|α|}` reconciliation — the constructed family **is** cleanLD's velocity moment

`Limit.analyticMomentFamilyOfSchwartz` is defined on the Fourier side, as
`1_{k=0}·(−i)^{|α|}∂_η^α(𝓕 f⁰)`, because that spelling makes `ass:P07-f0`'s naming equation pure
calculus. This file identifies it with cleanLD's *physical* moment: against Mathlib's normalisation
`𝓕 g(η) = ∫ e^{−2πi⟨v,η⟩}g(v)dv`,

    Limit.analyticMomentFamilyOfSchwartz f0 α 0 = (−2π)^{|α|} · 𝓕(v^α f⁰),

so `Limit.physicalMomentSum` exceeds cleanLD's displayed `∑_{|α| ≤ M₀}‖e^{λ|∇_v|}(v^α f⁰)‖_{L²}` by
the factor `(2π)^{|α|} ≤ (2π)^{M₀}` — absorbed into `δ₀`, whose dependency list already contains
`M₀`. This is the sentence `_formalization/deferrals.yaml#MATH-MAIN-equilibrium-public-bridge`'s
trigger asks for "in the same commit"; it was previously only asserted in a docstring.

## The mechanism

One Mathlib atom, iterated: `SchwartzMap.lineDerivOp_fourier_eq`,

    ∂_{m}(𝓕 g) = 𝓕 (−(2πi)·⟪·, m⟫ · g),

at `m = e_j`, where `⟪v, e_j⟫ = v_j` (`EuclideanSpace.inner_single_right`). Multiplication by the
monomial `v ↦ ∏ⱼ vⱼ^{αⱼ}` stays inside the Schwartz space (`SchwartzMap.smulLeftCLM` against
`Limit.hasTemperateGrowth_coordMonomial`), which is what lets the induction on `|α|` run entirely
inside `𝓢`. The fold-form bookkeeping is `FieldTrace.coordDerivE_iteratedCoordDerivE` (Clairaut),
the same add-one lemma the `S3RegE` block uses, and the chart transfer is `M007.g`
(`FieldTrace.iteratedCoordDerivX_eq_E`).

Note the direction: this file is the **dual** of `FieldTrace.fourier_iteratedCoordDerivE`
(`𝓕(∂^α g) = (∏(2πi ξⱼ)^{αⱼ})𝓕 g`), which differentiates *before* the transform. Neither implies
the other without an inversion step, so both are stated.

## Interval and regime

No time variable, no `ε`, no radius, no smallness. Every dimension `d`, every multi-index, every
Schwartz `f⁰`. Global on `ℝ^d`.

## Faithfulness

`helper` — no labelled source statement. This is the normalisation audit of
`Limit.equilibriumClass_of_schwartz`'s hypothesis against `cleanLD.tex` `thm:MV`'s display.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex

open scoped ContDiff FourierTransform

variable {d : ℕ}

/-! ## The coordinate monomial as a Schwartz multiplier -/

/-- `v ↦ ∏ⱼ vⱼ^{αⱼ}`, cleanLD's `v^α`, complexified. -/
noncomputable def coordMonomial (α : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  fun v => ∏ i, ((v i : ℝ) : ℂ) ^ (α i)

theorem coordMonomial_apply (α : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    coordMonomial α v = ∏ i, ((v i : ℝ) : ℂ) ^ (α i) := rfl

/-- Each coordinate is a continuous linear functional, so the monomial has temperate growth and
multiplication by it preserves the Schwartz space. -/
theorem hasTemperateGrowth_coordMonomial (α : Fin d → ℕ) :
    Function.HasTemperateGrowth (coordMonomial α) := by
  have hfun : coordMonomial α
      = ∏ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) => ((v i : ℝ) : ℂ) ^ (α i)) := by
    funext v
    rw [coordMonomial_apply, Finset.prod_apply]
  rw [hfun]
  refine Finset.prod_induction _ Function.HasTemperateGrowth (fun a b ha hb => ha.mul hb) ?_ ?_
  · exact Function.HasTemperateGrowth.const (1 : ℂ)
  · intro i _
    have hL : Function.HasTemperateGrowth
        (fun v : EuclideanSpace ℝ (Fin d) => ((v i : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).hasTemperateGrowth
    exact hL.pow (α i)

/-- **Raising one exponent** multiplies the monomial by that coordinate. -/
theorem coordMonomial_update_succ (β : Fin d → ℕ) (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    coordMonomial (Function.update β i (β i + 1)) v = ((v i : ℝ) : ℂ) * coordMonomial β v := by
  classical
  simp only [coordMonomial_apply]
  rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin d))
      (fun j => ((v j : ℝ) : ℂ) ^ (Function.update β i (β i + 1) j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul (Finset.univ : Finset (Fin d))
      (fun j => ((v j : ℝ) : ℂ) ^ (β j)) (Finset.mem_univ i)]
  have herase : ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        ((v j : ℝ) : ℂ) ^ (Function.update β i (β i + 1) j)
      = ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, ((v j : ℝ) : ℂ) ^ (β j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, Function.update_self, pow_succ]
  ring

/-! The matching degree bookkeeping, `∑ⱼ (update β i (βᵢ+1))ⱼ = (∑ⱼ βⱼ) + 1`, is the landed
`FieldTrace.sum_update_succ` (`Base/FieldTrace/FiberSobolev/BracketWeight.lean`), where the same
`coordDerivE` fold induction already needed it. -/

/-! ## The moment of a Schwartz function, as a Schwartz function -/

/-- **`(−2πi)^{|α|}v^α f⁰`, as a Schwartz map.** The constant is carried inside so that the
induction below never has to move a scalar through the Fourier integral. -/
noncomputable def momentSchwartz (α : Fin d → ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ (∑ i, α i)) •
    SchwartzMap.smulLeftCLM ℂ (coordMonomial α) g

theorem momentSchwartz_apply (α : Fin d → ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    momentSchwartz α g v
      = (-(2 * (Real.pi : ℂ) * Complex.I)) ^ (∑ i, α i) * (coordMonomial α v * g v) := by
  rw [momentSchwartz]
  simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordMonomial α), smul_eq_mul]

theorem momentSchwartz_zero (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    momentSchwartz (fun _ => 0) g = g := by
  ext v
  rw [momentSchwartz_apply]
  simp [coordMonomial_apply]

/-! ## Differentiating the transform -/

/-- **The multi-index Fourier differentiation identity for Schwartz data.**

    ∂_η^α (𝓕 f⁰) = 𝓕 ((−2πi v)^α f⁰) ,

the dual of `FieldTrace.fourier_iteratedCoordDerivE`. Proved by induction on `|α|` from
`SchwartzMap.lineDerivOp_fourier_eq`, with every intermediate staying in `𝓢`. -/
theorem iteratedCoordDerivE_fourier (α : Fin d → ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    iteratedCoordDerivE α (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
      = ⇑(𝓕 (momentSchwartz α g) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) := by
  classical
  have hcd : ContDiff ℝ ∞ (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    have h := (𝓕 g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ).smooth ⊤
    rwa [SchwartzMap.fourier_coe] at h
  suffices H : ∀ n (α : Fin d → ℕ), (∑ i, α i) = n →
      iteratedCoordDerivE α (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
        = ⇑(𝓕 (momentSchwartz α g) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) from
    H _ α rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = fun _ => 0 := by
      funext i
      have hle : α i ≤ ∑ j, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    subst hα0
    rw [iteratedCoordDerivE_zero, momentSchwartz_zero, SchwartzMap.fourier_coe]
  | succ n ih =>
    intro α hα
    have hpos : ∃ i, 0 < α i := by
      by_contra hcon
      simp only [not_exists, not_lt, Nat.le_zero] at hcon
      have hz : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ => hcon i
      omega
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨β, hβsum, hupd⟩ :
        ∃ β : Fin d → ℕ, (∑ j, β j) = n ∧ Function.update β i (β i + 1) = α := by
      refine ⟨Function.update α i (α i - 1), ?_, ?_⟩
      · have h1 := sum_update_succ (Function.update α i (α i - 1)) i
        have h2 : Function.update (Function.update α i (α i - 1)) i
            (Function.update α i (α i - 1) i + 1) = α := by
          funext j
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, Function.update_self]
            omega
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rw [h2] at h1
        omega
      · funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, Function.update_self]
          omega
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [← hupd, ← coordDerivE_iteratedCoordDerivE i β hcd, ih β hβsum]
    have hRHS : (𝓕 (momentSchwartz (Function.update β i (β i + 1)) g)
          : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
        = LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))
            (𝓕 (momentSchwartz β g) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) := by
      rw [SchwartzMap.lineDerivOp_fourier_eq]
      congr 1
      ext v
      have hinner : (inner ℝ v (EuclideanSpace.single i (1 : ℝ)) : ℝ) = v i := by
        simpa using EuclideanSpace.inner_single_right i (1 : ℝ) v
      have hg : Function.HasTemperateGrowth
          (fun w : EuclideanSpace ℝ (Fin d) =>
            (inner ℝ w (EuclideanSpace.single i (1 : ℝ)) : ℝ)) :=
        Function.hasTemperateGrowth_inner_left _
      rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, hinner,
        momentSchwartz_apply, momentSchwartz_apply, coordMonomial_update_succ,
        sum_update_succ]
      simp only [smul_eq_mul, pow_succ]
      -- `erw`, not `rw`: the `ℝ`-action on `ℂ` that `SchwartzMap.smulLeftCLM` produces is only
      -- *default*-transparency equal to `Complex.instSMulRealComplex`, so `rw`/`simp only` with
      -- `Complex.real_smul` find no occurrence. Same class of instance mismatch as the one
      -- `Limit.norm_iteratedCoordDerivX_weight_mul_gauss_le` records for `NormedRing ℂ`.
      erw [Complex.real_smul]
      ring
    rw [hRHS]
    rfl

/-! ## The reconciliation -/

/-- **The constructed family is cleanLD's velocity moment, up to `(−2π)^{|α|}`.**

`Limit.analyticMomentFamilyOfSchwartz f0 α 0 = (−2π)^{|α|}·𝓕(v^α f⁰)`. The `(−i)^{|α|}` of the
naming convention and the `(−2πi)^{|α|}` of Mathlib's transform combine to a **real** constant,
`((−i)(−2πi))^{|α|} = (−2π)^{|α|}`. -/
theorem analyticMomentFamilyOfSchwartz_eq_fourier_moment
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (α : Fin d → ℕ)
    (η : EuclideanSpace ℝ (Fin d)) :
    analyticMomentFamilyOfSchwartz f0 α 0 η
      = ((-(2 * Real.pi) : ℝ) : ℂ) ^ (∑ i, α i)
          * 𝓕 (fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * f0 v) η := by
  have hcd : ContDiff ℝ ∞ (schwartzProfile f0) := contDiff_schwartzProfile f0
  have hprof : (fun ξ : EuclideanSpace ℝ (Fin d) => schwartzProfile f0 (euclideanToX ξ))
      = 𝓕 (f0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
    funext ξ
    rw [schwartzProfile_apply, xToEuclidean_euclideanToX]
  have hmul : ⇑(SchwartzMap.smulLeftCLM ℂ (coordMonomial α) f0)
      = fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * f0 v := by
    rw [SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_coordMonomial α)]
    funext v
    rw [smul_eq_mul]
  have hI : (-Complex.I) ^ (∑ i, α i) * (-(2 * (Real.pi : ℂ) * Complex.I)) ^ (∑ i, α i)
      = ((-(2 * Real.pi) : ℝ) : ℂ) ^ (∑ i, α i) := by
    rw [← mul_pow]
    congr 1
    have : (-Complex.I) * (-(2 * (Real.pi : ℂ) * Complex.I))
        = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
    rw [this, Complex.I_mul_I]
    push_cast
    ring
  rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_apply, zeroModeIndicator_zero,
    congrFun (iteratedCoordDerivX_eq_E α
      (CoordSobolev.contDiff_nat_of_infty hcd (∑ i, α i)) le_rfl) (euclideanToX η),
    xToEuclidean_euclideanToX, hprof,
    iteratedCoordDerivE_fourier α f0, momentSchwartz, FourierTransform.fourier_smul,
    SchwartzMap.smul_apply, SchwartzMap.fourier_coe, hmul]
  -- `erw` for the mode cutoff's `(1 : ℝ) •`, for the transparency reason recorded above.
  erw [one_smul, smul_eq_mul, ← mul_assoc, hI]

/-- **The normalisation cost, in norms.** Each summand of `Limit.physicalMomentSum` is
`(2π)^{|α|}` times cleanLD's own — the factor recorded on
`Limit.equilibriumClass_of_analyticMomentDatum` and now proved rather than asserted. -/
theorem norm_analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (α : Fin d → ℕ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖analyticMomentFamilyOfSchwartz f0 α 0 η‖
      = (2 * Real.pi) ^ (∑ i, α i)
          * ‖𝓕 (fun v : EuclideanSpace ℝ (Fin d) => coordMonomial α v * f0 v) η‖ := by
  rw [analyticMomentFamilyOfSchwartz_eq_fourier_moment, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

end Limit

end LandauDamping
