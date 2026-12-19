import LandauDamping.Physical.CoeffShear

/-!
# The velocity multiplier at a velocity moment

`Limit.physCoeff_fderiv_velocity` is the plain velocity multiplier on the mixed analysis map,

    physCoeff (∂_{v_j} u) k ξ = i ξ_j · physCoeff u k ξ .

The competitor's equation needs it **at a velocity moment**, where the monomial `v^α` produces one
extra term through the Leibniz rule:

    physMomentCoeff (∂_{v_j} u) α k ξ
      = i ξ_j · physMomentCoeff u α k ξ − α_j · physMomentCoeff u (α − e_j) k ξ .

That is `Limit.dtMoment`'s two summands, up to the sign and normalization
`Limit.physCompetitorFamily` carries, and it is the only integration by parts the equation layer
performs (the position one is replaced by `Limit.physCoeff_shear`).

## The two things this module has to build

* **The derivative of `CylinderFourier.velMonomial` along a coordinate line.**  `velMonomial α` is
  a polynomial, so this is elementary, but it is not in either repository.  The statement is
  `fderiv ℝ (velMonomial α) v e_j = α_j · velMonomial (α − e_j) v`, with `α − e_j` the **truncated**
  `ℕ` subtraction: at `α_j = 0` the coefficient `(α_j : ℂ) = 0` kills the term and the junk index
  is never inspected, exactly as `Limit.dtMoment` and `Limit.gradVCoeff` spell it.
* **`a.e.`-in-position versions of the multiplier.**  The landed `physCoeff_fderiv_velocity` asks
  its velocity integrability at **every** position `x`.  A physical competitor supplies it only
  almost everywhere: `Limit.ae_integrable_velMonomial_mul_of_memPhysHkEll` is a Fubini consequence
  of a joint `L²` bound, and a fibrewise statement for every `x` would need a position sup
  embedding the class does not carry (GATE U4-a).  Since `Limit.boxCoeff` is an integral in `x`,
  a.e. is all that is needed — `boxCoeff_congr_ae` is the observation, and the a.e. multiplier
  follows.

## Regime

Every `d`, every multi-index `α`, every `j`, `k`, `ξ`.  No decay, smallness, Gevrey or
`ε`-uniformity hypothesis; the analytic hypotheses are exactly velocity integrability of the
moment, of the neighbouring moment and of the fibrewise derivative, plus fibrewise
differentiability.

## Fidelity

Helpers throughout; no source `label:`.  This is the integration-by-parts half of blueprint items
19.26–19.28 of `_formalization/r10_physical_uniqueness.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Congruence a.e. in position -/

/-- `Limit.boxCoeff` is an integral in the position variable, so it only sees its argument up to a
`boxMeasure`-null set. -/
theorem boxCoeff_congr_ae {w w' : X d → ℂ}
    (h : w =ᵐ[CylinderFourier.Internal.TorusBox.boxMeasure d] w') (k : LatticeVec d) :
    boxCoeff w k = boxCoeff w' k := by
  rw [boxCoeff_eq_boxMeasure_integral, boxCoeff_eq_boxMeasure_integral]
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by
    dsimp only
    rw [hx])

/-- The same for the mixed analysis map: two profiles whose **fibres** agree for a.e. position have
the same coefficient field. -/
theorem physCoeff_congr_ae {u u' : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d), u x = u' x)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff u k eta = physCoeff u' k eta := by
  rw [physCoeff_apply, physCoeff_apply]
  exact boxCoeff_congr_ae (h.mono fun x hx => by rw [hx]) k

/-! ## The multiplier, a.e. in position -/

/-- **The velocity multiplier with its integrability asked only a.e. in position.**

    physCoeff (∂_{v_j} u) k ξ = i ξ_j · physCoeff u k ξ .

Identical to `Limit.physCoeff_fderiv_velocity` except that `hint` and `hint'` are `a.e.`
statements, which is what a physical competitor supplies (module docstring).  Differentiability is
still asked everywhere: it is free from joint `C¹` regularity and the `fderiv` in the conclusion is
junk without it.

Regime: every `d`, `j`, `k`, `ξ`. -/
theorem physCoeff_fderiv_velocity_ae {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (u x) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hdiff : ∀ x : X d, Differentiable ℝ (u x))
    (hint' : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (fderiv ℝ (u x)) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (j : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun x v => fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) k xi
      = Complex.I * ((xi j : ℝ) : ℂ) * physCoeff u k xi := by
  have hinner : (fun x : X d =>
        velocityAnalysis (fun v => fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) xi)
      =ᵐ[CylinderFourier.Internal.TorusBox.boxMeasure d]
      fun x : X d => Complex.I * ((xi j : ℝ) : ℂ) * velocityAnalysis (u x) xi := by
    filter_upwards [hint, hint'] with x hx hx'
    exact velocityAnalysis_fderiv_single hx (hdiff x) hx' j xi
  rw [physCoeff_apply, physCoeff_apply, boxCoeff_congr_ae hinner k, boxCoeff_const_mul]

/-! ## Additivity -/

/-- `Limit.physCoeff` is additive on jointly integrable profiles — read off the single product
integral `Limit.physCoeff_eq_prodIntegral`, where additivity is `MeasureTheory.integral_add`. -/
theorem physCoeff_add {u u' : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hu' : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u' p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun x v => u x v + u' x v) k eta = physCoeff u k eta + physCoeff u' k eta := by
  have hsum : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2 + u' p.1 p.2)
      (physProdMeasure d) := hu.add hu'
  have hexpand : (∫ p, (u p.1 p.2 + u' p.1 p.2) * mixedChar k eta p ∂(physProdMeasure d))
      = ∫ p, (u p.1 p.2 * mixedChar k eta p + u' p.1 p.2 * mixedChar k eta p)
          ∂(physProdMeasure d) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  rw [physCoeff_eq_prodIntegral hsum k eta, physCoeff_eq_prodIntegral hu k eta,
    physCoeff_eq_prodIntegral hu' k eta, hexpand,
    integral_add (integrable_mul_mixedChar hu k eta) (integrable_mul_mixedChar hu' k eta),
    mul_add]

/-! ## The derivative of a velocity monomial -/

/-- The monomial, with the `j`-th factor split off. -/
theorem velMonomial_eq_mul_erase (α : Fin d → ℕ) (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial α v
      = ((v j : ℝ) : ℂ) ^ (α j) * ∏ i ∈ Finset.univ.erase j, ((v i : ℝ) : ℂ) ^ (α i) := by
  rw [CylinderFourier.velMonomial]
  exact (Finset.mul_prod_erase Finset.univ (fun i => ((v i : ℝ) : ℂ) ^ (α i))
    (Finset.mem_univ j)).symm

/-- The monomial restricted to the `j`-th coordinate line through `v`: only the `j`-th factor
moves. -/
theorem velMonomial_line (α : Fin d → ℕ) (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    CylinderFourier.velMonomial α (v + s • EuclideanSpace.single j (1 : ℝ))
      = (((v j + s : ℝ)) : ℂ) ^ (α j)
        * ∏ i ∈ Finset.univ.erase j, ((v i : ℝ) : ℂ) ^ (α i) := by
  classical
  have hcoord : ∀ i : Fin d,
      (v + s • EuclideanSpace.single j (1 : ℝ)) i = v i + (if i = j then s else 0) := by
    intro i
    simp
  rw [velMonomial_eq_mul_erase α j]
  congr 1
  · rw [hcoord j]
    simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [hcoord i]
    simp [hij]

/-- The velocity monomial is smooth (the `Prod.snd`-free twin of
`Limit.contDiff_velMonomial_snd`). -/
theorem contDiff_velMonomial (α : Fin d → ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (CylinderFourier.velMonomial (n := d) α) := by
  have hcoord : ∀ i : Fin d, ContDiff ℝ n
      (fun v : EuclideanSpace ℝ (Fin d) => ((v i : ℝ) : ℂ)) := fun i =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff
  have hprod : ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin d) =>
      ∏ i, ((v i : ℝ) : ℂ) ^ α i) := contDiff_prod fun i _ => (hcoord i).pow (α i)
  exact hprod

/-- The velocity monomial is differentiable. -/
theorem differentiable_velMonomial (α : Fin d → ℕ) :
    Differentiable ℝ (CylinderFourier.velMonomial (n := d) α) := by
  have hcd : ContDiff ℝ (1 : WithTop ℕ∞) (CylinderFourier.velMonomial (n := d) α) :=
    contDiff_velMonomial α 1
  exact hcd.differentiable one_ne_zero

/-- **The coordinate derivative of the velocity monomial**, along the line.

    d/ds [ (v + s e_j)^α ]|_{s=0} = α_j · v^{α − e_j} .

`α − e_j` is truncated `ℕ` subtraction and **no case split is needed**: the monomial's own
`j`-exponent is `α_j − 1` in the same truncated sense, and at `α_j = 0` the coefficient
`(α_j : ℂ)` vanishes. -/
theorem hasDerivAt_velMonomial_line (α : Fin d → ℕ) (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ => CylinderFourier.velMonomial α (v + s • EuclideanSpace.single j (1 : ℝ)))
      ((α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v) 0 := by
  classical
  set B : ℂ := ∏ i ∈ Finset.univ.erase j, ((v i : ℝ) : ℂ) ^ (α i) with hB
  have hline : HasDerivAt (fun s : ℝ => (((v j + s : ℝ)) : ℂ)) (1 : ℂ) 0 := by
    have hofReal : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) (1 : ℂ) 0 := by
      simpa using! (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasDerivAt (x := (0 : ℝ))
    have h := hofReal.const_add (((v j : ℝ)) : ℂ)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    push_cast
    ring
  have hpow : HasDerivAt (fun s : ℝ => (((v j + s : ℝ)) : ℂ) ^ (α j))
      ((α j : ℂ) * (((v j + (0 : ℝ) : ℝ)) : ℂ) ^ (α j - 1) * 1) 0 := hline.pow (α j)
  have hfull : HasDerivAt
      (fun s : ℝ => (((v j + s : ℝ)) : ℂ) ^ (α j) * B)
      (((α j : ℂ) * (((v j + (0 : ℝ) : ℝ)) : ℂ) ^ (α j - 1) * 1) * B) 0 := hpow.mul_const B
  have hfun : (fun s : ℝ =>
        CylinderFourier.velMonomial α (v + s • EuclideanSpace.single j (1 : ℝ)))
      = fun s : ℝ => (((v j + s : ℝ)) : ℂ) ^ (α j) * B := by
    funext s
    rw [velMonomial_line α j v s, hB]
  have hval : ((α j : ℂ) * (((v j + (0 : ℝ) : ℝ)) : ℂ) ^ (α j - 1) * 1) * B
      = (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v := by
    set β : Fin d → ℕ := α - Pi.single j 1 with hβ
    have hsplit := velMonomial_eq_mul_erase β j v
    have hj : β j = α j - 1 := by
      rw [hβ]
      simp
    have herase : ∀ i ∈ Finset.univ.erase j,
        ((v i : ℝ) : ℂ) ^ (β i) = ((v i : ℝ) : ℂ) ^ (α i) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hbi : β i = α i := by
        rw [hβ]
        simp [hij]
      rw [hbi]
    rw [hsplit, hj, Finset.prod_congr rfl herase, hB]
    push_cast
    ring
  rw [hfun, ← hval]
  exact hfull

/-- **The coordinate derivative of the velocity monomial**, as an `fderiv` evaluation. -/
theorem fderiv_velMonomial_single (α : Fin d → ℕ) (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (CylinderFourier.velMonomial (n := d) α) v (EuclideanSpace.single j (1 : ℝ))
      = (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v := by
  have hdiff : DifferentiableAt ℝ (CylinderFourier.velMonomial (n := d) α) v :=
    (differentiable_velMonomial α) v
  have hcurve : HasDerivAt (fun s : ℝ => v + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add v
    rwa [one_smul] at h
  have hcomp : HasDerivAt
      (fun s : ℝ => CylinderFourier.velMonomial α (v + s • EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ (CylinderFourier.velMonomial (n := d) α) v
        (EuclideanSpace.single j (1 : ℝ))) 0 := by
    have hF : HasFDerivAt (CylinderFourier.velMonomial (n := d) α)
        (fderiv ℝ (CylinderFourier.velMonomial (n := d) α) v) v := hdiff.hasFDerivAt
    have hF' : HasFDerivAt (CylinderFourier.velMonomial (n := d) α)
        (fderiv ℝ (CylinderFourier.velMonomial (n := d) α) v)
        ((fun s : ℝ => v + s • EuclideanSpace.single j (1 : ℝ)) 0) := by
      simpa using hF
    exact hF'.comp_hasDerivAt 0 hcurve
  exact hcomp.unique (hasDerivAt_velMonomial_line α j v)

/-! ## The Leibniz rule at a velocity moment -/

/-- **Leibniz for the velocity moment**, in the direction `e_j`:

    ∂_{v_j}(v^α u) = α_j v^{α − e_j} u + v^α ∂_{v_j} u . -/
theorem fderiv_velMonomial_mul_single {u : EuclideanSpace ℝ (Fin d) → ℂ} (α : Fin d → ℕ)
    (j : Fin d) (hu : Differentiable ℝ u) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w => CylinderFourier.velMonomial α w * u w) v
        (EuclideanSpace.single j (1 : ℝ))
      = (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v * u v
        + CylinderFourier.velMonomial α v
            * fderiv ℝ u v (EuclideanSpace.single j (1 : ℝ)) := by
  have hmono : DifferentiableAt ℝ (CylinderFourier.velMonomial (n := d) α) v :=
    (differentiable_velMonomial α) v
  have hprod := fderiv_mul (𝕜 := ℝ) (c := CylinderFourier.velMonomial (n := d) α) (d := u)
    hmono (hu v)
  have happ := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ =>
    L (EuclideanSpace.single j (1 : ℝ))) hprod
  have hgoal : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α w * u w) v (EuclideanSpace.single j (1 : ℝ))
      = CylinderFourier.velMonomial α v * fderiv ℝ u v (EuclideanSpace.single j (1 : ℝ))
        + u v * fderiv ℝ (CylinderFourier.velMonomial (n := d) α) v
            (EuclideanSpace.single j (1 : ℝ)) := happ
  rw [hgoal, fderiv_velMonomial_single α j v]
  ring

/-! ## The integration by parts -/

/-- **The velocity multiplier at a velocity moment** — one integration by parts in `v_j`, with the
Leibniz remainder the monomial produces:

    physMomentCoeff (∂_{v_j} u) α k ξ
      = i ξ_j · physMomentCoeff u α k ξ − α_j · physMomentCoeff u (α − e_j) k ξ .

This is `Limit.dtMoment`'s pair of summands at `t = 0`, and — through `Limit.physCoeff_shear` — at
every `t`.  The sign of the remainder is `−α_j` here and `+α_j` in `dtMoment` because
`Limit.physCompetitorFamily` carries `(−1)^{|α|}`, which flips between `α` and `α − e_j`.

Regime: every `d`, `α`, `j`, `k`, `ξ`.  The hypotheses are the moment's velocity integrability
(a.e. in position), the same for the fibrewise `fderiv` of the moment, joint integrability of the
two pieces the Leibniz rule separates, and fibrewise differentiability. -/
theorem physMomentCoeff_fderiv_velocity {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (α : Fin d → ℕ) (j : Fin d)
    (hdiff : ∀ x : X d, Differentiable ℝ (u x))
    (hint : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (fun v => CylinderFourier.velMonomial α v * u x v)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint' : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (fderiv ℝ (fun w => CylinderFourier.velMonomial α w * u x w))
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hjoint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d))
    (hjoint' : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) p.2 * u p.1 p.2)
      (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff (fun x v => fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) α k xi
      = Complex.I * ((xi j : ℝ) : ℂ) * physMomentCoeff u α k xi
        - (α j : ℂ) * physMomentCoeff u (α - Pi.single j 1) k xi := by
  classical
  -- the multiplier, applied to the moment `v^α u`
  have hmul := physCoeff_fderiv_velocity_ae
    (u := fun x v => CylinderFourier.velMonomial α v * u x v) hint
    (fun x => (differentiable_velMonomial α).mul (hdiff x)) hint' j k xi
  -- the Leibniz split of the integrand
  have hsplit : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        fderiv ℝ (fun w => CylinderFourier.velMonomial α w * u x w) v
          (EuclideanSpace.single j (1 : ℝ)))
      = fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v
          + CylinderFourier.velMonomial α v
              * fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ)) := by
    funext x v
    exact fderiv_velMonomial_mul_single α j (hdiff x) v
  rw [hsplit] at hmul
  rw [physCoeff_add hjoint' hjoint k xi] at hmul
  -- name the two moment coefficients
  have hA : physCoeff (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v) k xi
      = (α j : ℂ) * physMomentCoeff u (α - Pi.single j 1) k xi := by
    have hfun : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          (α j : ℂ) * CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v)
        = fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          (α j : ℂ) * (CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v) := by
      funext x v
      ring
    rw [hfun, physMomentCoeff, physCoeff_apply, physCoeff_apply]
    have hvel : ∀ x : X d,
        velocityAnalysis (fun v => (α j : ℂ)
            * (CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v)) xi
          = (α j : ℂ) * velocityAnalysis
              (fun v => CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v) xi := by
      intro x
      rw [velocityAnalysis_def, velocityAnalysis_def]
      have hcm : (∫ v : EuclideanSpace ℝ (Fin d), (α j : ℂ)
            * ((CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v)
              * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ)))))
          = (α j : ℂ) * ∫ v : EuclideanSpace ℝ (Fin d),
              (CylinderFourier.velMonomial (α - Pi.single j 1) v * u x v)
                * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) :=
        MeasureTheory.integral_const_mul _ _
      rw [← hcm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      ring
    rw [funext hvel, boxCoeff_const_mul]
  have hB : physCoeff (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v
          * fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) k xi
      = physMomentCoeff (fun x v => fderiv ℝ (u x) v (EuclideanSpace.single j (1 : ℝ))) α k xi :=
    rfl
  rw [hA, hB] at hmul
  have hC : physCoeff (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial α v * u x v) k xi = physMomentCoeff u α k xi := rfl
  rw [hC] at hmul
  linear_combination hmul

end

end Limit

end LandauDamping
