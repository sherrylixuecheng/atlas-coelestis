import LandauDamping.Physical.ClassPositionDeriv

/-!
# One velocity derivative of a class member

`Limit.physCoeff_fderiv_velocity_ae` — the integration by parts the competitor's equation runs on —
asks, for almost every position, that the **fibre's derivative** be velocity-integrable:

    ∀ᵐ x, Integrable (fderiv ℝ (fun w => v^α u x w)) .

`Limit.MemPhysHkEll` controls `iteratedFDeriv ℝ i (physMoment α u)` in `L²`, so the pointwise half
is `Limit.norm_iteratedFDeriv_velocityFibre_le` at order `1`; what has to be supplied is the
**weighted** `L²` bound that turns that into an `L¹` statement, and there the velocity weight does
**not** commute with the derivative.

## The `m = 1` commutator

At one derivative the Leibniz inversion is the two-term product rule and nothing more:

    v_i^s · ∂(v^α u) = ∂(v^{α + s e_i} u) − (v^α u)·∂(v_i^s) ,

and `‖∂(v_i^s)‖ ≤ s|v_i|^{s−1}`, so the remainder is the moment `v^{α + (s−1)e_i} u` — one order
lower, and controlled by the same class.  Both terms are therefore `L²`, which is all the
Cauchy–Schwarz needs.  **The general-`m` version is not this cheap** and is deferred
(`MATH-R10-velocity-moment-commutator`); `m = 1` is separable and is exactly what the equation
needs.

## Regime

Every `d`, `K`, `L`; `2 ≤ K`, `|α| ≤ L` and the slack `d < 2(L − |α|)` — which in particular forces
`|α| < L`, so one moment order is left over for the weight.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The derivative of a coordinate power -/

/-- The coordinate power `q ↦ (q₂)_i^s`, as a function on the product. -/
def coordPowSnd (i : Fin d) (s : ℕ) (p : X d × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((p.2 i : ℝ) : ℂ) ^ s

/-- The coordinate projection on the velocity factor, as a continuous linear map of norm `≤ 1`. -/
def coordProjSnd (i : Fin d) : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj i).comp
    (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))

@[simp] theorem coordProjSnd_apply (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    coordProjSnd i p = ((p.2 i : ℝ) : ℂ) := rfl

theorem norm_coordProjSnd_le (i : Fin d) : ‖coordProjSnd (d := d) i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul, coordProjSnd_apply, Complex.norm_real, Real.norm_eq_abs]
  calc |p.2 i| ≤ ‖p.2‖ := by
        have hsingle := PiLp.norm_apply_le (p := 2) p.2 i
        simpa [Real.norm_eq_abs] using hsingle
    _ ≤ ‖p‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _

/-- **The derivative of a coordinate power**, with the bound the commutator spends. -/
theorem norm_fderiv_coordPowSnd_le (i : Fin d) (s : ℕ)
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (coordPowSnd (d := d) i s) p‖ ≤ (s : ℝ) * |p.2 i| ^ (s - 1) := by
  have hlin : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) => ((q.2 i : ℝ) : ℂ))
      (coordProjSnd (d := d) i) p := (coordProjSnd (d := d) i).hasFDerivAt
  have hpow : HasFDerivAt (coordPowSnd (d := d) i s)
      ((s • ((p.2 i : ℝ) : ℂ) ^ (s - 1)) • (coordProjSnd (d := d) i)) p := hlin.pow s
  rw [hpow.fderiv, norm_smul]
  have h1 : ‖(s • ((p.2 i : ℝ) : ℂ) ^ (s - 1) : ℂ)‖ = (s : ℝ) * |p.2 i| ^ (s - 1) := by
    rw [nsmul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
  have h2 : (0 : ℝ) ≤ ‖(s • ((p.2 i : ℝ) : ℂ) ^ (s - 1) : ℂ)‖ := norm_nonneg _
  calc ‖(s • ((p.2 i : ℝ) : ℂ) ^ (s - 1) : ℂ)‖ * ‖coordProjSnd (d := d) i‖
      ≤ ‖(s • ((p.2 i : ℝ) : ℂ) ^ (s - 1) : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_coordProjSnd_le i) h2
    _ = (s : ℝ) * |p.2 i| ^ (s - 1) := by rw [mul_one, h1]

/-! ## The commutator at one derivative -/

/-- **The `m = 1` velocity-moment commutator.**

    |v_i|^s·‖∂(v^α u) p‖ ≤ ‖∂(v^{α + s e_i} u) p‖ + s·‖v^{α + (s−1) e_i} u p‖ ,

the two-term product rule read backwards.  The remainder is a moment one order lower, so the class
controls both sides.

Regime: every `d`, `α`, `i`, `s`, `p`; `u` differentiable at `p` (which the class supplies). -/
theorem norm_coordPow_mul_fderiv_physMoment_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (α : Fin d → ℕ) (i : Fin d) (s : ℕ)
    (hu : Differentiable ℝ (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    |p.2 i| ^ s * ‖fderiv ℝ (physMoment α u) p‖
      ≤ ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
        + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖ := by
  classical
  have hmomdiff : Differentiable ℝ (physMoment α u) := by
    have hmon : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial α p.2) :=
      contDiff_velMonomial_snd α _
    exact (hmon.differentiable (by exact_mod_cast Nat.one_ne_zero)).mul hu
  have hcdiff : Differentiable ℝ (coordPowSnd (d := d) i s) := by
    intro q
    have hlin : HasFDerivAt (fun r : X d × EuclideanSpace ℝ (Fin d) => ((r.2 i : ℝ) : ℂ))
        (coordProjSnd (d := d) i) q := (coordProjSnd (d := d) i).hasFDerivAt
    exact (hlin.pow s).differentiableAt
  -- the product rule on the joint function
  have hprod := fderiv_mul (𝕜 := ℝ) (c := coordPowSnd (d := d) i s) (d := physMoment α u)
    (hcdiff p) (hmomdiff p)
  have hmomeq : (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        coordPowSnd (d := d) i s q * physMoment α u q)
      = physMoment (α + (Pi.single i s : Fin d → ℕ)) u := by
    funext q
    rw [coordPowSnd, physMoment_apply, physMoment_apply, velMonomial_add_single]
    ring
  have hprod' : fderiv ℝ (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        coordPowSnd (d := d) i s q * physMoment α u q) p
      = coordPowSnd (d := d) i s p • fderiv ℝ (physMoment α u) p
        + physMoment α u p • fderiv ℝ (coordPowSnd (d := d) i s) p := hprod
  have hfd : fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p
      = coordPowSnd (d := d) i s p • fderiv ℝ (physMoment α u) p
        + physMoment α u p • fderiv ℝ (coordPowSnd (d := d) i s) p := by
    rw [← hmomeq]
    exact hprod'
  -- read the product rule backwards and take norms
  have hsplit : coordPowSnd (d := d) i s p • fderiv ℝ (physMoment α u) p
      = fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p
        - physMoment α u p • fderiv ℝ (coordPowSnd (d := d) i s) p := by
    rw [hfd]
    abel
  have hnormleft : ‖coordPowSnd (d := d) i s p • fderiv ℝ (physMoment α u) p‖
      = |p.2 i| ^ s * ‖fderiv ℝ (physMoment α u) p‖ := by
    rw [norm_smul, coordPowSnd, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hrem : ‖physMoment α u p • fderiv ℝ (coordPowSnd (d := d) i s) p‖
      ≤ (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖ := by
    rw [norm_smul]
    have hcalc : ‖physMoment α u p‖ * ‖fderiv ℝ (coordPowSnd (d := d) i s) p‖
        ≤ ‖physMoment α u p‖ * ((s : ℝ) * |p.2 i| ^ (s - 1)) :=
      mul_le_mul_of_nonneg_left (norm_fderiv_coordPowSnd_le i s p) (norm_nonneg _)
    refine hcalc.trans (le_of_eq ?_)
    have hmom : ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖
        = |p.2 i| ^ (s - 1) * ‖physMoment α u p‖ := by
      rw [physMoment_apply, physMoment_apply, velMonomial_add_single,
        show ((p.2 i : ℝ) : ℂ) ^ (s - 1) * CylinderFourier.velMonomial α p.2 * u p.1 p.2
            = ((p.2 i : ℝ) : ℂ) ^ (s - 1)
              * (CylinderFourier.velMonomial α p.2 * u p.1 p.2) from by ring,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hmom]
    ring
  calc |p.2 i| ^ s * ‖fderiv ℝ (physMoment α u) p‖
      = ‖coordPowSnd (d := d) i s p • fderiv ℝ (physMoment α u) p‖ := hnormleft.symm
    _ = ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p
          - physMoment α u p • fderiv ℝ (coordPowSnd (d := d) i s) p‖ := by rw [hsplit]
    _ ≤ ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
          + ‖physMoment α u p • fderiv ℝ (coordPowSnd (d := d) i s) p‖ := norm_sub_le _ _
    _ ≤ ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
          + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖ :=
        add_le_add le_rfl hrem

/-! ## The weighted `L²` bound -/

/-- The first derivative of a moment is in `L²`, from the class read at order `1`. -/
theorem memLp_norm_fderiv_physMoment {K L : ℕ} (hK : 1 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {γ : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ L) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment γ u) p‖) 2
      (physProdMeasure d) := by
  have hmem := hu.memLp (mem_multiIndexLeDeg.mpr hγ) hK
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment γ u) p‖)
      = fun p : X d × EuclideanSpace ℝ (Fin d) => ‖iteratedFDeriv ℝ 1 (physMoment γ u) p‖ := by
    funext p
    rw [norm_iteratedFDeriv_one]
  rw [hfun]
  exact hmem.norm

/-- **The weighted `L²` bound on one velocity derivative of a moment**, through the `m = 1`
commutator.

Regime: every `d`, `K`, `L`, `α`, `s` with `1 ≤ K` and `|α| + s ≤ L`. -/
theorem memLp_velocityBracket_pow_mul_norm_fderiv {K L : ℕ} (hK : 1 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {α : Fin d → ℕ} {s : ℕ} (hαs : (∑ i, α i) + s ≤ L) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖) 2 (physProdMeasure d) := by
  classical
  have hαL : (∑ i, α i) ≤ L := by omega
  have hudiff : Differentiable ℝ (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
    hu.contDiff.differentiable (by exact_mod_cast (by omega : K ≠ 0))
  -- the `d + 1` dominating pieces
  have h0 : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment α u) p‖) 2
      (physProdMeasure d) := memLp_norm_fderiv_physMoment hK hu hαL
  have hstep : ∀ i : Fin d, MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
        + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖) 2
      (physProdMeasure d) := by
    intro i
    have hdeg : (∑ x, (α + (Pi.single i s : Fin d → ℕ)) x) ≤ L := by
      rw [sum_add_pi_single]
      omega
    have hdeg' : (∑ x, (α + (Pi.single i (s - 1) : Fin d → ℕ)) x) ≤ L := by
      rw [sum_add_pi_single]
      omega
    exact (memLp_norm_fderiv_physMoment hK hu hdeg).add
      ((memLp_physMoment hu hdeg').norm.const_mul (s : ℝ))
  have hsum : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∑ i : Fin d, (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
        + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖)) 2
      (physProdMeasure d) := memLp_finsetSum _ fun i _ => hstep i
  have hdom : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      physMomentDomConst d s * (‖fderiv ℝ (physMoment α u) p‖
        + ∑ i : Fin d, (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
          + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖))) 2
      (physProdMeasure d) := (h0.add hsum).const_mul _
  -- measurability of the weighted function
  have hfdcont : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖) (physProdMeasure d) := by
    have hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖fderiv ℝ (physMoment α u) p‖) := by
      have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment α u) p‖)
          = fun p : X d × EuclideanSpace ℝ (Fin d) =>
            ‖iteratedFDeriv ℝ 1 (physMoment α u) p‖ := by
        funext p
        rw [norm_iteratedFDeriv_one]
      rw [hfun]
      have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (physMoment α u) := by
        refine (contDiff_physMoment α hu.contDiff).of_le ?_
        exact_mod_cast hK
      exact (hcd.continuous_iteratedFDeriv le_rfl).norm
    exact (((continuous_velocityBracket.comp continuous_snd).pow s).mul
      hcont).aestronglyMeasurable
  refine hdom.of_le hfdcont (Filter.Eventually.of_forall fun p => ?_)
  have hlhs0 : (0 : ℝ) ≤ velocityBracket p.2 ^ s * ‖fderiv ℝ (physMoment α u) p‖ :=
    mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le s) (norm_nonneg _)
  have hbound : velocityBracket p.2 ^ s * ‖fderiv ℝ (physMoment α u) p‖
      ≤ physMomentDomConst d s * (‖fderiv ℝ (physMoment α u) p‖
        + ∑ i : Fin d, (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
          + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖)) := by
    -- the scalar domination of the weight, then the commutator in each coordinate
    set G : X d → EuclideanSpace ℝ (Fin d) → ℂ := fun x v =>
      ((‖fderiv ℝ (physMoment α u) (x, v)‖ : ℝ) : ℂ) with hG
    have hweight := velocityBracket_pow_mul_norm_le s G p
    have hG0 : ‖physMoment (0 : Fin d → ℕ) G p‖ = ‖fderiv ℝ (physMoment α u) p‖ := by
      rw [physMoment_zero, hG, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hGi : ∀ i : Fin d, ‖physMoment (Pi.single i s) G p‖
        = |p.2 i| ^ s * ‖fderiv ℝ (physMoment α u) p‖ := by
      intro i
      rw [physMoment_apply, velMonomial_pi_single, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, hG, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hGnorm : ‖G p.1 p.2‖ = ‖fderiv ℝ (physMoment α u) p‖ := by
      rw [hG, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hGnorm] at hweight
    refine hweight.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (physMomentDomConst_nonneg d s)
    rw [hG0]
    refine add_le_add le_rfl ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hGi i]
    exact norm_coordPow_mul_fderiv_physMoment_le α i s hudiff p
  have hrhs0 : (0 : ℝ) ≤ physMomentDomConst d s * (‖fderiv ℝ (physMoment α u) p‖
      + ∑ i : Fin d, (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
        + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖)) := by
    refine mul_nonneg (physMomentDomConst_nonneg d s) ?_
    have : (0 : ℝ) ≤ ∑ i : Fin d,
        (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
          + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h0' : (0 : ℝ) ≤ ‖fderiv ℝ (physMoment α u) p‖ := norm_nonneg _
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs0, abs_of_nonneg hrhs0]
  exact hbound

/-! ## The `L¹` bound and the fibrewise consequence -/

/-- **One velocity derivative of a moment is integrable**, by Cauchy–Schwarz against
`⟨v⟩^{-(L-|α|)}`.

Regime: every `d`, `K`, `L`, `α` with `1 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem integrable_norm_fderiv_physMoment {K L : ℕ} (hK : 1 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment α u) p‖)
      (physProdMeasure d) := by
  classical
  set s : ℕ := L - ∑ i, α i with hs
  have hαs : (∑ i, α i) + s ≤ L := by
    rw [hs]
    omega
  have hGw := memLp_velocityBracket_pow_mul_norm_fderiv (s := s) hK hu hαs
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d (by rw [hs]; exact hslack)
  have hmul : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹
        * ((velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖)) 1
      (physProdMeasure d) := MemLp.fun_mul hw hGw
  have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹
        * ((velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖))
      (physProdMeasure d) := memLp_one_iff_integrable.mp hmul
  refine hint.congr (Filter.Eventually.of_forall fun p => ?_)
  have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 s).ne', one_mul]

/-- **The fibrewise velocity integrability of the derivative of a moment**, which is what
`Limit.physCoeff_fderiv_velocity_ae` reads.

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem ae_integrable_fderiv_velocityFibre {K L : ℕ} (hK : 2 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) :
    ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α w * u x w)) volume := by
  classical
  have hjoint := integrable_norm_fderiv_physMoment (K := K) (L := L) (by omega) hu hα hslack
  have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment α u) p‖)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hjoint
  have hae := hprod.prod_right_ae
  -- the fibre is `C²`, so its derivative is continuous
  have hcd2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (physMoment α u) := by
    refine (contDiff_physMoment α hu.contDiff).of_le ?_
    exact_mod_cast hK
  filter_upwards [hae] with x hx
  have hfibcd : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞)
      (fun w : EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial α w * u x w) := by
    have hinc : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin d) => ((x, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_const.prodMk contDiff_id
    exact hcd2.comp hinc
  have hmeas : AEStronglyMeasurable (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α w * u x w)) volume := by
    have hcont : Continuous (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α w * u x w)) := by
      refine hfibcd.continuous_fderiv ?_
      norm_num
    exact hcont.aestronglyMeasurable
  refine Integrable.mono' hx hmeas (Filter.Eventually.of_forall fun v => ?_)
  have hbound : ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α w * u x w) v‖
      ≤ ‖fderiv ℝ (physMoment α u) (x, v)‖ := by
    have h1 : ‖iteratedFDeriv ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial α w * u x w) v‖
        ≤ ‖iteratedFDeriv ℝ 1 (physMoment α u) (x, v)‖ := by
      have hcd1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
          (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            CylinderFourier.velMonomial α p.2 * u p.1 p.2) := by
        refine hcd2.of_le ?_
        exact_mod_cast (by omega : (1 : ℕ) ≤ 2)
      exact norm_iteratedFDeriv_velocityFibre_le
        (u := fun x v => CylinderFourier.velMonomial α v * u x v) hcd1 x v
    rwa [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
  exact hbound

end

end Limit

end LandauDamping
