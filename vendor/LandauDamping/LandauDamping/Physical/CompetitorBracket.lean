import LandauDamping.Physical.CoeffPositionMultiplier
import LandauDamping.Physical.CompetitorEquilibrium
import LandauDamping.Physical.MomentDeriv
import LandauDamping.Limit.Profile.Moments

/-!
# The `𝒟ₜ` bracket at the competitor's coefficients

`Limit.dtMoment t c α j` is the coefficient-space name of the `α`-th velocity moment of
`(𝒟ₜ c₀)_j`, where `𝒟ₜ = ∂_v − t∂_z` is the bracket the profile equation carries.  This module
proves that the competitor's own family realizes it:

    physCompetitorFamily (𝒟ₜ g)_j α k η = dtMoment t (physCompetitorFamily g) α j k η ,

for `g` a member of the physical class, `2π`-periodic in position.

## The two multipliers, and the sign

`𝒟ₜ` is a difference of one velocity derivative and `t` times one position derivative, and the
analysis map turns each into a symbol:

* `Limit.physMomentCoeff_fderiv_velocity` — `i η_j` with the Leibniz remainder `−α_j` at the
  neighbouring moment (`Physical/MomentDeriv.lean`, side conditions from
  `Physical/ClassVelocityStep.lean`);
* `Limit.physMomentCoeff_coordDerivX_of_memPhysHkEll` — `i k_j`, at fibrewise cost
  (`Physical/CoeffPositionMultiplier.lean`).

Together they give `i(η − t·k)_j`, which is `Nonlinear.dtSymbol t k η j` on the nose.  **The
remainder's sign flips**: the integration by parts produces `−α_j`, `Limit.dtMoment` carries
`+α_j`, and the difference is `Limit.physCompetitorFamily`'s own `(−1)^{|α|}`, which changes sign
between `α` and `α − e_j`.  That is the convention factor
`MATH-R10-competitor-coefficient-convention` pinned, reappearing here as an arithmetic identity
rather than as a choice — and at `α_j = 0` both sides' remainder dies by its own coefficient, so
the truncated `ℕ` subtraction is never inspected.

## Regime

Every `d`, `K`, `L`, `t`, `α`, `j`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and the Cauchy–Schwarz slack
`d < 2(L − |α|)`; `g` `2π`-periodic in position and in `H^K_L`.  No smallness, no Gevrey, no `ε`.

## Fidelity

This is the bracket half of blueprint item 19.27 of
`_formalization/r10_physical_uniqueness.blueprint.md`; helper, no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The bracket -/

/-- **The `𝒟ₜ = ∂_v − t∂_z` bracket of a profile**, as a function of `(z, v)`. -/
def dtBracket (t : ℝ) (j : Fin d) (g : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    X d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun z v => fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))
    - ((t : ℝ) : ℂ) * CoordSobolev.coordDerivX j (fun y : X d => g y v) z

theorem dtBracket_apply (t : ℝ) (j : Fin d) (g : X d → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    dtBracket t j g z v
      = fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))
        - ((t : ℝ) : ℂ) * CoordSobolev.coordDerivX j (fun y : X d => g y v) z := rfl

/-! ## The velocity moment of the bracket is integrable -/

/-- The moment of one velocity derivative is integrable: the Leibniz rule writes it as the
derivative of the moment minus a lower moment, and the class controls both. -/
theorem integrable_physMoment_velocityDeriv {K L : ℕ} (hK : 2 ≤ K)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemPhysHkEll K L g)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) (j : Fin d) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (g p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) := by
  classical
  have hαj : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ L := by
    have hle : ∀ i : Fin d, (α - (Pi.single j 1 : Fin d → ℕ)) i ≤ α i := fun i => by
      simp only [Pi.sub_apply]
      omega
    exact le_trans (Finset.sum_le_sum fun i _ => hle i) hα
  have hslackj : d < 2 * (L - ∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) := by
    have hmono : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ ∑ i, α i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      omega
    omega
  -- the two integrable majorants
  have hfd := integrable_norm_fderiv_physMoment (K := K) (L := L) (by omega) hg hα hslack
  have hlow := integrable_physMoment_of_memPhysHkEll hαj hslackj hg
  have hsum : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment α g) p‖
        + (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) g p‖)
      (physProdMeasure d) := hfd.add (hlow.norm.const_mul _)
  -- joint continuity of the integrand
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2) := by
    refine hg.contDiff.of_le ?_
    exact_mod_cast (by omega : (1 : ℕ) ≤ K)
  have hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (g p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) := by
    have hvel : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedVelocityDeriv j 1 g p.1 p.2) := continuous_iteratedVelocityDeriv j 1 hcd
    exact ((continuous_velMonomial α).comp continuous_snd).mul hvel
  refine hsum.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  -- the Leibniz rule, read backwards
  have hgdiff : Differentiable ℝ (g p.1) := by
    have hinc : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin d) => ((p.1, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_const.prodMk contDiff_id
    exact (hcd.comp hinc).differentiable (by exact_mod_cast Nat.one_ne_zero)
  have hleib := fderiv_velMonomial_mul_single (u := g p.1) α j hgdiff p.2
  have hsplit : CylinderFourier.velMonomial α p.2
      * fderiv ℝ (g p.1) p.2 (EuclideanSpace.single j (1 : ℝ))
      = fderiv ℝ (fun w => CylinderFourier.velMonomial α w * g p.1 w) p.2
          (EuclideanSpace.single j (1 : ℝ))
        - (α j : ℂ) * CylinderFourier.velMonomial (α - (Pi.single j 1 : Fin d → ℕ)) p.2
            * g p.1 p.2 := by
    rw [hleib]
    ring
  have hfib : ‖fderiv ℝ (fun w => CylinderFourier.velMonomial α w * g p.1 w) p.2
        (EuclideanSpace.single j (1 : ℝ))‖
      ≤ ‖fderiv ℝ (physMoment α g) p‖ := by
    have hle : ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
          CylinderFourier.velMonomial α w * g p.1 w) p.2‖
        ≤ ‖fderiv ℝ (physMoment α g) p‖ := by
      have hcd' : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
          (fun q : X d × EuclideanSpace ℝ (Fin d) =>
            CylinderFourier.velMonomial α q.2 * g q.1 q.2) := by
        refine (contDiff_physMoment α hg.contDiff).of_le ?_
        exact_mod_cast (by omega : (1 : ℕ) ≤ K)
      have h1 := norm_iteratedFDeriv_velocityFibre_le
        (u := fun x v => CylinderFourier.velMonomial α v * g x v) hcd' p.1 p.2
      rwa [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
    refine le_trans ?_ hle
    have hone : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
      rw [PiLp.norm_single]
      norm_num
    have hop := (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α w * g p.1 w) p.2).le_opNorm_of_le hone
    rwa [mul_one] at hop
  have hlowp : ‖(α j : ℂ) * CylinderFourier.velMonomial (α - (Pi.single j 1 : Fin d → ℕ)) p.2
        * g p.1 p.2‖
      = (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) g p‖ := by
    rw [physMoment_apply, mul_assoc, norm_mul, Complex.norm_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (physMoment α g) p‖
    + (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) g p‖), hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  rw [hlowp]
  exact add_le_add hfib le_rfl

/-- The velocity moment of **one position derivative** is jointly integrable.  Unlike the velocity
direction, this is not a commutator at all: a position derivative passes through the velocity weight
untouched (`Limit.iteratedPositionDeriv_const_mul`), so the statement is
`Limit.integrable_iteratedPositionDeriv_physMoment` at `m = 1` with the weight moved across.

Regime: every `d`, `K`, `L`, `α`, `j` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem integrable_physMoment_positionDeriv {K L : ℕ} (hK : 2 ≤ K)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemPhysHkEll K L g) {α : Fin d → ℕ}
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) (j : Fin d) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * CoordSobolev.coordDerivX j (fun y : X d => g y p.2) p.1) (physProdMeasure d) := by
  have hbase : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j 1 (fun x v => CylinderFourier.velMonomial α v * g x v) p.1 p.2)
      (physProdMeasure d) :=
    integrable_iteratedPositionDeriv_physMoment (m := 1) hg (by omega) hα hslack j
  have hufib : ∀ w : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) fun y : X d => g y w := by
    intro w
    have hjoint : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2) := by
      refine hg.contDiff.of_le ?_
      exact_mod_cast (by omega : (1 : ℕ) ≤ K)
    have hinc : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun y : X d => ((y, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    exact hjoint.comp hinc
  have hcomm : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      iteratedPositionDeriv j 1 (fun x v => CylinderFourier.velMonomial α v * g x v) p.1 p.2
        = CylinderFourier.velMonomial α p.2
          * CoordSobolev.coordDerivX j (fun y : X d => g y p.2) p.1 := fun p =>
    iteratedPositionDeriv_const_mul j 1
      (c := fun w : EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial α w)
      (u := g) hufib p.1 p.2
  exact hbase.congr (Filter.Eventually.of_forall hcomm)

/-- The velocity moment of the **whole bracket** is jointly integrable — the hypothesis every
shear-product statement about `𝒟ₜ` needs, assembled once from its two directions.

Regime: every `d`, `K`, `L`, `t`, `α`, `j` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem integrable_physMoment_dtBracket {K L : ℕ} (hK : 2 ≤ K)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemPhysHkEll K L g) {α : Fin d → ℕ}
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) (t : ℝ) (j : Fin d) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * dtBracket t j g p.1 p.2) (physProdMeasure d) := by
  have hsum := (integrable_physMoment_velocityDeriv hK hg hα hslack j).add
    ((integrable_physMoment_positionDeriv hK hg hα hslack j).const_mul (-(((t : ℝ) : ℂ))))
  refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply]
  rw [dtBracket_apply]
  ring

/-! ## Linearity of the analysis map in the profile -/

/-- A scalar factors out of `Limit.physCoeff`, unconditionally: both the velocity transform and the
box integral are linear, and at a non-integrable integrand both sides are the junk value. -/
theorem physCoeff_const_mul (c : ℂ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (fun x v => c * u x v) k eta = c * physCoeff u k eta := by
  have hvel : (fun x : X d => velocityAnalysis (fun v => c * u x v) eta)
      = fun x : X d => c * velocityAnalysis (u x) eta := by
    funext x
    exact velocityAnalysis_const_mul c (u x) eta
  rw [physCoeff_apply, physCoeff_apply, hvel, boxCoeff_const_mul]

/-- Each velocity fibre of a class member is differentiable — `2 ≤ K` spent at its cheapest. -/
theorem differentiable_velocityFibre {K L : ℕ} (hK : 2 ≤ K)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemPhysHkEll K L g) (x : X d) :
    Differentiable ℝ (g x) := by
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2) := by
    refine hg.contDiff.of_le ?_
    exact_mod_cast (by omega : (1 : ℕ) ≤ K)
  have hinc : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun w : EuclideanSpace ℝ (Fin d) => ((x, w) : X d × EuclideanSpace ℝ (Fin d))) :=
    contDiff_const.prodMk contDiff_id
  exact (hcd.comp hinc).differentiable (by exact_mod_cast Nat.one_ne_zero)

/-! ## The velocity gradient -/

/-- **The competitor's family realizes `Limit.gradVCoeff`.**

    physCompetitorFamily (∂_{v_j} g) α k η = gradVCoeff (physCompetitorFamily g) α j k η .

This is the velocity half of the bracket on its own, and it is where the sign convention is tested
in isolation: the integration by parts produces `i η_j·a_α − α_j·a_{α−e_j}`, `Limit.gradVCoeff`
carries `i η_j·a_α + α_j·a_{α−e_j}`, and the difference is `Limit.physCompetitorFamily`'s
`(−1)^{|α|}` changing sign between `α` and `α − e_j`.  At `α_j = 0` both remainders die by their
own coefficient, so the truncated `ℕ` subtraction is never inspected.

Regime: every `d`, `K`, `L`, `α`, `j`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`; `g`
in `H^K_L`. No periodicity is needed — this half never touches the position variable. -/
theorem physCompetitorFamily_fderiv_velocity {K L : ℕ} (hK : 2 ≤ K)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemPhysHkEll K L g) {α : Fin d → ℕ}
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) (j : Fin d) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily
        (fun z v => fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) α k eta
      = gradVCoeff (physCompetitorFamily g) α j k eta := by
  classical
  have hαj : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ L := by
    have hle : ∀ i : Fin d, (α - (Pi.single j 1 : Fin d → ℕ)) i ≤ α i := fun i => by
      simp only [Pi.sub_apply]
      omega
    exact le_trans (Finset.sum_le_sum fun i _ => hle i) hα
  have hslackj : d < 2 * (L - ∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) := by
    have hmono : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ ∑ i, α i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      omega
    omega
  have hvelmul := physMomentCoeff_fderiv_velocity (u := g) α j
    (differentiable_velocityFibre hK hg)
    (ae_integrable_velMonomial_mul_of_memPhysHkEll hα hslack hg)
    (ae_integrable_fderiv_velocityFibre hK hg hα hslack)
    (integrable_physMoment_velocityDeriv hK hg hα hslack j)
    (((integrable_physMoment_of_memPhysHkEll hαj hslackj hg).const_mul ((α j : ℂ))).congr
      (Filter.Eventually.of_forall fun p =>
        (mul_assoc ((α j : ℂ)) (CylinderFourier.velMonomial
          (α - (Pi.single j 1 : Fin d → ℕ)) p.2) (g p.1 p.2)).symm)) k eta
  rw [physCompetitorFamily_apply, hvelmul, gradVCoeff_apply, physCompetitorFamily_apply,
    physCompetitorFamily_apply]
  by_cases hj : α j = 0
  · rw [hj]
    push_cast
    ring
  · have hdec : α = (α - (Pi.single j 1 : Fin d → ℕ)) + (Pi.single j 1 : Fin d → ℕ) := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]
    have hexp : (∑ i, α i) = (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) + 1 := by
      have h := MultiIndex.sum_add_single (α - (Pi.single j 1 : Fin d → ℕ)) j
      rw [← hdec] at h
      exact h
    rw [hexp, pow_succ]
    ring

/-! ## The bracket identity -/

/-- **The competitor's family realizes `Limit.dtMoment`.**

    physCompetitorFamily (𝒟ₜ g)_j α k η = dtMoment t (physCompetitorFamily g) α j k η .

The velocity multiplier contributes `i η_j` with the Leibniz remainder `−α_j` at the neighbouring
moment, the position multiplier contributes `−t·i k_j`, and together they are
`Nonlinear.dtSymbol t k η j`.  The remainder's sign flips against `Limit.dtMoment`'s `+α_j` because
`Limit.physCompetitorFamily` carries `(−1)^{|α|}`, which changes sign between `α` and `α − e_j`;
at `α_j = 0` both remainders die by their own coefficient and the truncated `ℕ` subtraction is
never inspected.

Regime: every `d`, `K`, `L`, `t`, `α`, `j`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and
`d < 2(L − |α|)`; `g` `2π`-periodic in position and in `H^K_L`. -/
theorem physCompetitorFamily_dtBracket {K L : ℕ} (hK : 2 ≤ K)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => g x v)
    (hg : MemPhysHkEll K L g) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i)) (t : ℝ) (j : Fin d) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily (dtBracket t j g) α k eta
      = dtMoment t (physCompetitorFamily g) α j k eta := by
  classical
  -- the neighbouring moment's budget
  have hαj : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ L := by
    have hle : ∀ i : Fin d, (α - (Pi.single j 1 : Fin d → ℕ)) i ≤ α i := fun i => by
      simp only [Pi.sub_apply]
      omega
    exact le_trans (Finset.sum_le_sum fun i _ => hle i) hα
  have hslackj : d < 2 * (L - ∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) := by
    have hmono : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ ∑ i, α i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      omega
    omega
  -- the two multipliers
  have hvelmul := physMomentCoeff_fderiv_velocity (u := g) α j
    (differentiable_velocityFibre hK hg)
    (ae_integrable_velMonomial_mul_of_memPhysHkEll hα hslack hg)
    (ae_integrable_fderiv_velocityFibre hK hg hα hslack)
    (integrable_physMoment_velocityDeriv hK hg hα hslack j)
    (((integrable_physMoment_of_memPhysHkEll hαj hslackj hg).const_mul ((α j : ℂ))).congr
      (Filter.Eventually.of_forall fun p =>
        (mul_assoc ((α j : ℂ)) (CylinderFourier.velMonomial
          (α - (Pi.single j 1 : Fin d → ℕ)) p.2) (g p.1 p.2)).symm)) k eta
  have hposmul := physMomentCoeff_coordDerivX_of_memPhysHkEll hK hper hg hα hslack j k eta
  -- linearity along the bracket
  have hjointv : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (g p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) :=
    integrable_physMoment_velocityDeriv hK hg hα hslack j
  have hjointz : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * (-(((t : ℝ) : ℂ)) * CoordSobolev.coordDerivX j (fun y : X d => g y p.2) p.1))
      (physProdMeasure d) := by
    have hmul := (integrable_physMoment_positionDeriv hK hg hα hslack j).const_mul
      (-(((t : ℝ) : ℂ)))
    refine hmul.congr (Filter.Eventually.of_forall fun p => ?_)
    ring
  have hsplit : physMomentCoeff (dtBracket t j g) α k eta
      = physMomentCoeff (fun z v => fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) α k eta
        + (-(((t : ℝ) : ℂ)))
          * physMomentCoeff (fun z v =>
              CoordSobolev.coordDerivX j (fun y : X d => g y v) z) α k eta := by
    have hfun : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v * dtBracket t j g z v)
        = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          (CylinderFourier.velMonomial α v
            * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ)))
          + (CylinderFourier.velMonomial α v
            * (-(((t : ℝ) : ℂ))
              * CoordSobolev.coordDerivX j (fun y : X d => g y v) z)) := by
      funext z v
      rw [dtBracket_apply]
      ring
    have hscal : physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v
            * (-(((t : ℝ) : ℂ))
              * CoordSobolev.coordDerivX j (fun y : X d => g y v) z)) k eta
        = (-(((t : ℝ) : ℂ)))
          * physMomentCoeff (fun z v =>
              CoordSobolev.coordDerivX j (fun y : X d => g y v) z) α k eta := by
      have hre : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
            CylinderFourier.velMonomial α v
              * (-(((t : ℝ) : ℂ))
                * CoordSobolev.coordDerivX j (fun y : X d => g y v) z))
          = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
            (-(((t : ℝ) : ℂ)))
              * (CylinderFourier.velMonomial α v
                * CoordSobolev.coordDerivX j (fun y : X d => g y v) z) := by
        funext z v
        ring
      rw [hre, physCoeff_const_mul]
      rfl
    have hunfold : physMomentCoeff (dtBracket t j g) α k eta
        = physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
            CylinderFourier.velMonomial α v * dtBracket t j g z v) k eta := rfl
    rw [hunfold, hfun, physCoeff_add hjointv hjointz, hscal]
    rfl
  -- the symbol
  have hsym : Nonlinear.dtSymbol t k eta j
      = Complex.I * ((eta j : ℝ) : ℂ) - ((t : ℝ) : ℂ) * (Complex.I * ((k j : ℝ) : ℂ)) := by
    rw [Nonlinear.dtSymbol_apply]
    have hcoord : ((eta - t • (CylinderFourier.latticeToEuclidean k :
          EuclideanSpace ℝ (Fin d))) j : ℝ) = (eta j : ℝ) - t * ((k j : ℤ) : ℝ) := by
      simp only [CylinderFourier.latticeToEuclidean_apply, WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hcoord]
    push_cast
    ring
  -- assemble
  rw [physCompetitorFamily_apply, hsplit, hvelmul, hposmul, dtMoment_apply,
    physCompetitorFamily_apply, physCompetitorFamily_apply, hsym]
  by_cases hj : α j = 0
  · rw [hj]
    push_cast
    ring
  · have hdec : α = (α - (Pi.single j 1 : Fin d → ℕ)) + (Pi.single j 1 : Fin d → ℕ) := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]
    have hexp : (∑ i, α i) = (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) + 1 := by
      have h := MultiIndex.sum_add_single (α - (Pi.single j 1 : Fin d → ℕ)) j
      rw [← hdec] at h
      exact h
    rw [hexp, pow_succ]
    ring

end

end Limit

end LandauDamping
