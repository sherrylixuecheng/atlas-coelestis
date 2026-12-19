import LandauDamping.Limit.SourceApproximation.PhysicalEnvelopes
import LandauDamping.Limit.GlobalData.ModulusSameExponent
import LandauDamping.Limit.RegularizerError.Combined
import LandauDamping.Physical.SourceGaussianClass

/-! # All-order carrier for Gaussian source approximation -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d m : ℕ} {lam s : ℝ}

/-- The physical Gaussian cutoff, transported to the canonical position carrier. -/
def sourceApproxPhysicalCutoff (eps : ℝ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    X d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => IndepMV.sourceGaussianCutoff (eps ^ 2) u (fun i => x i) v

/-- The physical cutoff's coefficient moments with the finite spatial-mode cutoff. -/
def sourceApproxCutoffFamily (eps : ℝ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  fun alpha k eta => (Pieps eps k : ℂ) *
    physCompetitorFamily (sourceApproxPhysicalCutoff eps u) alpha k eta

/-- The final all-order approximation carrier: coherent moment smoothing after both physical
Gaussian cutoff and finite spatial-mode cutoff. -/
def sourceApproxCarrier (eps : ℝ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  sepsMoment eps (sourceApproxCutoffFamily eps u)

private theorem isVelocityMomentFamily_sourceApproxCutoffFamily (eps : ℝ)
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysSchwartz (sourceApproxPhysicalCutoff eps u)) :
    IsVelocityMomentFamily (sourceApproxCutoffFamily eps u) := by
  intro alpha k
  have hvel := isVelocityMomentFamily_physCompetitorFamily hu alpha k
  have hsm := contDiff_infty_physCompetitorFamily_fibre hu k
  change CoordSobolev.iteratedCoordDerivX alpha
      (fun z : X d => (Pieps eps k : ℂ) *
        physCompetitorFamily (sourceApproxPhysicalCutoff eps u) 0 k (xToEuclidean z)) = _
  rw [iteratedCoordDerivX_complex_const_mul alpha (Pieps eps k : ℂ) hsm, hvel]
  funext z
  unfold sourceApproxCutoffFamily
  ring

private theorem contDiff_sourceApproxCutoffFamily_zero (eps : ℝ)
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysSchwartz (sourceApproxPhysicalCutoff eps u)) (k : LatticeVec d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X d => sourceApproxCutoffFamily eps u 0 k (xToEuclidean z)) := by
  exact (contDiff_const.mul (contDiff_infty_physCompetitorFamily_fibre hu k))

private theorem envBound_sourceApproxCutoffFamily {eps q C : ℝ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ} {alpha : Fin d → ℕ}
    (h : EnvBound q C (physCompetitorFamily (sourceApproxPhysicalCutoff eps u) alpha)) :
    EnvBound q C (sourceApproxCutoffFamily eps u alpha) := by
  intro k eta
  rw [sourceApproxCutoffFamily, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Pieps_nonneg eps k)]
  calc
    mixedBracket k eta ^ q * (Pieps eps k *
        ‖physCompetitorFamily (sourceApproxPhysicalCutoff eps u) alpha k eta‖)
        = Pieps eps k * (mixedBracket k eta ^ q *
          ‖physCompetitorFamily (sourceApproxPhysicalCutoff eps u) alpha k eta‖) := by ring
    _ ≤ Pieps eps k * C := mul_le_mul_of_nonneg_left (h k eta) (Pieps_nonneg eps k)
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (Pieps_le_one eps k) h.nonneg
    _ = C := one_mul C

/-- A positive Gaussian cutoff followed by spatial cutoff and coherent moment smoothing supplies
all qualitative datum fields needed by `MomentData` and `GevData`. The retained quantitative norm
budget is deliberately independent of this construction. -/
theorem sourceApproxCarrier_qualitative
    (P : LDParameters d) {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : IndepMV.SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    {eps : ℝ} (heps : 0 < eps) :
    IsVelocityMomentFamily (sourceApproxCarrier eps u) ∧
    (∀ k : LatticeVec d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X d => sourceApproxCarrier eps u 0 k (xToEuclidean z))) ∧
    (∃ Sin : ℕ → ℝ, Monotone Sin ∧ ∀ alpha : Fin d → ℕ,
      EnvBound ((d : ℝ) + 2) (Sin (∑ i, alpha i)) (sourceApproxCarrier eps u alpha)) ∧
    (∃ Gin : ℝ, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound P.lam1 P.s Gin (sourceApproxCarrier eps u alpha)) := by
  classical
  have htau : 0 < eps ^ 2 := sq_pos_of_pos heps
  have hu : MemPhysSchwartz (sourceApproxPhysicalCutoff eps u) := by
    change MemPhysSchwartz (fun x : X d =>
      IndepMV.sourceGaussianCutoff (eps ^ 2) u (fun i => x i))
    exact D.memPhysSchwartz_sourceGaussianCutoff hlam hs htau
  have hper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi (fun x : X d => sourceApproxPhysicalCutoff eps u x v) := by
    intro v n x
    let e : Fin d → X d := fun i j => if j = i then 2 * Real.pi else 0
    have hi (i : Fin d) : Function.Periodic
        (fun y : X d => sourceApproxPhysicalCutoff eps u y v) (e i) := by
      intro y
      have hp := D.periodic_sourceGaussianCutoff (eps ^ 2) i (fun j => y j) v
      change sourceApproxPhysicalCutoff eps u (y + e i) v = sourceApproxPhysicalCutoff eps u y v
      rw [show y + e i = Function.update y i (y i + 2 * Real.pi) by
        funext j
        by_cases hji : j = i
        · subst j
          simp [e]
        · simp [e, hji]]
      exact hp
    have hsum : Function.Periodic
        (fun y : X d => sourceApproxPhysicalCutoff eps u y v)
        (∑ i, (n i) • e i) := by
      classical
      have hall : ∀ t : Finset (Fin d), Function.Periodic
          (fun y : X d => sourceApproxPhysicalCutoff eps u y v)
          (∑ i ∈ t, (n i) • e i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro y; simp
        | @insert i t hit ih =>
            rw [Finset.sum_insert hit]
            exact (hi i).zsmul (n i) |>.add_period ih
      simpa using hall Finset.univ
    have hshift : (∑ i, (n i) • e i) = twoPiShift n := by
      ext j
      simp [e, twoPiShift]
      ring
    rw [← hshift]
    exact hsum x
  obtain ⟨S, hSmono, hS⟩ := exists_monotone_envBound_physCompetitorFamily hu hper
  let Sb : (Fin d → ℕ) → ℝ := fun beta => S (∑ i, beta i)
  have hb : ∀ beta, EnvBound ((d : ℝ) + 2) (Sb beta)
      (sourceApproxCutoffFamily eps u beta) :=
    fun beta => envBound_sourceApproxCutoffFamily (hS beta)
  have hb0 : ∀ beta, EnvBound 0 (Sb beta) (sourceApproxCutoffFamily eps u beta) := by
    intro beta k eta
    simpa using (hb beta).norm_le (by positivity) k eta
  have hvelB := isVelocityMomentFamily_sourceApproxCutoffFamily eps hu
  have hsmB := contDiff_sourceApproxCutoffFamily_zero eps hu
  refine ⟨isVelocityMomentFamily_sepsMoment eps hvelB hsmB, ?_, ?_, ?_⟩
  · intro k
    rw [sourceApproxCarrier, sepsMoment_zero]
    exact (CoordSobolev.contDiff_comp_toEuclid (contDiff_ofReal_sepsSymbol eps k)).mul (hsmB k)
  · let T : ℕ → ℝ := fun N => ∑ alpha ∈ multiIndexLeDeg d N, sepsMomentEnv d alpha Sb
    have hTmono : Monotone T := by
      intro N M hNM
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun alpha halpha => mem_multiIndexLeDeg.mpr
          ((mem_multiIndexLeDeg.mp halpha).trans hNM))
        (fun alpha _ _ => sepsMomentEnv_nonneg d alpha fun beta => (hb beta).nonneg)
    refine ⟨T, hTmono, fun alpha => ?_⟩
    refine (envBound_sepsMoment heps hb alpha).mono ?_
    exact Finset.single_le_sum
      (fun beta _ => sepsMomentEnv_nonneg d beta fun gamma => (hb gamma).nonneg)
      (by simp [mem_multiIndexLeDeg])
  · let G : (Fin d → ℕ) → ℝ := fun alpha =>
      Classical.choose (gevBoundEveryRadius_sepsMoment P heps hb0 alpha P.lam1 (zero_le_lam1 P))
    have hG : ∀ alpha, GevBound P.lam1 P.s (G alpha) (sourceApproxCarrier eps u alpha) := by
      intro alpha
      exact Classical.choose_spec
        (gevBoundEveryRadius_sepsMoment P heps hb0 alpha P.lam1 (zero_le_lam1 P))
    refine ⟨∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), G alpha, fun alpha halpha => ?_⟩
    refine (hG alpha).mono ?_
    exact Finset.single_le_sum (fun beta _ => (hG beta).nonneg) halpha

end
end LandauDamping.Limit
