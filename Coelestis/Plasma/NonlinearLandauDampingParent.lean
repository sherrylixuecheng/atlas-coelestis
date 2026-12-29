import LandauDamping.Book.PublicAssembly.IndependentTheorem
import LandauDamping.Book.IndependentComparator
import LandauDamping.Limit.Existence.Gevrey.Gain

/-!
# Forward nonlinear Landau damping on the torus (PL-16)

For small real analytic Schwartz backgrounds and small smooth real periodic zero-mass
perturbations with the specified finite Gevrey moments, a single global classical Vlasov
solution obeys quantitative electric-field damping and free-frame scattering. The
interaction is conjugate symmetric, with zero mean and inverse-square Fourier decay.
The statement uses the finite moment and competitor orders of Bedrossian's independent
theorem (arXiv:2609.16801), and ordered radii with `1/3 < s < 1`.

Bedrossian's construction supplies the solution and the weighted estimates. The
physical-space field estimate follows by separating the time and frequency factors on
nonzero lattice modes and summing the resulting stretched-exponential majorant.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open LandauDamping.IndepMV MeasureTheory
open scoped ContDiff

/-- The electric field appearing in the periodic Vlasov equation, one component at a time. -/
noncomputable def landauElectricField {d : ℕ} (E : (Fin d → ℤ) → Fin d → ℂ)
    (x : Fin d → ℝ) (j : Fin d) : ℂ :=
  ∑' k : Fin d → ℤ, E k j * posChar k x

/-- The independent theorem's conclusions, with a uniform physical-space damping bound
for the very same electric field that drives the classical solution. -/
def NonlinearLandauDampingConclusion (d : ℕ) (W : (Fin d → ℤ) → ℂ) (s lam1 lam2 : ℝ)
    (m K L : ℕ) (C Cfield eps : ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (rhoHat : ℝ → (Fin d → ℤ) → ℂ) (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ)
    (ginf : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ghat : ℝ → (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ginfhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ),
    (∀ T : ℝ, 0 < T → IsPhysicalCompetitor W T K L
      (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v) F rhoHat Ehat) ∧
    (∀ x v, F 0 x v = f0 v + hin x v) ∧
    (∀ (T : ℝ), 0 < T →
      ∀ (F' : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
        (rhoHat' : ℝ → (Fin d → ℤ) → ℂ) (Ehat' : ℝ → (Fin d → ℤ) → Fin d → ℂ),
        IsPhysicalCompetitor W T K L
          (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v) F' rhoHat' Ehat' →
        (∀ x v, F' 0 x v = f0 v + hin x v) →
        ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x v, F' t x v = F t x v) ∧
    ContDiff ℝ ∞ (Function.uncurry ginf) ∧
    (∀ t : ℝ, 0 ≤ t → IsMomentSynthesisOn (m - 1) (ghat t)
      (transportProfile F f0 t)) ∧
    IsMomentSynthesisOn (m - 1) ginfhat ginf ∧
    (∀ t : ℝ, 0 ≤ t → ∀ alpha ∈ multiIdx d (m - 1),
      FiniteGevreyCoeff lam2 s (ghat t alpha)) ∧
    (∀ alpha ∈ multiIdx d (m - 1), FiniteGevreyCoeff lam2 s (ginfhat alpha)) ∧
    (∀ t : ℝ, 0 ≤ t → Summable (fun k : Fin d → ℤ =>
      ∑ j : Fin d, (gevWeight lam2 s k (t • freqVec k) * ‖Ehat t k j‖) ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t → fieldGevNormVec lam2 s t (Ehat t) ≤ C * eps) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∑ alpha ∈ multiIdx d (m - 1),
        gevMixedNorm lam2 s (fun k eta => ghat t alpha k eta - ginfhat alpha k eta)) ≤
      C * eps * Real.exp (-((lam1 - lam2) / 10) * timeBracket t ^ s)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : Fin d → ℝ, ∀ j : Fin d,
      ‖landauElectricField (Ehat t) x j‖ ≤ Cfield * eps * Real.exp (-(lam2 * timeBracket t ^ s))

private theorem timeBracket_rpow_add_freqNorm_rpow_le {d : ℕ} (t : ℝ) {s : ℝ}
    (hs : 0 < s) {k : Fin d → ℤ} (hk : k ≠ 0) :
    timeBracket t ^ s + freqNorm k ^ s - 1 ≤ bracket k (t • freqVec k) ^ s := by
  have hkOne : 1 ≤ freqNorm k := by
    rw [LandauDamping.IndepMV.freqNorm_eq_latticeNorm]
    exact CylinderFourier.one_le_latticeNorm hk
  have htime := one_le_timeBracket t
  have hbr : timeBracket t * freqNorm k ≤ bracket k (t • freqVec k) := by
    have htSq : timeBracket t ^ 2 = 1 + t ^ 2 := by
      unfold timeBracket
      exact Real.sq_sqrt (by positivity)
    have hkSq : freqNorm k ^ 2 = freqSq k := Real.sq_sqrt (freqSq_nonneg k)
    have hbrSq : bracket k (t • freqVec k) ^ 2 = 1 + freqSq k + t ^ 2 * freqSq k := by
      rw [bracket_sq, norm_smul_freqVec_sq]
    have hsq : (timeBracket t * freqNorm k) ^ 2 ≤ bracket k (t • freqVec k) ^ 2 := by
      rw [mul_pow, htSq, hkSq, hbrSq]
      linarith
    exact (sq_le_sq₀ (by positivity) (bracket_pos _ _).le).mp hsq
  have hge := Real.rpow_le_rpow (by positivity : 0 ≤ timeBracket t * freqNorm k) hbr hs.le
  rw [Real.mul_rpow (by positivity : 0 ≤ timeBracket t) (freqNorm_nonneg k)] at hge
  have htOne : 1 ≤ timeBracket t ^ s := Real.one_le_rpow htime hs.le
  have hkPowOne : 1 ≤ freqNorm k ^ s := Real.one_le_rpow hkOne hs.le
  nlinarith [mul_nonneg (sub_nonneg.mpr htOne) (sub_nonneg.mpr hkPowOne)]

/-- A zero-mean field satisfying the characteristic-line Gevrey square bound
decays uniformly in position at the full temporal exponent. -/
theorem landauField_le_characteristicGevrey {d : ℕ} {lam s t M : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    {E : (Fin d → ℤ) → Fin d → ℂ} (hzero : ∀ j, E 0 j = 0)
    (hweighted : Summable fun k : Fin d → ℤ =>
      ∑ j : Fin d, (gevWeight lam s k (t • freqVec k) * ‖E k j‖) ^ 2)
    (hbound : fieldGevNormVec lam s t E ≤ M) (x : Fin d → ℝ) (j : Fin d) :
    ‖landauElectricField E x j‖ ≤
      ((∑' k : Fin d → ℤ, Real.exp (-(lam * freqNorm k ^ s))) * Real.exp lam) *
        M * Real.exp (-(lam * timeBracket t ^ s)) := by
  let weight (k : Fin d → ℤ) : ℝ := gevWeight lam s k (t • freqVec k)
  let tail (k : Fin d → ℤ) : ℝ := Real.exp (-(lam * freqNorm k ^ s))
  let factor : ℝ := M * Real.exp lam * Real.exp (-(lam * timeBracket t ^ s))
  have hM : 0 ≤ M := (fieldGevNormVec_nonneg _ _ _ _).trans hbound
  have htail : Summable tail := by
    simpa only [tail, LandauDamping.IndepMV.freqNorm_eq_latticeNorm] using
      LandauDamping.Limit.summable_exp_neg_latticeNorm_rpow (d := d) hlam hs
  have hterm (k : Fin d → ℤ) : ‖E k j * posChar k x‖ ≤ factor * tail k := by
    rw [norm_mul, norm_posChar, mul_one]
    by_cases hk : k = 0
    · simp only [hk, hzero, norm_zero]
      dsimp [factor, tail]
      positivity
    have htermSq : (weight k * ‖E k j‖) ^ 2 ≤
        ∑' l : Fin d → ℤ, ∑ i : Fin d, (weight l * ‖E l i‖) ^ 2 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (weight k * ‖E k i‖))
        (Finset.mem_univ j)).trans
        (hweighted.le_tsum k (fun l _ => Finset.sum_nonneg fun i _ => sq_nonneg _))
    have htermW : weight k * ‖E k j‖ ≤ M :=
      (Real.le_sqrt_of_sq_le htermSq).trans hbound
    have hinv : ‖E k j‖ ≤ M * Real.exp (-(lam * bracket k (t • freqVec k) ^ s)) := by
      have hw : 0 < weight k := gevWeight_pos _ _ _ _
      have hdiv := (le_div_iff₀ hw).2 (by simpa only [mul_comm] using htermW)
      simpa only [div_eq_mul_inv, weight, gevWeight, ← Real.exp_neg] using hdiv
    have hexp : Real.exp (-(lam * bracket k (t • freqVec k) ^ s)) ≤
        Real.exp (lam - lam * timeBracket t ^ s - lam * freqNorm k ^ s) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (timeBracket_rpow_add_freqNorm_rpow_le t hs hk) hlam.le
      linarith
    calc
      ‖E k j‖ ≤ M * Real.exp (-(lam * bracket k (t • freqVec k) ^ s)) := hinv
      _ ≤ M * Real.exp (lam - lam * timeBracket t ^ s - lam * freqNorm k ^ s) :=
        mul_le_mul_of_nonneg_left hexp hM
      _ = factor * tail k := by
        rw [Real.exp_sub, Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv,
          ← Real.exp_neg, ← Real.exp_neg]
        dsimp only [factor, tail]
        ring
  have hmajorant := htail.mul_left factor
  have habs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm hmajorant
  calc
    ‖landauElectricField E x j‖ ≤ ∑' k : Fin d → ℤ, ‖E k j * posChar k x‖ :=
      norm_tsum_le_tsum_norm habs
    _ ≤ ∑' k : Fin d → ℤ, factor * tail k := habs.tsum_le_tsum hterm hmajorant
    _ = _ := by rw [tsum_mul_left]; dsimp only [factor, tail]; ring

/-- Forward nonlinear Landau damping with both the weighted Fourier field bound and
uniform componentwise stretched-exponential damping in physical space. -/
theorem nonlinearLandauDamping_on_torus
    (d : ℕ) (C_W s lam0 lam1 lam2 : ℝ) (M0 m : ℕ)
    (hd : 1 ≤ d) (hCW : 0 < C_W) (hsLower : 1 / 3 < s) (hsUpper : s < 1)
    (hlam2 : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hm : max (3 * (d / 2) + 7) (2 * d + 4 + d / 2 + 2) ≤ m)
    (hmM0 : m ≤ M0) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ B : ℝ, 0 ≤ B → B ≤ delta0 →
        ∃ epsStar C Cfield : ℝ, 0 < epsStar ∧ 0 < C ∧ 0 < Cfield ∧
          ∀ K L : ℕ, 5 * d + 6 ≤ K → 2 * d + 4 ≤ L → L + d / 2 + 2 ≤ m →
          ∀ W : (Fin d → ℤ) → ℂ,
            W 0 = 0 → (∀ k, W (-k) = star (W k)) →
            (∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * freqNorm k ^ (-2 : ℝ)) →
            ∀ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
              (f0hat : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
              (∀ v, star (f0 v) = f0 v) →
              IsVelMomentSynthesisOn M0 f0hat f0 →
              (∀ alpha ∈ multiIdx d M0, FiniteAnalyticCoeff lam0 (f0hat alpha)) →
              (∑ alpha ∈ multiIdx d M0, analyticVelNorm lam0 (f0hat alpha)) ≤ B →
              ∀ (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
                (hinhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
                (D : SourceDatum m lam1 s hin hinhat),
                sourceDatumSize D ≤ epsStar → HasZeroTotalMass hin →
                NonlinearLandauDampingConclusion d W s lam1 lam2 m K L
                  C Cfield (sourceDatumSize D) f0 hin := by
  obtain ⟨delta0, hdelta0, hconstants⟩ :=
    LandauDamping.Limit.thm_MV_public_implies_independent d C_W s lam0 lam1 lam2 M0 m
      hd hCW hsLower hsUpper hlam2 hlam21 hlam10 hm hmM0
  let S : ℝ := ∑' k : Fin d → ℤ, Real.exp (-(lam2 * freqNorm k ^ s))
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hs : 0 < s := by linarith
  refine ⟨delta0, hdelta0, fun B hB hBsmall => ?_⟩
  obtain ⟨epsStar, C, hepsStar, hC, hsolution⟩ := hconstants B hB hBsmall
  refine ⟨epsStar, C, (S * Real.exp lam2 + 1) * C, hepsStar, hC, by positivity, ?_⟩
  intro K L hK hL hbudget W hW0 hWconj hW f0 f0hat hf0real hsynth hfinite hsum
    hin hinhat D hsize hzero
  obtain ⟨F, rhoHat, Ehat, ginf, ghat, ginfhat, hphysical, htrace, hunique, hginf,
    hghat, hginfhat, hgfinite, hginffinite, hweighted, hfield, hscatter⟩ :=
    hsolution K L hK hL hbudget W hW0 hWconj hW f0 f0hat hf0real hsynth hfinite hsum
      hin hinhat D hsize hzero
  refine ⟨F, rhoHat, Ehat, ginf, ghat, ginfhat, hphysical, htrace, hunique, hginf,
    hghat, hginfhat, hgfinite, hginffinite, hweighted, hfield, hscatter, ?_⟩
  intro t ht x j
  obtain ⟨_, _, _, _, _, _, _, _, _, hcoeff, _, _⟩ := hphysical 1 zero_lt_one
  have hEzero (i : Fin d) : Ehat t 0 i = 0 := by rw [hcoeff]; simp
  refine (landauField_le_characteristicGevrey hlam2 hs hEzero (hweighted t ht) (hfield t ht) x j).trans ?_
  have hD := sourceDatumSize_nonneg D
  change S * Real.exp lam2 * (C * sourceDatumSize D) * _ ≤ _
  rw [← mul_assoc (S * Real.exp lam2) C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      hC.le) hD) (Real.exp_pos _).le

end Coelestis.Plasma
