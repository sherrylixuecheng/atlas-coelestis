import Coelestis.Plasma.NonlinearLandauDampingParent
import Coelestis.Plasma.LandauLowerMomentAssembly
import Coelestis.Plasma.LandauLowOrderUniqueness

/-!
# PL-16 · Forward nonlinear Landau damping at the printed orders

For real small analytic Schwartz equilibria and small smooth real periodic zero-mass
Gevrey perturbations, a single global classical solution exists and is unique among the
stated physical competitors. The interaction has zero Fourier mode, conjugate symmetry
and inverse-square decay. The Gevrey exponent lies between one third and one and all three
radii are positive and ordered.

The moment and Sobolev orders follow Bedrossian's Theorem 2.2 (arXiv:2609.16801).
The source construction supplies the quantitative Fourier field and scattering bounds.
The physical-space bound uses the same field and supplies the uniform bound needed
to compare two solutions from the same datum on any finite forward interval.
Catalogue id: PL-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open LandauDamping.IndepMV MeasureTheory
open scoped ContDiff BigOperators

/-- Forward nonlinear Landau damping with same-data uniqueness and uniform
physical-space field damping at the printed moment and competitor orders. -/
theorem nonlinearLandauDamping_on_torus_lowOrder
    (d : ℕ) (C_W s lam0 lam1 lam2 : ℝ) (M0 m : ℕ)
    (hd : 1 ≤ d) (hCW : 0 < C_W) (hsLower : 1 / 3 < s) (hsUpper : s < 1)
    (hlam2 : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hm : 3 * (d / 2) + 7 ≤ m)
    (hmM0 : m ≤ M0) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ B : ℝ, 0 ≤ B → B ≤ delta0 →
        ∃ epsStar C Cfield : ℝ, 0 < epsStar ∧ 0 < C ∧ 0 < Cfield ∧
          ∀ K L : ℕ, d / 2 + 2 ≤ K → d / 2 + 1 ≤ L → L + d / 2 + 2 ≤ m →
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
    landau_lower_moment_exists d C_W s lam0 lam1 lam2 M0 m hd hCW hsLower hsUpper
      hlam2 hlam21 hlam10 hm hmM0
  let S : ℝ := ∑' k : Fin d → ℤ, Real.exp (-(lam2 * freqNorm k ^ s))
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hs : 0 < s := by linarith
  refine ⟨delta0, hdelta0, fun B hB hBsmall => ?_⟩
  obtain ⟨epsStar, C, hepsStar, hC, hsolution⟩ := hconstants B hB hBsmall
  let Cfield := (S * Real.exp lam2 + 1) * C
  have hCfield : 0 < Cfield := by positivity
  refine ⟨epsStar, C, Cfield, hepsStar, hC, hCfield, ?_⟩
  intro K L hK hL hbudget W hW0 hWconj hW f0 f0hat hf0real hsynth hfinite hsum
    hin hinhat D hsize hzero
  obtain ⟨F, rhoHat, Ehat, ginf, ghat, ginfhat, hphysical, htrace, hginf,
    hghat, hginfhat, hgfinite, hginffinite, hweighted, hfield, hscatter⟩ :=
    hsolution K L hK hL hbudget W hW0 hWconj hW f0 f0hat hf0real hsynth hfinite hsum
      hin hinhat D hsize hzero
  have hD := sourceDatumSize_nonneg D
  have hphysicalField (t : ℝ) (ht : 0 ≤ t) (x : Fin d → ℝ) (j : Fin d) :
      ‖landauElectricField (Ehat t) x j‖ ≤
        Cfield * sourceDatumSize D * Real.exp (-(lam2 * timeBracket t ^ s)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hcoeff, _, _⟩ := hphysical 1 zero_lt_one
    have hEzero (i : Fin d) : Ehat t 0 i = 0 := by rw [hcoeff]; simp
    refine (landauField_le_characteristicGevrey hlam2 hs hEzero (hweighted t ht)
      (hfield t ht) x j).trans ?_
    change S * Real.exp lam2 * (C * sourceDatumSize D) * _ ≤
      (S * Real.exp lam2 + 1) * C * sourceDatumSize D * _
    rw [← mul_assoc (S * Real.exp lam2) C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hC.le) hD) (Real.exp_pos _).le
  refine ⟨F, rhoHat, Ehat, ginf, ghat, ginfhat, hphysical, htrace, ?_, hginf,
    hghat, hginfhat, hgfinite, hginffinite, hweighted, hfield, hscatter, hphysicalField⟩
  intro T hT G sigmaHat Fhat hG hG0 t ht x v
  have hInit : F 0 = G 0 := by
    funext y w
    exact (htrace y w).trans (hG0 y w).symm
  have hReference : ∃ M : ℝ, 0 ≤ M ∧ ∀ tau ∈ Set.Icc (0 : ℝ) T,
      ∀ y j, ‖landauElectricField (Ehat tau) y j‖ ≤ M := by
    have hM : 0 ≤ Cfield * sourceDatumSize D := mul_nonneg hCfield.le hD
    refine ⟨_, hM, fun tau htau y j => (hphysicalField tau htau.1 y j).trans ?_⟩
    have hExp : Real.exp (-(lam2 * timeBracket tau ^ s)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (mul_nonneg hlam2.le
        (Real.rpow_nonneg (zero_le_one.trans (one_le_timeBracket tau)) _))
    exact mul_le_of_le_one_right hM hExp
  have hCompare := landauPhysicalUniqueness_lowOrder hK hL hT.le hCW.le hW
    (hphysical T hT) hG hReference hInit
  have hEq := (hCompare t ⟨ht.1, ht.2.le⟩).1
  exact congrFun (congrFun hEq.symm x) v

end Coelestis.Plasma
