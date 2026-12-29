import Coelestis.Elasticity.EshelbyEllipsoidKelvinCartesianWeakEquilibrium
import Coelestis.Elasticity.EshelbyEllipsoidWeakCoordinateDerivative
import Coelestis.Elasticity.EshelbyEllipsoidKelvinContinuity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# EA-14 · Weak Lamé stress balance for the physical Kelvin volume field

Given the classical phase gradients on the test support, a coordinate
integration by parts converts the actual Kelvin field's weak second-order
Navier identity to the weak tensor-stress identity. Continuity of the
actual displacement across the ellipsoid removes the interface-supported
term in the first derivative. Symmetry of the test's second derivatives
gives the two symmetric strain terms. The right side is the exact uniform
eigenstress in Eshelby's equal-modulus inclusion (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ

private noncomputable def dTest (φ : X → ℝ) (j : Fin 3) (x : X) : ℝ :=
  fderiv ℝ φ x (Pi.single j 1)

private theorem dTest_twice_comm {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin 3) (x : X) : dTest (dTest φ i) j x = dTest (dTest φ j) i x := by
  let b (k : Fin 3) : X := Pi.single k 1
  have hF : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  have hD (l k : Fin 3) :
      dTest (dTest φ l) k x = fderiv ℝ (fderiv ℝ φ) x (b k) (b l) := by
    unfold dTest
    rw [fderiv_clm_apply hF (differentiableAt_const (b l))]
    simp [b]
  rw [hD, hD]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (b j) (b i)

/-- For the actual Kelvin field, classical phase gradients on the test support give the weak Lamé stress pairing. -/
theorem eshelby_ellipsoid_kelvin_weak_stress_pairing (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (G : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hG : ∀ r j k : Fin 3, Integrable (fun x => G r j x * fderiv ℝ φ x (Pi.single k 1)))
    (hDer : ∀ (r j : Fin 3) (q : Fin 2 → ℝ) (t : ℝ),
      (j.insertNth t q : Fin 3 → ℝ) ∈ tsupport φ → eshelbyConfocalLevel a (j.insertNth t q) 0 ≠ 1 →
      HasDerivAt (fun s => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E
        (toLp 2 (j.insertNth s q : Fin 3 → ℝ)) r) (G r j (j.insertNth t q)) t) :
    (∑ j : Fin 3, ∫ x,
      (lam * (if i = j then 1 else 0) * (∑ k : Fin 3, G k k x) + μ * (G i j x + G j i x)) *
        fderiv ℝ φ x (Pi.single j 1)) =
      ∑ j : Fin 3, eshelbyIsotropicEigenstress lam μ E i j *
        ∫ y in {y | eshelbyConfocalLevel a y 0 ≤ 1}, fderiv ℝ φ y (Pi.single j 1) := by
  let u (r : Fin 3) (x : X) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) r
  let U : Set X := {y | eshelbyConfocalLevel a y 0 ≤ 1}
  let J (r j k : Fin 3) : ℝ := ∫ x, G r j x * dTest φ k x
  have hu (r : Fin 3) : Continuous (u r) :=
    (continuous_apply r).comp
      ((eshelby_ellipsoid_kelvin_volume_continuous a ha lam μ ν hμ hν hLam hLong E).comp
        (PiLp.continuous_toLp 2 _))
  have hφD (k : Fin 3) : ContDiff ℝ 1 (dTest φ k) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hφDc (k : Fin 3) : HasCompactSupport (dTest φ k) :=
    HasCompactSupport.fderiv_apply ℝ hφc _
  have hPair (r j k : Fin 3) : (∫ x, dTest (dTest φ k) j x * u r x) = -J r j k := by
    have hComp : tsupport (dTest φ k) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
    have h := eshelby_ellipsoid_piecewise_weak_coordinate_derivative a ha j (u r) (G r j) (dTest φ k)
      (hu r) (hφD k) (hφDc k) (hG r j k)
      (fun q t hs ht => hDer r j q t (hComp hs) ht)
    calc
      _ = ∫ x : X, u r x * dTest (dTest φ k) j x :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      _ = -J r j k := h
  have hMix (r : Fin 3) : J r r i = J r i r := by
    rw [← neg_inj, ← hPair r r i, ← hPair r i r]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (fun z => z * u r x) (dTest_twice_comm hφ i r x))
  have hW := eshelby_ellipsoid_kelvin_weak_equilibrium_cartesian a ha lam μ ν hμ hν hLam E i φ hφ hφc
  change μ * (∑ j, ∫ x, dTest (dTest φ j) j x * u i x) +
    (lam + μ) * (∑ j, ∫ x, dTest (dTest φ i) j x * u j x) =
      -∑ j : Fin 3, eshelbyIsotropicEigenstress lam μ E i j * ∫ y in U, dTest φ j y at hW
  simp_rw [hPair, Finset.sum_neg_distrib] at hW
  have hBal :
      μ * (∑ j, J i j j) + (lam + μ) * (∑ j, J j j i) =
        ∑ j : Fin 3, eshelbyIsotropicEigenstress lam μ E i j * ∫ y in U, dTest φ j y := by
    linear_combination -hW
  change (∑ j : Fin 3, ∫ x,
    (lam * (if i = j then 1 else 0) * (∑ k, G k k x) + μ * (G i j x + G j i x)) * dTest φ j x) =
      ∑ j : Fin 3, eshelbyIsotropicEigenstress lam μ E i j * ∫ y in U, dTest φ j y
  have hTrace (j : Fin 3) : Integrable (fun x => ∑ k, G k k x * dTest φ j x) :=
    integrable_finsetSum Finset.univ (fun k _ => hG k k j)
  have hStress (j : Fin 3) :
      (∫ x, (lam * (if i = j then 1 else 0) * (∑ k, G k k x) + μ * (G i j x + G j i x)) * dTest φ j x) =
        (lam * (if i = j then 1 else 0)) * (∑ k, J k k j) + μ * J i j j + μ * J j i j := by
    have hEq (x : X) :
        (lam * (if i = j then 1 else 0) * (∑ k, G k k x) + μ * (G i j x + G j i x)) * dTest φ j x =
          (lam * (if i = j then 1 else 0)) * (∑ k, G k k x * dTest φ j x) +
            μ * (G i j x * dTest φ j x) + μ * (G j i x * dTest φ j x) := by
      rw [← Finset.sum_mul]
      ring
    let A (x : X) := (lam * (if i = j then 1 else 0)) * (∑ k, G k k x * dTest φ j x)
    let B (x : X) := μ * (G i j x * dTest φ j x)
    let C (x : X) := μ * (G j i x * dTest φ j x)
    have hA : Integrable A := (hTrace j).const_mul _
    have hB : Integrable B := (hG i j j).const_mul μ
    have hC : Integrable C := (hG j i j).const_mul μ
    calc
      _ = ∫ x, (A + B + C) x := integral_congr_ae (Eventually.of_forall hEq)
      _ = (∫ x, A x) + (∫ x, B x) + (∫ x, C x) :=
        (integral_add (hA.add hB) hC).trans
          (congrArg (fun t => t + ∫ x, C x) (integral_add hA hB))
      _ = _ := by
        unfold A B C
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
        have hInt (k : Fin 3) : Integrable (fun z => G k k z * dTest φ j z) := hG k k j
        rw [integral_finsetSum Finset.univ (fun k _ => hInt k)] <;> rfl
  simp_rw [hStress, ← hMix]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hIso : (∑ j : Fin 3, (lam * (if i = j then 1 else 0)) * (∑ k, J k k j)) =
      lam * (∑ k, J k k i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hIso]
  linear_combination hBal

end Coelestis.Elasticity
