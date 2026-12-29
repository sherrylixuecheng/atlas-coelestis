import Coelestis.Elasticity.EshelbyEllipsoidKelvinWeakEquilibrium

/-!
# EA-14 · Weak equilibrium in Cartesian coordinates

Transport the tested Kelvin volume equation from Physlib's Euclidean
space to Cartesian coordinates, preserving volume, the ellipsoid region
and each coordinate derivative. The resulting test formulation is the
entry point for coordinate-line integration by parts and local traction
tests for Eshelby's ellipsoid (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Set WithLp
open scoped ContDiff SchwartzMap Space

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private abbrev X₃ := Space 3

private noncomputable abbrev e : X₃ ≃L[ℝ] X :=
  (Space.basis (d := 3)).repr.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ))

private theorem basis_cartesian (i : Fin 3) : e (Space.basis i) = Pi.single i 1 := by
  funext l
  change (Space.basis.repr (Space.basis i : Space 3)) l = _
  simp only [Space.basis_repr_apply, Space.basis_apply, Pi.single_apply]
  by_cases h : i = l
  · simp [h]
  · simp [h, Ne.symm h]

private theorem derivative_cartesian (φ : X → ℝ) (i : Fin 3) :
    Space.deriv i (φ ∘ e) = (fun y => fderiv ℝ φ y (Pi.single i 1)) ∘ e := by
  funext x
  unfold Space.deriv
  rw [e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (e x) (e (Space.basis i)) = fderiv ℝ φ (e x) (Pi.single i 1)
  rw [basis_cartesian]

private theorem e_measure_preserving :
    MeasurePreserving e (volume : Measure X₃) (volume : Measure X) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp (Space.basis (d := 3)).measurePreserving_repr

private theorem integral_cartesian (f : X → ℝ) :
    (∫ x : X₃, f (e x)) = ∫ y : X, f y :=
  e_measure_preserving.integral_comp e.toHomeomorph.measurableEmbedding f

set_option maxHeartbeats 700000 in
/-- The actual Kelvin volume field obeys weak Lamé equilibrium against compactly supported Cartesian tests. -/
theorem eshelby_ellipsoid_kelvin_weak_equilibrium_cartesian (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    μ * (∑ j : Fin 3, ∫ x : Fin 3 → ℝ,
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) i) +
    (lam + μ) * (∑ j : Fin 3, ∫ x : Fin 3 → ℝ,
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x (Pi.single j 1) *
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) j) =
      -∑ k : Fin 3, eshelbyIsotropicEigenstress lam μ E i k *
        ∫ y in {y | eshelbyConfocalLevel a y 0 ≤ 1}, fderiv ℝ φ y (Pi.single k 1) := by
  let φE := φ ∘ e
  have hφE : ContDiff ℝ ∞ φE := hφ.comp e.contDiff
  have hφEc : HasCompactSupport φE := hφc.comp_homeomorph e.toHomeomorph
  let η := hφEc.toSchwartzMap hφE
  have hη : (η : X₃ → ℝ) = φE := rfl
  have hηc : HasCompactSupport (η : X₃ → ℝ) := hφEc
  let B (j : Fin 3) (y : X) := fderiv ℝ φ y (Pi.single j 1)
  let C (i j : Fin 3) (y : X) := fderiv ℝ (B i) y (Pi.single j 1)
  let u (i : Fin 3) (y : X) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i
  have h1 (j : Fin 3) : Space.deriv j (η : X₃ → ℝ) = B j ∘ e := by
    rw [hη]
    exact derivative_cartesian φ j
  have h2 (i j : Fin 3) :
      Space.deriv j (Space.deriv i (η : X₃ → ℝ)) = C i j ∘ e := by
    rw [h1 i]
    exact derivative_cartesian (B i) j
  have hInt (i j k : Fin 3) :
      (∫ x : X₃, Space.deriv j (Space.deriv k (η : X₃ → ℝ)) x *
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (Space.basis.repr x) i) =
      ∫ y : X, C k j y * u i y := by
    rw [h2 k j]
    change (∫ x : X₃, (fun y => C k j y * u i y) (e x)) = _
    exact integral_cartesian (fun y => C k j y * u i y)
  have hSrc (k : Fin 3) :
      (∫ y in eshelbyEllipsoidRegion a, Space.deriv k (η : X₃ → ℝ) (Space.basis.repr.symm y)) =
      ∫ y in {y : X | eshelbyConfocalLevel a y 0 ≤ 1}, B k y := by
    rw [h1 k]
    change (∫ y in eshelbyEllipsoidRegion a, B k (ofLp y)) = _
    let m := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have h := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
      m.measurableEmbedding (fun y : Position => B k (ofLp y)) (eshelbyEllipsoidRegion a)
    exact h.symm
  have hEq := eshelby_ellipsoid_kelvin_weak_equilibrium a ha lam μ ν hμ hν hLam E i η hηc
  simp_rw [hInt, hSrc] at hEq
  exact hEq

end Coelestis.Elasticity
