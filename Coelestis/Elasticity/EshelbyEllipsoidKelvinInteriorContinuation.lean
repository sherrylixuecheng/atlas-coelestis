import Coelestis.Elasticity.EshelbyEllipsoidKelvinActualInterior
import Coelestis.Elasticity.EshelbyKelvinExteriorVolume

/-!
# EA-14 · Smooth continuation of the actual interior Kelvin displacement

Inside the positive-semiaxis ellipsoid, a quadratic polynomial gives the
Newtonian potential and a quartic polynomial gives the radius potential.
Applying the Kelvin scalar-potential formula to those polynomials
gives a global smooth function agreeing with the actual interior volume
displacement. Its germ is the interior branch for interface arguments.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory MvPolynomial Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

private abbrev X₃ := Fin 3 → ℝ
private noncomputable abbrev D := kelvinPartial

private theorem eval_smooth (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ∞ (fun y : X₃ => eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)

private theorem partial_smooth {f : X₃ → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (D f i) :=
  contDiffOn_univ.mp (eshelby_kelvin_partial_contDiffOn isOpen_univ hf.contDiffOn i)

/-- The actual interior Kelvin displacement has a global smooth continuation. -/
theorem eshelby_ellipsoid_kelvin_interior_continuation (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ ∞ g ∧
      ∀ y : Fin 3 → ℝ, eshelbyConfocalLevel a y 0 < 1 →
        g y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) := by
  let U : Set X₃ := {y | eshelbyConfocalLevel a y 0 < 1}
  have hU : IsOpen U := by
    apply isOpen_lt _ continuous_const
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _
  let Φ (y : X₃) := eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ (y : X₃) := eshelbyEllipsoidBiPotential a (toLp 2 y)
  let center := (1 / 4 : ℝ) * ∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s
  let F (y : X₃) := center - (1 / 2 : ℝ) * ∑ i, eshelbyEllipsoidShape a i * y i ^ 2
  obtain ⟨p, _, hp⟩ := eshelby_ellipsoid_bipotential_interior_quartic a ha
  let P (y : X₃) := eval y p
  have hP : ContDiff ℝ ∞ P := eval_smooth p
  have hF : ContDiff ℝ ∞ F := contDiff_const.sub (contDiff_const.mul
    (ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).pow 2)))
  have hΦ : EqOn F Φ U := by
    intro y hy
    have hCut := (eshelby_confocal_parameter_continuousAt_of_level_le_one a y ha
      (show eshelbyConfocalLevel a y 0 < 1 from hy).le).1
    have hVol := eshelby_ellipsoid_confocal_eq_newtonian_volume a ha (toLp 2 y)
    change F y = (4 * Real.pi)⁻¹ * ∫ z in eshelbyEllipsoidRegion a, 1 * ‖(toLp 2 y : Position) - z‖⁻¹
    simp only [one_mul]
    rw [← hVol]
    unfold eshelbyEllipsoidConfocalPotential
    rw [hCut]
    exact (eshelby_interior_confocal_quadratic a ha y).2.symm
  have hΨ : EqOn P Ψ U := fun y hy => (hp (toLp 2 y) hy).symm
  let C := (lam + μ) / (μ * (lam + 2 * μ))
  let b (i j : Fin 3) := μ⁻¹ * ((Pi.single j (1 : ℝ) : X₃) i)
  let W (i j : Fin 3) (y : X₃) := b i j * F y + C * D (D P i) j y
  let Q (i j : Fin 3) (y : X₃) := b i j * Φ y + C * D (D Ψ i) j y
  let g (y : X₃) (i : Fin 3) := -(∑ j, ∑ k, eshelbyIsotropicEigenstress lam μ E j k * D (W i j) k y)
  have hW (i j : Fin 3) : ContDiff ℝ ∞ (W i j) :=
    (contDiff_const.mul hF).add (contDiff_const.mul (partial_smooth (partial_smooth hP i) j))
  have hNear (i j : Fin 3) : EqOn (W i j) (Q i j) U := by
    intro y hy
    have hD := eshelby_partial_eqOn hU (eshelby_partial_eqOn hU hΨ i) j hy
    simp only [W, Q, hΦ hy, hD]
  have hG : ContDiff ℝ ∞ g := by
    apply contDiff_pi.mpr
    intro i
    exact (ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
      contDiff_const.mul (partial_smooth (hW i j) k)).neg
  refine ⟨g, hG, fun y hy => ?_⟩
  funext i
  rw [eshelby_ellipsoid_kelvin_volume_eq_potentials_interior a ha lam μ ν hμ hν hLam hLong E y hy i]
  unfold g eshelbyEllipsoidKelvinPotentialDisplacement
  rw [zero_sub]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    congrArg (fun d => eshelbyIsotropicEigenstress lam μ E j k * d)
      (eshelby_partial_eqOn hU (hNear i j) k hy)

end Coelestis.Elasticity
