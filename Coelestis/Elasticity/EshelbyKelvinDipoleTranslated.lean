import Coelestis.Elasticity.EshelbyKelvinDipoleDistribution
import Physlib.SpaceAndTime.Space.Translations

/-!
# EA-14 · Distributional Kelvin dipoles centered at inclusion source points

Translation commutes with the homogeneous Navier operator and sends the
point-force distribution to the chosen source point. The differentiated
Kelvin kernel therefore represents an actual dipole at every source point
before averaging over Eshelby's inclusion (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Physlib.Distribution SchwartzMap
open scoped Space SchwartzMap

namespace Coelestis.Elasticity

private abbrev D₃ := Physlib.Distribution ℝ (Space 3) ℝ
private abbrev Y := EuclideanSpace ℝ (Fin 3)

private theorem distDeriv_translate (a : Y) (u : D₃) (i : Fin 3) :
    Space.distDeriv i (Space.distTranslate a u) = Space.distTranslate a (Space.distDeriv i u) := by
  ext η
  rw [Space.distDeriv_apply, Space.distTranslate_apply, Space.distDeriv_apply,
    Physlib.Distribution.fderivD_apply, Physlib.Distribution.fderivD_apply, Space.distTranslate_apply]
  congr 2
  ext x
  simp only [Space.translateSchwartz_apply, map_neg, sub_neg_eq_add]
  change fderiv ℝ η (x + Space.basis.repr.symm a) (Space.basis i) = fderiv ℝ _ x (Space.basis i)
  rw [Space.translateSchwartz_coe_eq]
  simp only [map_neg, sub_neg_eq_add]
  rw [fderiv_comp_add_right]

private theorem distLaplacian_translate (a : Y) (u : D₃) :
    Δᵈ (Space.distTranslate a u) = Space.distTranslate a (Δᵈ u) := by
  simp only [Space.distLaplacian, LinearMap.comp_apply, Space.distTranslate_distGrad, Space.distDiv_distTranslate]

private theorem dirac_translate (a : Y) :
    Space.distTranslate a (diracDelta ℝ (0 : Space 3)) = diracDelta ℝ (Space.basis.repr.symm a) := by
  ext η
  rw [Space.distTranslate_apply]
  change (Space.translateSchwartz (-a) η) 0 = η (Space.basis.repr.symm a)
  simp

/-- The translated Kelvin dipole has its differentiated point-force source at the chosen point. -/
theorem eshelby_kelvin_dipole_translated_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (a : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    ∃ hG : ∀ i, Space.IsDistBounded (fun x : Space 3 =>
        kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k (x - Space.basis.repr.symm a).val),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hG i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hG j))) =
          (-F i) • Space.distDeriv k (diracDelta ℝ (Space.basis.repr.symm a)) := by
  obtain ⟨hG, hN⟩ := eshelby_kelvin_dipole_distributional_navier μ lam ν F hμ hν hLam k
  let G (i : Fin 3) (x : Space 3) := kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k x.val
  let T (i : Fin 3) : D₃ := Space.distOfFunction _ (hG i)
  let hG' (i : Fin 3) := (hG i).comp_add_right (-Space.basis.repr.symm a)
  have hTranslate (i : Fin 3) :
      Space.distOfFunction (fun x => G i (x - Space.basis.repr.symm a)) (hG' i) =
        Space.distTranslate a (T i) :=
    (Space.distTranslate_ofFunction a (G i) (hG i)).symm
  refine ⟨hG', fun i => ?_⟩
  change μ • (Δᵈ (Space.distOfFunction (fun x => G i (x - Space.basis.repr.symm a)) (hG' i))) +
    (lam + μ) • Space.distDeriv i (∑ j : Fin 3,
      Space.distDeriv j (Space.distOfFunction (fun x => G j (x - Space.basis.repr.symm a)) (hG' j))) = _
  simp_rw [hTranslate, distLaplacian_translate, distDeriv_translate, ← map_sum]
  rw [← dirac_translate a]
  have h := congrArg (Space.distTranslate a) (hN i)
  simpa only [T, map_add, map_smul, distDeriv_translate] using h

end Coelestis.Elasticity
