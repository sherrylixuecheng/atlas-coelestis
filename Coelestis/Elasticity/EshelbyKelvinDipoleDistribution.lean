import Coelestis.Elasticity.KelvinWeakGradient
import Coelestis.Elasticity.EshelbyKelvinExteriorVolume

/-!
# EA-14 · The displacement kernel of a Kelvin force dipole

A coordinate derivative of the Kelvin point-force displacement is represented
by its classical partial derivative. Its distributional Navier source is the
same coordinate derivative of the point force. This is the source identity
before volume averaging the dipoles for the equal-modulus inclusion of
Eshelby (1957), DOI 10.1098/rspa.1957.0133. The Kelvin Green tensor is from
Thomson, DOI 10.1017/CBO9780511996009.038.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Physlib.Distribution Set
open scoped ContDiff Space Topology

namespace Coelestis.Elasticity

private abbrev D₃ := Physlib.Distribution ℝ (Space 3) ℝ

private theorem distLaplacian_eq_sum (u : D₃) :
    Δᵈ u = ∑ j : Fin 3, Space.distDeriv j (Space.distDeriv j u) := by
  ext η
  simp only [Space.distLaplacian, LinearMap.comp_apply, Space.distDiv_apply_eq_sum_distDeriv, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply, Space.distGrad_apply,
    PiLp.neg_apply, neg_neg]

private theorem distLaplacian_deriv (u : D₃) (k : Fin 3) :
    Δᵈ (Space.distDeriv k u) = Space.distDeriv k (Δᵈ u) := by
  simp only [distLaplacian_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Space.distDeriv_commute k j u, Space.distDeriv_commute k j (Space.distDeriv j u)]

private theorem frechet_dipole_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (k : Fin 3) :
    ∃ hG : ∀ i, Space.IsDistBounded (kelvinSpaceDisplacementPartial μ ν F i k),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hG i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hG j))) =
          (-F i) • Space.distDeriv k (diracDelta ℝ (0 : Space 3)) := by
  obtain ⟨hU, hG, hWeak⟩ := kelvin_weak_first_derivative μ ν F hμ hν
  obtain ⟨_, hNav⟩ := kelvin_distributional_navier μ lam ν F hμ hν hLam
  let U (i : Fin 3) : D₃ := Space.distOfFunction _ (hU i)
  have hN (i : Fin 3) : μ • (Δᵈ (U i)) + (lam + μ) • Space.distDeriv i
      (∑ j : Fin 3, Space.distDeriv j (U j)) = (-F i) • diracDelta ℝ (0 : Space 3) := hNav i
  refine ⟨fun i => hG i k, fun i => ?_⟩
  simp_rw [← hWeak _ k]
  change μ • (Δᵈ (Space.distDeriv k (U i))) + (lam + μ) • Space.distDeriv i
    (∑ j : Fin 3, Space.distDeriv j (Space.distDeriv k (U j))) = _
  have hDiv : (∑ j : Fin 3, Space.distDeriv j (Space.distDeriv k (U j))) =
      Space.distDeriv k (∑ j : Fin 3, Space.distDeriv j (U j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => Space.distDeriv_commute k j (U j)
  rw [distLaplacian_deriv, hDiv, Space.distDeriv_commute k i]
  simpa only [map_add, map_smul] using congrArg (Space.distDeriv k) (hN i)


private theorem kelvinSpace_partial_eq_coordinate (μ ν : ℝ) (F : Fin 3 → ℝ)
    (i k : Fin 3) (x : Space 3) :
    kelvinSpaceDisplacementPartial μ ν F i k x =
      kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k x.val := by
  let f := fun z => kelvinDisplacement μ ν F z i
  by_cases hDiff : DifferentiableAt ℝ (kelvinSpaceDisplacement μ ν F i) x
  · have hL : HasDerivAt (fun t : ℝ => x + t • Space.basis k) (Space.basis k) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (Space.basis k : Space 3)).const_add x
    have hD := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL
      (by simp : x = x + (0 : ℝ) • Space.basis k)
    have hPath (t : ℝ) : (x + t • Space.basis k).val = kelvinTranslate x.val k t := by
      funext l
      change x.val l + t * (Space.basis k : Space 3) l = _
      simp only [Space.basis_apply, kelvinTranslate]
      by_cases h : l = k
      · subst l
        rfl
      · simp only [if_neg h, if_neg (Ne.symm h)]
    change fderiv ℝ (kelvinSpaceDisplacement μ ν F i) x (Space.basis k) =
      deriv (fun t => f (kelvinTranslate x.val k t)) 0
    exact (by simpa only [kelvinSpaceDisplacement, Function.comp_def, hPath, f] using hD.deriv.symm)
  · have hX : x = 0 := by
      by_contra hx
      let e : Space 3 ≃L[ℝ] (Fin 3 → ℝ) :=
        Space.basis.repr.toContinuousLinearEquiv.trans
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ))
      have he (y : Space 3) : e y = y.val := by
        funext l
        exact Space.basis_repr_apply y l
      have hx' : x.val ∈ ({0}ᶜ : Set (Fin 3 → ℝ)) := by
        intro h
        exact hx (Space.eq_of_val h)
      have hF : DifferentiableAt ℝ f x.val :=
        ((eshelby_kelvin_kernel_smooth μ ν F i).contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds hx')).differentiableAt (by simp)
      apply hDiff
      have hComp : DifferentiableAt ℝ (f ∘ e) x :=
        DifferentiableAt.comp x (by simpa only [he x] using hF) e.differentiableAt
      have hFun : f ∘ e = kelvinSpaceDisplacement μ ν F i := by
        funext y
        change f (e y) = f y.val
        rw [he]
      rwa [hFun] at hComp
    have hEven : Function.Even f := by
      intro z
      have hr : kelvinInvRadius (-z) = kelvinInvRadius z := by
        simp only [kelvinInvRadius, Pi.neg_apply, neg_sq]
      simp [f, kelvinDisplacement, hr, Pi.neg_apply, Finset.sum_neg_distrib]
    have hZero := (eshelby_even_potential_odd_partials_center f hEven k k k).1
    rw [kelvinSpaceDisplacementPartial, fderiv_zero_of_not_differentiableAt hDiff,
      zero_apply, hX]
    exact hZero.symm

/-- The actual classical Kelvin dipole displacement has precisely a differentiated point-force source. -/
theorem eshelby_kelvin_dipole_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (k : Fin 3) :
    ∃ hG : ∀ i, Space.IsDistBounded
        (fun x : Space 3 => kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k x.val),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hG i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hG j))) =
          (-F i) • Space.distDeriv k (diracDelta ℝ (0 : Space 3)) := by
  have hEq (i : Fin 3) :
      (fun x : Space 3 => kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k x.val) =
        kelvinSpaceDisplacementPartial μ ν F i k :=
    funext fun x => (kelvinSpace_partial_eq_coordinate μ ν F i k x).symm
  simp_rw [hEq]
  exact frechet_dipole_distributional_navier μ lam ν F hμ hν hLam k

end Coelestis.Elasticity
