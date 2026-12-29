import Coelestis.DFT.OptimizedEffectivePotentialSpectral

/-! # DF-20 · Two-site witness for the spectral OEP equation

One occupied and one virtual site orbital have energies zero and one. The one-body
kernel and interaction both vanish, so the energy along the constructed branch
has a local minimum. In this model both the OEP kernel and its source vanish.
-/

set_option autoImplicit false

open Coelestis.DFT
open scoped BigOperators

namespace CoelestisTest.DFT

private abbrev Sites := Unit ⊕ Unit

private noncomputable def siteEnergy : Sites → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

private noncomputable def siteBasis : OrthonormalBasis Sites ℝ (EuclideanSpace ℝ Sites) :=
  EuclideanSpace.basisFun Sites ℝ

private theorem siteBasis_apply (x y : Sites) : siteBasis y x = if x = y then 1 else 0 := by
  change EuclideanSpace.basisFun Sites ℝ y x = _
  rw [← EuclideanSpace.basisFun_inner, (EuclideanSpace.basisFun Sites ℝ).inner_eq_ite]

/-- A simple occupied eigenvalue, a spectral gap, and a local Fock-energy minimum coexist. -/
example : ∀ x : Sites,
    ∑ y, oepKernel (fun (i a : Unit) z => siteBasis (.inl i) z * siteBasis (.inr a) z)
        (fun _ => 0) (fun _ => 1) x y * siteEnergy y =
      oepExchangeSource (fun (i a : Unit) z => siteBasis (.inl i) z * siteBasis (.inr a) z)
        (fun _ => 0) (fun _ => 1)
        (oepHxElement (0 : Matrix Sites Sites ℝ) (fun i z => siteBasis (.inl i) z)
          (fun a z => siteBasis (.inr a) z)) x := by
  obtain ⟨Φ, _, _, _, _, _, _, hOEP⟩ :=
    oep_equation_of_simple_occupied (0 : Matrix Sites Sites ℝ) 0
      (fun _ _ => rfl) (fun _ _ => rfl) siteEnergy siteBasis siteEnergy
      (fun j x => by
        by_cases h : x = j
        · subst x
          simp [siteBasis_apply]
        · simp [siteBasis_apply, h])
      (fun i j h => by
        cases i
        rcases j with j | j
        · cases j
          exact (h rfl).elim
        · simp [siteEnergy])
  have hmin : IsLocalMin (fun u => oepFockEnergy 0 0 (Φ u)) siteEnergy := by
    simpa [oepFockEnergy] using (isLocalMin_const (a := siteEnergy) (b := (0 : ℝ)))
  simpa [siteEnergy] using hOEP hmin

/-- The transition density vanishes because the two eigenvectors have disjoint support. -/
example (x : Sites) :
    oepKernel (fun (_ _ : Unit) z => siteBasis (.inl ()) z * siteBasis (.inr ()) z)
      (fun _ => 0) (fun _ => 1) x x = 0 := by
  rcases x with x | x <;> cases x <;> simp [oepKernel, siteBasis_apply]

end CoelestisTest.DFT
