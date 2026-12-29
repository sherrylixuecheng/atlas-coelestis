import Coelestis.CondensedMatter.TKNNKuboChern

set_option autoImplicit false
open Coelestis.CondensedMatter BerryGeometry

/-- Non-vacuity: a one-band constant family satisfies both hypotheses. -/
noncomputable def kuboWitness : PointwiseEigenbasisData (Fin 2) (Fin 1) ℂ :=
  PointwiseEigenbasisData.ofSimpleSpectrum 0 (IsSelfAdjoint.zero _)
    (OrthonormalBasis.singleton (Fin 1) ℂ) (fun _ => 0) (by simp) (fun _ => 0)
    (fun _ => IsSelfAdjoint.zero _) (fun a b _ => Subsingleton.elim a b)

example : kuboHallConductance 1 1 (fun _ => kuboWitness) Finset.univ =
    1 ^ 2 / (2 * Real.pi * 1) * occupiedChernIntegral (fun _ => kuboWitness) Finset.univ :=
  kuboHallConductance_eq_chernIntegral 1 1 _ _ (fun _ _ => IsSelfAdjoint.zero _)
    (fun _ n _ m hmn => absurd (Subsingleton.elim m n) hmn)

/-- Known answer: with no filled band the Kubo integrand vanishes. -/
example {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (data : PointwiseEigenbasisData (Fin 2) ι H) :
    kuboHallIntegrand data ∅ = 0 := by
  simp [kuboHallIntegrand]

/-- Known answer: filling every band of a nondegenerate spectrum gives zero
Kubo integrand, so the Berry curvatures of all bands sum to zero. -/
example {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (data : PointwiseEigenbasisData (Fin 2) ι H)
    (hself : ∀ ρ, IsSelfAdjoint (data.hamiltonianDerivative ρ))
    (hnondeg : ∀ n m, m ≠ n → data.energy m ≠ data.energy n) :
    (∑ n, data.berryCurvature 0 1 n) = 0 := by
  have h := kuboHallIntegrand_eq_sum_berryCurvature data Finset.univ hself
    (fun n _ => hnondeg n)
  have h0 : kuboHallIntegrand data Finset.univ = 0 := by simp [kuboHallIntegrand]
  rw [h0] at h
  exact_mod_cast h.symm
