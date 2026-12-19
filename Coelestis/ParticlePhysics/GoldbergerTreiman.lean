import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Chiral-limit Goldberger–Treiman relation (PP-20)

Let `t = q²` be the invariant momentum transfer, with the spacelike convention
`t < 0`. Write the on-shell isovector axial-current form factors as `gA` for
the coefficient of `γ^μ γ₅` and `gP` for the coefficient of `q^μ γ₅`,
with the common isospin generator `τᵃ/2` suppressed. Thus `gP` absorbs the
usual factor `1/(2 mN)` when that factor is included in the form-factor basis.

The chiral-limit Ward identity gives the reduced equation
`2 mN gA(t) + t gP(t) = 0`. We assume a massless pion pole
`gP(t) = -2 fPi gPiNN / t + regular(t)`. The factor of two corresponds to
the pion-nucleon vertex using `τᵃ`. Both identities are assumed near zero
on the spacelike side. The axial form factor and the regular remainder
have finite, continuous extensions to zero from that side. Multiplication
by `t` removes the pole and the regular contribution tends to zero, leaving
`mN gA(0) = fPi gPiNN`.

The reduced Ward identity and the pion-pole residue are physical inputs.
This form-factor result does not derive these inputs from QCD, and makes
no estimate of the discrepancy at nonzero pion mass.
-/

open Filter Topology

namespace Coelestis.ParticlePhysics

/-- The reduced axial Ward identity fixes the massless-pion residue at zero transfer. -/
theorem goldberger_treiman_chiral
    (mN fPi gPiNN : ℝ) (gA gP regular : ℝ → ℝ)
    (hAxial : ContinuousWithinAt gA (Set.Iio 0) 0)
    (hRegular : ContinuousWithinAt regular (Set.Iio 0) 0)
    (hWard : ∀ᶠ t in 𝓝[<] (0 : ℝ), 2 * mN * gA t + t * gP t = 0)
    (hPole : ∀ᶠ t in 𝓝[<] (0 : ℝ), gP t = -(2 * fPi * gPiNN) / t + regular t) :
    mN * gA 0 = fPi * gPiNN := by
  have hTransfer : Tendsto (fun t : ℝ => t) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hLimit : Tendsto (fun t => 2 * mN * gA t + t * regular t)
      (𝓝[<] (0 : ℝ)) (𝓝 (2 * mN * gA 0)) := by
    simpa using (tendsto_const_nhds.mul hAxial).add (hTransfer.mul hRegular)
  have hEq : (fun t => 2 * mN * gA t + t * regular t) =ᶠ[𝓝[<] (0 : ℝ)]
      fun _ => 2 * fPi * gPiNN := by
    have hNegative : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 :=
      self_mem_nhdsWithin
    filter_upwards [hNegative, hWard, hPole] with t ht hw hp
    rw [hp, mul_add, mul_div_cancel₀ _ (ne_of_lt ht)] at hw
    linarith
  have hResidue := tendsto_nhds_unique hLimit (tendsto_const_nhds.congr' hEq.symm)
  linarith

end Coelestis.ParticlePhysics
