import Physlib.Relativity.Fermions.Dirac.GammaMatrices

/-!
# Tree-level Ward–Takahashi identity and a finite weighted loop contraction

For the free Dirac inverse kernel, the mass cancels in the momentum difference.
After insertion between free propagators, each term contracts to a difference
of propagators by the two appropriate one-sided inverse identities. The
cancellation then holds for any finite common set of weighted loop terms. The
weights and outer factors may encode the photon numerator and vertices, with
common routing for the contracted vertex and the self-energy difference.

QF-138 covers the tree identity and regulated finite-sum algebra. The continuum
loop integration, regulator removal, gauge-invariance argument for interacting
QED, and renormalization constants are outside this result.
-/

namespace Coelestis.QuantumFieldTheory

open Fermion.Dirac
open scoped BigOperators

noncomputable section

/-- The reduced free inverse propagator `p̸ - m`, with the common Feynman factor removed. -/
def freeDiracInverse (m : ℝ) (p : Lorentz.Vector) : Module.End ℂ Fermion.Dirac :=
  gammaMatrix p - (m : ℂ) • 1

/-- Contracting the reduced tree vertex with the transferred momentum gives an
inverse-kernel difference, including at momenta where the kernel is singular. -/
theorem wardTakahashi_tree (m : ℝ) (p q : Lorentz.Vector) :
    gammaMatrix q = freeDiracInverse m (p + q) - freeDiracInverse m p := by
  simp only [freeDiracInverse, map_add]
  abel

/-- With identical weights and outer operators for the shifted and unshifted sums,
contraction of the vertex correction gives the unshifted minus shifted free-propagator
terms. The two inverse hypotheses are needed only at the respective sampled momenta. -/
theorem wardTakahashi_finite_loop {ι : Type*} (samples : Finset ι)
    (m : ℝ) (q : Lorentz.Vector) (r : ι → Lorentz.Vector)
    (S : Lorentz.Vector → Module.End ℂ Fermion.Dirac)
    (w : ι → ℂ) (L R : ι → Module.End ℂ Fermion.Dirac)
    (hOut : ∀ i ∈ samples, S (r i + q) * freeDiracInverse m (r i + q) = 1)
    (hIn : ∀ i ∈ samples, freeDiracInverse m (r i) * S (r i) = 1) :
    (∑ i ∈ samples, w i • (L i * (S (r i + q) * gammaMatrix q * S (r i)) * R i)) =
    (∑ i ∈ samples, w i • (L i * S (r i) * R i)) -
    (∑ i ∈ samples, w i • (L i * S (r i + q) * R i)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hLine : S (r i + q) * gammaMatrix q * S (r i) = S (r i) - S (r i + q) := by
    rw [wardTakahashi_tree m (r i) q, mul_sub, sub_mul, hOut i hi, one_mul,
      mul_assoc (S (r i + q)), hIn i hi, mul_one]
  rw [hLine, mul_sub, sub_mul, smul_sub]

end

end Coelestis.QuantumFieldTheory
