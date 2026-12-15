import Coelestis.DFT.OptimizedEffectivePotential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation

/-!
# DF-20 · A nonzero response on a two-site lattice

One occupied and one virtual label, with energies 0 and 2, and with transition products
−1/2 and 1/2 from the orthogonal bonding and antibonding orbitals. The model energy is the
squared exchange matrix-element residual. At the local minimum it satisfies the specified
first-variation law, and the resulting OEP equation has a nonzero source.
-/

namespace Coelestis.DFT.Test

private noncomputable def transition (_ _ : Unit) : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
private def occupiedEnergy (_ : Unit) : ℝ := 0
private def virtualEnergy (_ : Unit) : ℝ := 2
private noncomputable def exchange (_ _ : Unit) : ℝ := 1 / 2
private def potential : Fin 2 → ℝ := ![0, 1]

private noncomputable def energy (v : Fin 2 → ℝ) : ℝ :=
  (oepLocalElement transition v () () - exchange () ()) ^ 2

private noncomputable def response (w : Fin 2 → ℝ) (_ _ : Unit) : ℝ :=
  oepLocalElement transition w () () / (-2)

private theorem localMinimum : IsLocalMin energy potential := by
  apply Filter.Eventually.of_forall
  intro v
  have hz : energy potential = 0 := by
    norm_num [energy, oepLocalElement, transition, potential, exchange, Fin.sum_univ_two]
  rw [hz]
  exact sq_nonneg _

private theorem energyDerivative (w : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => energy (potential + t • w))
      (∑ i, ∑ a, 2 * response w i a * (exchange a i - oepLocalElement transition potential i a)) 0 := by
  let c := oepLocalElement transition w () ()
  have hline : HasDerivAt (fun t : ℝ => t * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have h : HasDerivAt (fun t : ℝ => (t * c) ^ 2) 0 0 := by
    change HasDerivAt ((fun t : ℝ => t * c) ^ 2) 0 0
    simpa using hline.pow 2
  rw [show (fun t : ℝ => energy (potential + t • w)) =
      (fun t : ℝ => (id t * oepLocalElement transition w () ()) ^ 2) by
    funext t
    simp only [energy, oepLocalElement, Fin.sum_univ_two, transition, exchange, potential,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq]
    norm_num
    ring]
  simpa [c, oepLocalElement, transition, potential, exchange, Fin.sum_univ_two] using h

/-- Concrete witness for the OEP minimizer and response hypotheses. -/
example (x : Fin 2) : ∑ y, oepKernel transition occupiedEnergy virtualEnergy x y * potential y =
    oepExchangeSource transition occupiedEnergy virtualEnergy exchange x := by
  apply oep_equation_of_isLocalMin transition occupiedEnergy virtualEnergy exchange energy
    potential response localMinimum
  · intro i a
    norm_num [occupiedEnergy, virtualEnergy]
  · intro w i a
    cases i
    cases a
    norm_num [response, occupiedEnergy, virtualEnergy]
    ring
  · exact energyDerivative

/-- The off-diagonal susceptibility and exchange source at site 0 are both 1/4. -/
example : oepKernel transition occupiedEnergy virtualEnergy 0 1 = 1 / 4 ∧
    oepExchangeSource transition occupiedEnergy virtualEnergy exchange 0 = 1 / 4 := by
  norm_num [oepKernel, oepExchangeSource, transition, occupiedEnergy, virtualEnergy, exchange]

end Coelestis.DFT.Test
