import BoltzmannGaussian.BoltzmannCharacteristicMild
import Mathlib.Analysis.Calculus.MeanValue

/-!
# NE-33 · Identification of free characteristics in cutoff mild data

The cutoff Boltzmann mild predicate supplies an arbitrary backward map.
On the Euclidean phase space, impose the free transport ODE with initial
position x and velocity v. Adding t v has derivative zero and pins the
backward map to x−t v. Substitution then gives the exact mild identity
along the free trajectories for any supplied solution satisfying this ODE.
-/

namespace Coelestis.Nonequilibrium

open BoltzmannGaussian MeasureTheory Set

/-- A free backward trajectory is uniquely x−tv from its ODE and initial position. -/
theorem free_backward_characteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → E} (x v : E) (h0 : p 0 = x) (hODE : ∀ t, HasDerivAt p (-v) t) :
    ∀ t, p t = x - t • v := by
  let f := fun t : ℝ => p t + t • v
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    simpa [f] using (hODE t).fun_add ((hasDerivAt_id t).smul_const v)
  intro t
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change p t + t • v = p 0 + (0 : ℝ) • v at h
  rw [h0, zero_smul, add_zero] at h
  exact eq_sub_of_add_eq h

/-- A supplied cutoff mild solution along the free ODE satisfies its Duhamel identity
with the Euclidean free backward map in every frequency and gain term. -/
theorem cutoff_mild_along_free_map {μv : Measure Velocity3} {μω : Measure Direction3}
    {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution Velocity3 μv μω γ β)
    (h0 : ∀ x v, H.backward 0 x v = x)
    (hODE : ∀ x v t, HasDerivAt (fun s => H.backward s x v) (-v) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H.lifespan) (x v : Velocity3) :
    H.solution t x v =
      H.initial (x - t • v) v *
        Real.exp (-(∫ s in 0..t,
          cutoffBoltzmannCharacteristicFrequency μv μω γ β
            (fun z y w => y - z • w) H.solution t s x v) / H.delta) +
      cutoffBoltzmannGainContribution μv μω γ β H.delta
        (fun z y w => y - z • w) H.solution t x v := by
  have hMap : H.backward = fun z y w => y - z • w :=
    funext fun z => funext fun y => funext fun w =>
      free_backward_characteristic y w (h0 y w) (hODE y w) z
  simpa only [hMap] using H.mild_identity t ht x v

end Coelestis.Nonequilibrium
