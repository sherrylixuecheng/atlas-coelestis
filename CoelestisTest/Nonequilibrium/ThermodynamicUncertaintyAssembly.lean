import Coelestis.Nonequilibrium.ThermodynamicUncertaintyAssembly
open Coelestis.Nonequilibrium
example {ι : Type*} [Fintype ι] (a b w : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {T : ℝ} (hT : 0 < T) :
    2 * (T * ∑ i, w i * (a i - b i))^2 ≤
      (T * ∑ i, w i ^ 2 * (a i + b i)) *
        (T * ∑ i, (a i - b i) * Real.log (a i / b i)) := by
  exact thermodynamic_uncertainty_parallel_assembly a b w ha hb hT
