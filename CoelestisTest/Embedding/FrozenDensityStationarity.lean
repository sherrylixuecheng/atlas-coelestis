import Coelestis.Embedding.FrozenDensityStationarity
namespace Coelestis.Embedding

-- A stationary quadratic total energy and zero external field.
example : IsLocalMin (fun s : ℝ => s ^ 2 + 0) 0 := by
  exact Filter.Eventually.of_forall (fun x => by simpa using sq_nonneg x)

example (a : ℝ) : a + (0 - a) + 0 = 0 := by ring
end Coelestis.Embedding
