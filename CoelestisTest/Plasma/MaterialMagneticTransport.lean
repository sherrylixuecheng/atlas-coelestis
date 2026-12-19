import Coelestis.Plasma.MaterialMagneticTransport

namespace Coelestis.Plasma

-- A stationary material frame carries a constant nonzero field.
example (t : ℝ) :
    (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun _ => 2) = fun _ => 6 := by
  let K (_ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1
  let A (_ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 0
  let B (_ : ℝ) (_ : Fin 3) : ℝ := 2
  let J (_ : ℝ) : ℝ := 3
  let θ (_ : ℝ) : ℝ := 0
  have hK (s : ℝ) (i j : Fin 3) :
      HasDerivAt (fun u => K u i j) (-(K s * A s) i j) s := by
    simpa [K, A] using hasDerivAt_const s ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  have hB (s : ℝ) (i : Fin 3) :
      HasDerivAt (fun u => B u i) ((A s).mulVec (B s) i - θ s * B s i) s := by
    simpa [A, B, θ] using hasDerivAt_const s (2 : ℝ)
  have hJ (s : ℝ) : HasDerivAt J (θ s * J s) s := by
    simpa [J, θ] using hasDerivAt_const s (3 : ℝ)
  change J t • (K t).mulVec (B t) = _
  rw [magnetic_material_cauchy_invariant K A B J θ hK hB hJ 0 t]
  ext i
  norm_num [K, B, J]

end Coelestis.Plasma
