import Coelestis.ContinuumMechanics.HelmholtzMaterialVorticity

namespace Coelestis.ContinuumMechanics

-- With no deformation or velocity gradient, a uniform nonzero vorticity
-- meets both evolution equations, and the pullback retains its amplitude.
example (t : ℝ) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun _ => 2) = fun _ => 2 := by
  let K (_ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1
  let A (_ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 0
  let ω (_ : ℝ) (_ : Fin 3) : ℝ := 2
  have hK (s : ℝ) (i j : Fin 3) :
      HasDerivAt (fun u => K u i j) (-(K s * A s) i j) s := by
    simpa [K, A] using hasDerivAt_const s ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  have hω (s : ℝ) (i : Fin 3) :
      HasDerivAt (fun u => ω u i) ((A s).mulVec (ω s) i) s := by
    simpa [ω, A] using hasDerivAt_const s (2 : ℝ)
  have h := helmholtz_material_vorticity K A ω hK hω 0 t
  change (K t).mulVec (ω t) = fun _ => 2
  rw [h]
  simp only [K, ω, Matrix.one_mulVec]

end Coelestis.ContinuumMechanics
