import CoelestisStatements.Elasticity.KelvinOffPoleNavier
import CoelestisStatements.Elasticity.EshelbyEllipsoidCoulombContinuity

/-!
# EA-14 · Derivative of the Kelvin volume displacement kernel

The equal-modulus isotropic Kelvin volume displacement for a constant
eigenstrain has an exact representation using the differentiated
Newtonian kernel and Hessian of the radius kernel. The pointwise kernel
identity applies away from the source.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The matrix of stresses corresponding to an eigenstrain in an isotropic medium. -/
noncomputable def eshelbyIsotropicEigenstress (lam μ : ℝ) (E : Fin 3 → Fin 3 → ℝ)
    (j k : Fin 3) : ℝ :=
  lam * (∑ l, E l l) * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) + 2 * μ * E j k

/-- The Newtonian kernel, normalized for the negative Laplacian. -/
noncomputable def eshelbyKelvinNewtonKernel (x : Fin 3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * kelvinInvRadius x

/-- The radius kernel whose Laplacian is minus the normalized Newtonian kernel. -/
noncomputable def eshelbyKelvinRadiusKernel (x : Fin 3 → ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ * Real.sqrt (∑ i, x i ^ 2)

/-- The two scalar kernels in the Kelvin Green tensor, written in Lamé parameters. -/
noncomputable def eshelbyKelvinScalarKernels (lam μ : ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  μ⁻¹ * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * eshelbyKelvinNewtonKernel x +
    ((lam + μ) / (μ * (lam + 2 * μ))) *
      kelvinPartial (kelvinPartial eshelbyKelvinRadiusKernel i) j x

/-- The volume displacement obtained by contracting the differentiated Kelvin kernel with eigenstress. -/
noncomputable def eshelbyEllipsoidKelvinVolumeDisplacement (a : Fin 3 → ℝ) (lam μ ν : ℝ)
    (E : Fin 3 → Fin 3 → ℝ) (x : Position) (i : Fin 3) : ℝ :=
  -(∫ y in eshelbyEllipsoidRegion a, ∑ j : Fin 3, ∑ k : Fin 3,
      eshelbyIsotropicEigenstress lam μ E j k *
        kelvinPartial (fun z => kelvinDisplacement μ ν (Pi.single j 1) z i) k (ofLp (x - y)))

/-- The point-force Kelvin kernel is the sum of its two normalized scalar kernels off the pole. -/
theorem eshelby_kelvin_scalar_kernel_eq (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (hLong : lam + 2 * μ ≠ 0)
    (x : Fin 3 → ℝ) (i j : Fin 3) (hx : 0 < ∑ l, x l ^ 2) :
    kelvinDisplacement μ ν (Pi.single j 1) x i = eshelbyKelvinScalarKernels lam μ i j x := by
  sorry

/-- The actual Kelvin dipole volume integral equals its differentiated scalar kernel expression. -/
theorem eshelby_ellipsoid_kelvin_volume_kernel_eq (a : Fin 3 → ℝ) (lam μ ν : ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) (x : Position) (i : Fin 3) :
    eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E x i =
      -(∫ y in eshelbyEllipsoidRegion a, ∑ j : Fin 3, ∑ k : Fin 3,
        eshelbyIsotropicEigenstress lam μ E j k *
          kelvinPartial (eshelbyKelvinScalarKernels lam μ i j) k (ofLp (x - y))) := by
  sorry

end Coelestis.Elasticity
