import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import CoelestisStatements.Electromagnetism.CoulombSphereFluxOffCentre

/-!
# Gauss flux of a point charge at the centre of a cube (EL-77, extension of EL-02)

Theory. Gauss's flux theorem for a point charge, checked by direct integration on a cube centred
on the charge: the flux of the inverse-square field through the cube is 4π, i.e. q/ε₀ in SI units.

Setting and assumptions.
* A unit point charge sits at the origin of ℝ³. Its dimensionless Coulomb field is
  r/|r|³, written in Cartesian components (`coulombFieldX`, `coulombFieldY`, `coulombFieldZ`) with
  |r| = √(x² + y² + z²) (`coulombNorm`).
* The cube is [−a, a]³ with half-edge `a`, assumed `0 < a` (hypothesis `ha`).
* Each face is flat and is parameterised by the two coordinates that vary on it, over the square
  [−a, a] × [−a, a] with Lebesgue measure on ℝ × ℝ. On a flat face the area element is dA = du dv
  and the outward unit normal is constant (±e_x, ±e_y or ±e_z), so the surface integral of the
  normal component is the plane integral of ±(the matching field component). The six face fluxes
  (`topFaceFlux` … `backFaceFlux`) are defined this way. Nothing beyond this flat-face surface
  integral is claimed; no general surface-integral theory is used.
* Constants. The headline results are dimensionless (field r/|r|³). The SI corollary
  `cubeFlux_SI` multiplies the dimensionless flux by the Coulomb prefactor q/(4π ε₀), with
  `0 < ε₀` (hypothesis `hε`): the SI field is E = q/(4π ε₀) · r/|r|³, and linearity of the
  integral moves this constant out, which is how the corollary should be read. The flux of a
  separately defined SI field is not formalised.

Results.
* `faceFlux_eq_iterated`: Fubini turns the face integral over the square into the iterated
  integral ∫_{−a}^{a} ∫_{−a}^{a} a/(x² + y² + a²)^{3/2} dy dx.
* `faceFlux_eq`: that integral equals 2π/3.
* `cubeFlux_eq`: the six faces together give 4π.
* `cubeFlux_SI`: q/(4π ε₀) times the dimensionless flux is q/ε₀.

Proof sketch. The y-integral has primitive y ↦ a·y/((x² + a²)√(y² + x² + a²)); the x-integral of the
result 2a²/((x² + a²)√(x² + 2a²)) has primitive x ↦ 2 arctan(x/√(x² + 2a²)). Both primitives are
checked with `HasDerivAt` and integrated with the fundamental theorem of calculus. The boundary
value is 4 arctan(1/√3) = 2π/3. Each of the other five faces reduces to the same integrand
pointwise (relabel coordinates, flip the sign on the faces with inward-pointing coordinate axis).

Not covered: Step B, the flux through a general box (or a general closed surface) containing the
charge, e.g. by the divergence theorem on the box minus a small ball around the charge (EL-47
gives the ball flux); off-centre charges; curved surfaces and a general surface-integral
framework; charge distributions and the differential form of Gauss's law (EL-02.3).

Catalogue id: EL-77 (extension of EL-02). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory

/-- Distance |r| = √(x² + y² + z²) from the charge at the origin to the point (x, y, z). -/
noncomputable def coulombNorm (x y z : ℝ) : ℝ := √(x ^ 2 + y ^ 2 + z ^ 2)

/-- x-component of the dimensionless Coulomb field r/|r|³. -/
noncomputable def coulombFieldX (x y z : ℝ) : ℝ := x / coulombNorm x y z ^ 3

/-- y-component of the dimensionless Coulomb field r/|r|³. -/
noncomputable def coulombFieldY (x y z : ℝ) : ℝ := y / coulombNorm x y z ^ 3

/-- z-component of the dimensionless Coulomb field r/|r|³. -/
noncomputable def coulombFieldZ (x y z : ℝ) : ℝ := z / coulombNorm x y z ^ 3

/-- The common face integrand a/(x² + y² + a²)^{3/2}, written with |r|³ = (√(x² + y² + a²))³. -/
noncomputable def faceIntegrand (a x y : ℝ) : ℝ := a / √(x ^ 2 + y ^ 2 + a ^ 2) ^ 3

/-- The integral of `faceIntegrand` over the square [−a, a] × [−a, a] (Lebesgue measure on ℝ²). -/
noncomputable def faceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, faceIntegrand a p.1 p.2

/-- Flux through the face z = a: outward normal +e_z, parameterised by (x, y). -/
noncomputable def topFaceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, coulombFieldZ p.1 p.2 a

/-- Flux through the face z = −a: outward normal −e_z, parameterised by (x, y). -/
noncomputable def bottomFaceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, -coulombFieldZ p.1 p.2 (-a)

/-- Flux through the face x = a: outward normal +e_x, parameterised by (y, z). -/
noncomputable def rightFaceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, coulombFieldX a p.1 p.2

/-- Flux through the face x = −a: outward normal −e_x, parameterised by (y, z). -/
noncomputable def leftFaceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, -coulombFieldX (-a) p.1 p.2

/-- Flux through the face y = a: outward normal +e_y, parameterised by (x, z). -/
noncomputable def frontFaceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, coulombFieldY p.1 a p.2

/-- Flux through the face y = −a: outward normal −e_y, parameterised by (x, z). -/
noncomputable def backFaceFlux (a : ℝ) : ℝ :=
  ∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, -coulombFieldY p.1 (-a) p.2

/-- Total outward flux of r/|r|³ through the boundary of the cube [−a, a]³. -/
noncomputable def cubeFlux (a : ℝ) : ℝ :=
  topFaceFlux a + bottomFaceFlux a + rightFaceFlux a + leftFaceFlux a +
    frontFaceFlux a + backFaceFlux a

/-- Fubini: the face integral over the square is the iterated integral, inner integral in y. -/
theorem faceFlux_eq_iterated (a : ℝ) (ha : 0 < a) :
    faceFlux a = ∫ x in (-a)..a, ∫ y in (-a)..a, faceIntegrand a x y := by
  sorry

/-- The flux of r/|r|³ through one face of the centred cube [−a, a]³ is 2π/3. -/
theorem faceFlux_eq (a : ℝ) (ha : 0 < a) : faceFlux a = 2 * Real.pi / 3 := by
  sorry

/-- Each of the six faces carries the flux 2π/3; together they give 4π. -/
theorem cubeFlux_eq (a : ℝ) (ha : 0 < a) : cubeFlux a = 4 * Real.pi := by
  sorry

/-- SI form: with the Coulomb prefactor q/(4π ε₀) of the SI field E = q/(4π ε₀) · r/|r|³,
the flux through the centred cube is q/ε₀. -/
theorem cubeFlux_SI (q ε₀ a : ℝ) (hε : 0 < ε₀) (ha : 0 < a) :
    q / (4 * Real.pi * ε₀) * cubeFlux a = q / ε₀ := by
  sorry

-- ==== appended: R-POOL-2 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## EL-02 restore: Gauss flux through any box enclosing the charge

`boxFlux a₀ a₁ a₂ b₀ b₁ b₂` is the outward flux of r/|r|³ through the six flat faces of
`[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`, each face parameterised by its two free coordinates
(iterated interval integrals, the same flat-face convention as above).

* `boxFlux_eq_zero`: a box containing no point of the charge has zero flux. Mathlib's
  divergence theorem on boxes (`integral_divergence_of_hasFDerivAt_off_countable'`) applies
  because the field is `C¹` there and `div (r/|r|³) = 0` off the charge.
* `boxFlux_split_x/y/z`: cutting a box by a coordinate plane adds the fluxes; the shared face
  cancels (faces must avoid the charge's coordinate planes so the face integrands are continuous).
* `boxFlux_cube`: on `[-a, a]³` the box flux is `cubeFlux a` (EL-77).
* `boxFlux_eq_four_pi`: every box with the charge in its interior has flux `4π`. Cut off the
  six slabs outside a small centred cube `[-ε, ε]³`; each has zero flux, and the cube has `4π`.
* `boxFlux_SI`: with the prefactor `q/(4π ε₀)` the flux is `q/ε₀`.

Not covered: curved or general piecewise-smooth closed surfaces (needs a divergence theorem
on bounded `C¹` domains, shared with EL-18), and boxes with the charge on the boundary.

Curved surfaces (R-EL02, 2026-12-26): this module imports `CoulombSphereFluxOffCentre`, so that the
EL-77 comparator root also reaches the sphere theorems (charge anywhere off the sphere) and the
star-shaped `C¹` surface theorems proved there.
-/

open Set

/-- Outward flux of r/|r|³ through the boundary of the box
`[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`, face by face (each face parameterised by its
two free coordinates in increasing order). -/
noncomputable def boxFlux (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) : ℝ :=
  ((∫ u in a₁..b₁, ∫ v in a₂..b₂, coulombFieldX b₀ u v) -
      ∫ u in a₁..b₁, ∫ v in a₂..b₂, coulombFieldX a₀ u v) +
    ((∫ u in a₀..b₀, ∫ v in a₂..b₂, coulombFieldY u b₁ v) -
      ∫ u in a₀..b₀, ∫ v in a₂..b₂, coulombFieldY u a₁ v) +
    ((∫ u in a₀..b₀, ∫ v in a₁..b₁, coulombFieldZ u v b₂) -
      ∫ u in a₀..b₀, ∫ v in a₁..b₁, coulombFieldZ u v a₂)

/-- **Zero flux through a charge-free box.** If the closed box contains no point
of the charge, the outward flux of r/|r|³ through its boundary vanishes
(divergence theorem, `div (r/|r|³) = 0` off the charge). -/
theorem boxFlux_eq_zero {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hfree : ∀ x y z, x ∈ Icc a₀ b₀ → y ∈ Icc a₁ b₁ → z ∈ Icc a₂ b₂ →
      x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = 0 := by
  sorry

/-- Splitting a box by the plane `x = c` adds the fluxes (the shared face cancels). -/
theorem boxFlux_split_x {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (c : ℝ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = boxFlux a₀ a₁ a₂ c b₁ b₂ + boxFlux c a₁ a₂ b₀ b₁ b₂ := by
  sorry

/-- Splitting a box by the plane `y = c` adds the fluxes. -/
theorem boxFlux_split_y {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (c : ℝ) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = boxFlux a₀ a₁ a₂ b₀ c b₂ + boxFlux a₀ c a₂ b₀ b₁ b₂ := by
  sorry

/-- Splitting a box by the plane `z = c` adds the fluxes. -/
theorem boxFlux_split_z {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (c : ℝ) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = boxFlux a₀ a₁ a₂ b₀ b₁ c + boxFlux a₀ a₁ c b₀ b₁ b₂ := by
  sorry

/-- The centred-cube flux of EL-77 is the box flux of `[-a, a]³`. -/
theorem boxFlux_cube {a : ℝ} (ha : 0 < a) : boxFlux (-a) (-a) (-a) a a a = cubeFlux a := by
  sorry

/-- **Gauss flux through any box enclosing a point charge.** For a box
`[a₀, b₀] × [a₁, b₁] × [a₂, b₂]` with the unit charge at the origin in its interior,
the outward flux of r/|r|³ is `4π`. -/
theorem boxFlux_eq_four_pi {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (ha₁ : a₁ < 0) (hb₁ : 0 < b₁) (ha₂ : a₂ < 0) (hb₂ : 0 < b₂) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = 4 * Real.pi := by
  sorry

/-- SI form: with the prefactor q/(4π ε₀), the flux through any box enclosing
the charge is q/ε₀. -/
theorem boxFlux_SI (q ε₀ : ℝ) (hε₀ : 0 < ε₀) {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (ha₀ : a₀ < 0)
    (hb₀ : 0 < b₀) (ha₁ : a₁ < 0) (hb₁ : 0 < b₁) (ha₂ : a₂ < 0) (hb₂ : 0 < b₂) :
    q / (4 * Real.pi * ε₀) * boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = q / ε₀ := by
  sorry

end Coelestis.Electromagnetism
