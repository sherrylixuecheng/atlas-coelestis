import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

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

/-- Primitive of the inner integrand: d/dt [t/(c√(t² + c))] = 1/(√(t² + c))³ for c > 0. -/
private lemma hasDerivAt_innerPrimitive (c : ℝ) (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun t : ℝ => t / (c * √(t ^ 2 + c))) (1 / √(u ^ 2 + c) ^ 3) u := by
  have hpos : 0 < u ^ 2 + c := by positivity
  have hSpos : 0 < √(u ^ 2 + c) := Real.sqrt_pos.mpr hpos
  have hS2 : √(u ^ 2 + c) ^ 2 = u ^ 2 + c := Real.sq_sqrt hpos.le
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const c).congr_deriv (by norm_num)
  have hD : HasDerivAt (fun t : ℝ => c * √(t ^ 2 + c))
      (c * (2 * u / (2 * √(u ^ 2 + c)))) u :=
    (hsq.sqrt hpos.ne').const_mul c
  have hne : c * √(u ^ 2 + c) ≠ 0 := by positivity
  refine ((hasDerivAt_id' (x := u)).fun_div hD hne).congr_deriv ?_
  set S := √(u ^ 2 + c)
  have h1 : u * (c * (2 * u / (2 * S))) = c * (S ^ 2 - c) / S := by
    rw [hS2]
    ring
  rw [h1]
  field_simp [hc.ne', hSpos.ne'] <;> ring

/-- Primitive of the outer integrand:
d/dt [2 arctan(t/√(t² + 2a²))] = 2a²/((t² + a²)√(t² + 2a²)). -/
private lemma hasDerivAt_outerPrimitive (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.arctan (t / √(t ^ 2 + 2 * a ^ 2)))
      (2 * a ^ 2 / ((x ^ 2 + a ^ 2) * √(x ^ 2 + 2 * a ^ 2))) x := by
  have hpos : 0 < x ^ 2 + 2 * a ^ 2 := by positivity
  have hTpos : 0 < √(x ^ 2 + 2 * a ^ 2) := Real.sqrt_pos.mpr hpos
  have hT2 : √(x ^ 2 + 2 * a ^ 2) ^ 2 = x ^ 2 + 2 * a ^ 2 := Real.sq_sqrt hpos.le
  have hva : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * a ^ 2) (2 * x) x :=
    ((hasDerivAt_pow 2 x).add_const (2 * a ^ 2)).congr_deriv (by norm_num)
  have hT : HasDerivAt (fun t : ℝ => √(t ^ 2 + 2 * a ^ 2))
      (2 * x / (2 * √(x ^ 2 + 2 * a ^ 2))) x :=
    hsq.sqrt hpos.ne'
  have hw := (hasDerivAt_id' (x := x)).fun_div hT hTpos.ne'
  have hA := hw.arctan.const_mul 2
  refine hA.congr_deriv ?_
  set T := √(x ^ 2 + 2 * a ^ 2)
  have h1 : x * (2 * x / (2 * T)) = (T ^ 2 - 2 * a ^ 2) / T := by
    rw [hT2]
    ring
  have h2 : 1 + (x / T) ^ 2 = 2 * (x ^ 2 + a ^ 2) / T ^ 2 := by
    rw [div_pow, hT2]
    field_simp [hpos.ne'] <;> ring
  rw [h1, h2]
  field_simp [hTpos.ne', hva] <;> ring

/-- The inner (y) integral of the face integrand at fixed x. -/
private lemma inner_integral (a : ℝ) (ha : 0 < a) (x : ℝ) :
    ∫ y in (-a)..a, faceIntegrand a x y =
      2 * a ^ 2 / ((x ^ 2 + a ^ 2) * √(x ^ 2 + 2 * a ^ 2)) := by
  have hc : 0 < x ^ 2 + a ^ 2 := by positivity
  have hEq : ∀ y : ℝ, faceIntegrand a x y = a * (1 / √(y ^ 2 + (x ^ 2 + a ^ 2)) ^ 3) := by
    intro y
    rw [faceIntegrand, show x ^ 2 + y ^ 2 + a ^ 2 = y ^ 2 + (x ^ 2 + a ^ 2) by ring]
    ring
  simp only [hEq]
  have hderiv : ∀ y ∈ Set.uIcc (-a) a,
      HasDerivAt (fun t : ℝ => a * (t / ((x ^ 2 + a ^ 2) * √(t ^ 2 + (x ^ 2 + a ^ 2)))))
        (a * (1 / √(y ^ 2 + (x ^ 2 + a ^ 2)) ^ 3)) y :=
    fun y _ => (hasDerivAt_innerPrimitive (x ^ 2 + a ^ 2) hc y).const_mul a
  have hne : ∀ y : ℝ, √(y ^ 2 + (x ^ 2 + a ^ 2)) ^ 3 ≠ 0 := fun y => by positivity
  have hcont : Continuous fun y : ℝ => a * (1 / √(y ^ 2 + (x ^ 2 + a ^ 2)) ^ 3) := by
    fun_prop (disch := first | exact hne | exact hne _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
    neg_sq, show a ^ 2 + (x ^ 2 + a ^ 2) = x ^ 2 + 2 * a ^ 2 by ring]
  ring

/-- Fubini: the face integral over the square is the iterated integral, inner integral in y. -/
theorem faceFlux_eq_iterated (a : ℝ) (ha : 0 < a) :
    faceFlux a = ∫ x in (-a)..a, ∫ y in (-a)..a, faceIntegrand a x y := by
  have hne : ∀ p : ℝ × ℝ, √(p.1 ^ 2 + p.2 ^ 2 + a ^ 2) ^ 3 ≠ 0 := fun p => by positivity
  have hcont : Continuous fun p : ℝ × ℝ => faceIntegrand a p.1 p.2 := by
    unfold faceIntegrand
    fun_prop (disch := first | exact hne | exact hne _)
  have hInt : IntegrableOn (fun p : ℝ × ℝ => faceIntegrand a p.1 p.2)
      (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hle : -a ≤ a := by linarith
  rw [faceFlux, Measure.volume_eq_prod, setIntegral_prod _ hInt]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]

/-- The flux of r/|r|³ through one face of the centred cube [−a, a]³ is 2π/3. -/
theorem faceFlux_eq (a : ℝ) (ha : 0 < a) : faceFlux a = 2 * Real.pi / 3 := by
  rw [faceFlux_eq_iterated a ha]
  simp only [inner_integral a ha]
  have hderiv : ∀ x ∈ Set.uIcc (-a) a,
      HasDerivAt (fun t : ℝ => 2 * Real.arctan (t / √(t ^ 2 + 2 * a ^ 2)))
        (2 * a ^ 2 / ((x ^ 2 + a ^ 2) * √(x ^ 2 + 2 * a ^ 2))) x :=
    fun x _ => hasDerivAt_outerPrimitive a ha x
  have hne : ∀ x : ℝ, (x ^ 2 + a ^ 2) * √(x ^ 2 + 2 * a ^ 2) ≠ 0 := fun x => by positivity
  have hcont : Continuous fun x : ℝ => 2 * a ^ 2 / ((x ^ 2 + a ^ 2) * √(x ^ 2 + 2 * a ^ 2)) := by
    fun_prop (disch := first | exact hne | exact hne _)
  have hval : a / (√3 * a) = (√3)⁻¹ := by
    rw [mul_comm, ← div_div, div_self ha.ne', one_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
    neg_sq, neg_div, Real.arctan_neg, show a ^ 2 + 2 * a ^ 2 = 3 * a ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq ha.le, hval,
    Real.arctan_inv_sqrt_three]
  ring

/-- Each of the six faces carries the flux 2π/3; together they give 4π. -/
theorem cubeFlux_eq (a : ℝ) (ha : 0 < a) : cubeFlux a = 4 * Real.pi := by
  have hF : (∫ p in Set.Icc (-a) a ×ˢ Set.Icc (-a) a, faceIntegrand a p.1 p.2) =
      2 * Real.pi / 3 :=
    faceFlux_eq a ha
  have htop : (fun p : ℝ × ℝ => coulombFieldZ p.1 p.2 a) =
      fun p => faceIntegrand a p.1 p.2 := by
    funext p
    rfl
  have hbot : (fun p : ℝ × ℝ => -coulombFieldZ p.1 p.2 (-a)) =
      fun p => faceIntegrand a p.1 p.2 := by
    funext p
    simp only [coulombFieldZ, coulombNorm, faceIntegrand, neg_sq]
    ring
  have hright : (fun p : ℝ × ℝ => coulombFieldX a p.1 p.2) =
      fun p => faceIntegrand a p.1 p.2 := by
    funext p
    simp only [coulombFieldX, coulombNorm, faceIntegrand]
    rw [show a ^ 2 + p.1 ^ 2 + p.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 + a ^ 2 by ring]
  have hleft : (fun p : ℝ × ℝ => -coulombFieldX (-a) p.1 p.2) =
      fun p => faceIntegrand a p.1 p.2 := by
    funext p
    simp only [coulombFieldX, coulombNorm, faceIntegrand, neg_sq]
    rw [show a ^ 2 + p.1 ^ 2 + p.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 + a ^ 2 by ring]
    ring
  have hfront : (fun p : ℝ × ℝ => coulombFieldY p.1 a p.2) =
      fun p => faceIntegrand a p.1 p.2 := by
    funext p
    simp only [coulombFieldY, coulombNorm, faceIntegrand]
    rw [show p.1 ^ 2 + a ^ 2 + p.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 + a ^ 2 by ring]
  have hback : (fun p : ℝ × ℝ => -coulombFieldY p.1 (-a) p.2) =
      fun p => faceIntegrand a p.1 p.2 := by
    funext p
    simp only [coulombFieldY, coulombNorm, faceIntegrand, neg_sq]
    rw [show p.1 ^ 2 + a ^ 2 + p.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 + a ^ 2 by ring]
    ring
  rw [cubeFlux, topFaceFlux, bottomFaceFlux, rightFaceFlux, leftFaceFlux, frontFaceFlux,
    backFaceFlux, htop, hbot, hright, hleft, hfront, hback, hF]
  ring

/-- SI form: with the Coulomb prefactor q/(4π ε₀) of the SI field E = q/(4π ε₀) · r/|r|³,
the flux through the centred cube is q/ε₀. -/
theorem cubeFlux_SI (q ε₀ a : ℝ) (hε : 0 < ε₀) (ha : 0 < a) :
    q / (4 * Real.pi * ε₀) * cubeFlux a = q / ε₀ := by
  rw [cubeFlux_eq a ha]
  field_simp [Real.pi_ne_zero, hε.ne'] <;> ring

end Coelestis.Electromagnetism
