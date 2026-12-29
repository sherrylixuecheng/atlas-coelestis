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
import Coelestis.Electromagnetism.CoulombSphereFluxOffCentre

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

/-- Component `i` of the dimensionless Coulomb field r/|r|³ at `x : Fin 3 → ℝ`. -/
private noncomputable def coulombComp (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  x i / coulombNorm (x 0) (x 1) (x 2) ^ 3

private theorem coulombComp_deriv (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    HasFDerivAt (coulombComp i) (fderiv ℝ (coulombComp i) x) x ∧
      fderiv ℝ (coulombComp i) x (Pi.single i 1) =
        1 / coulombNorm (x 0) (x 1) (x 2) ^ 3 -
          3 * x i ^ 2 / coulombNorm (x 0) (x 1) (x 2) ^ 5 := by
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hr : 0 < coulombNorm (x 0) (x 1) (x 2) := Real.sqrt_pos.mpr hpos
  have hr3 : coulombNorm (x 0) (x 1) (x 2) ^ 3 ≠ 0 := (pow_pos hr 3).ne'
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
    fun j => hasFDerivAt_apply j x
  have hS : HasFDerivAt (fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) _ x :=
    (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  have hN : HasFDerivAt (fun y : Fin 3 → ℝ => coulombNorm (y 0) (y 1) (y 2) ^ 3) _ x :=
    (hS.sqrt hx).pow 3
  have h0 := (hp i).mul ((hasFDerivAt_inv hr3).comp x hN)
  have hfun : ((fun y : Fin 3 → ℝ => y i) * ((fun t : ℝ => t⁻¹) ∘
      (fun y : Fin 3 → ℝ => coulombNorm (y 0) (y 1) (y 2) ^ 3))) = coulombComp i := by
    funext y; simp [coulombComp, div_eq_mul_inv, Function.comp]
  rw [hfun] at h0
  refine ⟨h0.differentiableAt.hasFDerivAt, ?_⟩
  have hv := congrArg (fun L => L (Pi.single i 1)) h0.fderiv
  rw [hv]
  have hsq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    Real.sq_sqrt hpos.le
  have hc : coulombNorm (x 0) (x 1) (x 2) = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := rfl
  have hr' : 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := hr
  fin_cases i <;> simp [hc] <;> field_simp <;> ring_nf

/-- The Coulomb field is divergence free away from the charge. -/
private theorem coulomb_div_eq_zero {x : Fin 3 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (coulombComp i) x (Pi.single i 1) = 0 := by
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hr : 0 < coulombNorm (x 0) (x 1) (x 2) := Real.sqrt_pos.mpr hpos
  have hsq : coulombNorm (x 0) (x 1) (x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    Real.sq_sqrt hpos.le
  rw [Fin.sum_univ_three, (coulombComp_deriv 0 hx).2, (coulombComp_deriv 1 hx).2,
    (coulombComp_deriv 2 hx).2]
  field_simp
  linear_combination 3 * hsq

/-- A box integral over `Fin 2 → ℝ` of a function continuous on the box is the
iterated interval integral. -/
private theorem setIntegral_Icc_fin_two (g : (Fin 2 → ℝ) → ℝ) {a b : Fin 2 → ℝ} (hle : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ∫ y in Icc a b, g y = ∫ u in a 0..b 0, ∫ v in a 1..b 1, g ![u, v] := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e.symm ⁻¹' Icc a b = Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1) := by
    ext p
    simp [e, MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two, Prod.le_def]
  have hsymm : ∀ p : ℝ × ℝ, e.symm p = ![p.1, p.2] := by
    intro p; ext j; fin_cases j <;> rfl
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding g, hpre]
  simp only [hsymm]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => g ![p.1, p.2])
      (Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1)) := by
    refine hg.comp (by fun_prop) ?_
    intro p hp
    simp only [mem_prod, mem_Icc] at hp
    simp [Pi.le_def, Fin.forall_fin_two, hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hint := hcont.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint,
    intervalIntegral.integral_of_le (hle 0), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  rw [intervalIntegral.integral_of_le (hle 1), ← integral_Icc_eq_integral_Ioc]

private theorem continuousAt_coulombComp (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) : ContinuousAt (coulombComp i) x :=
  (coulombComp_deriv i hx).1.continuousAt

/-- **Zero flux through a charge-free box.** If the closed box contains no point
of the charge, the outward flux of r/|r|³ through its boundary vanishes
(divergence theorem, `div (r/|r|³) = 0` off the charge). -/
theorem boxFlux_eq_zero {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hfree : ∀ x y z, x ∈ Icc a₀ b₀ → y ∈ Icc a₁ b₁ → z ∈ Icc a₂ b₂ →
      x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = 0 := by
  let a : Fin 3 → ℝ := ![a₀, a₁, a₂]
  let b : Fin 3 → ℝ := ![b₀, b₁, b₂]
  have hle : a ≤ b := by
    intro j; fin_cases j <;> simp [a, b, h₀, h₁, h₂]
  have hS : ∀ x ∈ Icc a b, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    intro x hx
    exact hfree _ _ _ ⟨hx.1 0, hx.2 0⟩ ⟨hx.1 1, hx.2 1⟩ ⟨hx.1 2, hx.2 2⟩
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) a b hle coulombComp
    (fun i x => fderiv ℝ (coulombComp i) x) ∅ countable_empty
    (fun i x hx => (continuousAt_coulombComp i (hS x hx)).continuousWithinAt)
    (fun x hx i => (coulombComp_deriv i (hS x ⟨fun j => (hx.1 j (mem_univ j)).1.le,
      fun j => (hx.1 j (mem_univ j)).2.le⟩)).1)
    ((integrableOn_zero).congr_fun (fun x hx => (coulomb_div_eq_zero (hS x hx)).symm)
      measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => coulomb_div_eq_zero (hS x hx)),
    integral_zero] at hdiv
  have hface : ∀ (i : Fin 3) (c : ℝ), c ∈ Icc (a i) (b i) →
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), coulombComp i (i.insertNth c y) =
        ∫ u in (a ∘ i.succAbove) 0..(b ∘ i.succAbove) 0,
          ∫ v in (a ∘ i.succAbove) 1..(b ∘ i.succAbove) 1, coulombComp i (i.insertNth c ![u, v]) := by
    intro i c hc
    refine setIntegral_Icc_fin_two _ (fun j => hle _) ?_
    refine ContinuousOn.comp (g := coulombComp i) (fun x hx => (continuousAt_coulombComp i
      (hS x hx)).continuousWithinAt) (by fun_prop) ?_
    intro y hy
    exact Fin.insertNth_mem_Icc.mpr ⟨hc, hy⟩
  have hb : ∀ i, b i ∈ Icc (a i) (b i) := fun i => ⟨hle i, le_rfl⟩
  have ha : ∀ i, a i ∈ Icc (a i) (b i) := fun i => ⟨le_rfl, hle i⟩
  rw [Fin.sum_univ_three, hface 0 _ (hb 0), hface 0 _ (ha 0), hface 1 _ (hb 1), hface 1 _ (ha 1),
    hface 2 _ (hb 2), hface 2 _ (ha 2)] at hdiv
  have i0 : ∀ c u v : ℝ, (0 : Fin 3).insertNth c ![u, v] = ![c, u, v] := by
    intro c u v; ext j; fin_cases j <;> rfl
  have i1 : ∀ c u v : ℝ, (1 : Fin 3).insertNth c ![u, v] = ![u, c, v] := by
    intro c u v; ext j; fin_cases j <;> rfl
  have i2 : ∀ c u v : ℝ, (2 : Fin 3).insertNth c ![u, v] = ![u, v, c] := by
    intro c u v; ext j; fin_cases j <;> rfl
  have s00 : (Fin.succAbove (0 : Fin 3) 0) = 1 := rfl
  have s01 : (Fin.succAbove (0 : Fin 3) 1) = 2 := rfl
  have s10 : (Fin.succAbove (1 : Fin 3) 0) = 0 := rfl
  have s11 : (Fin.succAbove (1 : Fin 3) 1) = 2 := rfl
  have s20 : (Fin.succAbove (2 : Fin 3) 0) = 0 := rfl
  have s21 : (Fin.succAbove (2 : Fin 3) 1) = 1 := rfl
  simp only [i0, i1, i2, Function.comp_apply, s00, s01, s10, s11, s20, s21] at hdiv
  simp [a, b, boxFlux, coulombComp, coulombFieldX, coulombFieldY, coulombFieldZ] at hdiv ⊢
  linarith

private theorem sq_sum_pos_of_ne {c : ℝ} (hc : c ≠ 0) (u v : ℝ) : 0 < c ^ 2 + u ^ 2 + v ^ 2 := by
  have := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  positivity

private theorem continuous_fieldX {c : ℝ} (hc : c ≠ 0) :
    Continuous (Function.uncurry fun u v => coulombFieldX c u v) := by
  show Continuous fun p : ℝ × ℝ => coulombFieldX c p.1 p.2
  simp only [coulombFieldX, coulombNorm]
  refine Continuous.div (by fun_prop) ((Real.continuous_sqrt.comp (by fun_prop)).pow 3) fun p => ?_
  exact (pow_pos (Real.sqrt_pos.mpr (sq_sum_pos_of_ne hc p.1 p.2)) 3).ne'

private theorem continuous_fieldY {c : ℝ} (hc : c ≠ 0) :
    Continuous (Function.uncurry fun u v => coulombFieldY u c v) := by
  show Continuous fun p : ℝ × ℝ => coulombFieldY p.1 c p.2
  simp only [coulombFieldY, coulombNorm]
  refine Continuous.div (by fun_prop) ((Real.continuous_sqrt.comp (by fun_prop)).pow 3) fun p => ?_
  have h := sq_sum_pos_of_ne hc p.1 p.2
  exact (pow_pos (Real.sqrt_pos.mpr (by linarith)) 3).ne'

private theorem continuous_fieldZ {c : ℝ} (hc : c ≠ 0) :
    Continuous (Function.uncurry fun u v => coulombFieldZ u v c) := by
  show Continuous fun p : ℝ × ℝ => coulombFieldZ p.1 p.2 c
  simp only [coulombFieldZ, coulombNorm]
  refine Continuous.div (by fun_prop) ((Real.continuous_sqrt.comp (by fun_prop)).pow 3) fun p => ?_
  have h := sq_sum_pos_of_ne hc p.1 p.2
  exact (pow_pos (Real.sqrt_pos.mpr (by linarith)) 3).ne'

private theorem split_outer (φ : ℝ → ℝ → ℝ) (hφ : Continuous (Function.uncurry φ))
    (a b c d m : ℝ) :
    ∫ u in a..b, ∫ v in c..d, φ u v =
      (∫ u in a..m, ∫ v in c..d, φ u v) + ∫ u in m..b, ∫ v in c..d, φ u v := by
  have hG : Continuous fun u => ∫ v in c..d, φ u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ c d
  exact (intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _)).symm

private theorem split_inner (φ : ℝ → ℝ → ℝ) (hφ : Continuous (Function.uncurry φ))
    (a b c d m : ℝ) :
    ∫ u in a..b, ∫ v in c..d, φ u v =
      (∫ u in a..b, ∫ v in c..m, φ u v) + ∫ u in a..b, ∫ v in m..d, φ u v := by
  have hrow : ∀ u, Continuous (φ u) := fun u => hφ.comp (Continuous.prodMk_right u)
  rw [← intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ c m).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ m d).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact (intervalIntegral.integral_add_adjacent_intervals ((hrow u).intervalIntegrable _ _)
    ((hrow u).intervalIntegrable _ _)).symm

/-- Splitting a box by the plane `x = c` adds the fluxes (the shared face cancels). -/
theorem boxFlux_split_x {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (c : ℝ) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = boxFlux a₀ a₁ a₂ c b₁ b₂ + boxFlux c a₁ a₂ b₀ b₁ b₂ := by
  have e1 := split_outer _ (continuous_fieldY hb₁) a₀ b₀ a₂ b₂ c
  have e2 := split_outer _ (continuous_fieldY ha₁) a₀ b₀ a₂ b₂ c
  have e3 := split_outer _ (continuous_fieldZ hb₂) a₀ b₀ a₁ b₁ c
  have e4 := split_outer _ (continuous_fieldZ ha₂) a₀ b₀ a₁ b₁ c
  rw [boxFlux, boxFlux, boxFlux, e1, e2, e3, e4]
  ring

/-- Splitting a box by the plane `y = c` adds the fluxes. -/
theorem boxFlux_split_y {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (c : ℝ) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = boxFlux a₀ a₁ a₂ b₀ c b₂ + boxFlux a₀ c a₂ b₀ b₁ b₂ := by
  have e1 := split_outer _ (continuous_fieldX hb₀) a₁ b₁ a₂ b₂ c
  have e2 := split_outer _ (continuous_fieldX ha₀) a₁ b₁ a₂ b₂ c
  have e3 := split_inner _ (continuous_fieldZ hb₂) a₀ b₀ a₁ b₁ c
  have e4 := split_inner _ (continuous_fieldZ ha₂) a₀ b₀ a₁ b₁ c
  rw [boxFlux, boxFlux, boxFlux, e1, e2, e3, e4]
  ring

/-- Splitting a box by the plane `z = c` adds the fluxes. -/
theorem boxFlux_split_z {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (c : ℝ) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = boxFlux a₀ a₁ a₂ b₀ b₁ c + boxFlux a₀ a₁ c b₀ b₁ b₂ := by
  have e1 := split_inner _ (continuous_fieldX hb₀) a₁ b₁ a₂ b₂ c
  have e2 := split_inner _ (continuous_fieldX ha₀) a₁ b₁ a₂ b₂ c
  have e3 := split_inner _ (continuous_fieldY hb₁) a₀ b₀ a₂ b₂ c
  have e4 := split_inner _ (continuous_fieldY ha₁) a₀ b₀ a₂ b₂ c
  rw [boxFlux, boxFlux, boxFlux, e1, e2, e3, e4]
  ring

private theorem setIntegral_prod_Icc (φ : ℝ → ℝ → ℝ) (hφ : Continuous (Function.uncurry φ))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ p in Icc a b ×ˢ Icc c d, φ p.1 p.2 = ∫ u in a..b, ∫ v in c..d, φ u v := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc a b ×ˢ Icc c d) :=
    hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]

/-- The centred-cube flux of EL-77 is the box flux of `[-a, a]³`. -/
theorem boxFlux_cube {a : ℝ} (ha : 0 < a) : boxFlux (-a) (-a) (-a) a a a = cubeFlux a := by
  have hn : -a ≤ a := by linarith
  have e1 := setIntegral_prod_Icc _ (continuous_fieldZ ha.ne') hn hn
  have e2 := setIntegral_prod_Icc (fun u v => -coulombFieldZ u v (-a))
    (continuous_fieldZ (neg_ne_zero.mpr ha.ne')).neg hn hn
  have e3 := setIntegral_prod_Icc _ (continuous_fieldX ha.ne') hn hn
  have e4 := setIntegral_prod_Icc (fun u v => -coulombFieldX (-a) u v)
    (continuous_fieldX (neg_ne_zero.mpr ha.ne')).neg hn hn
  have e5 := setIntegral_prod_Icc _ (continuous_fieldY ha.ne') hn hn
  have e6 := setIntegral_prod_Icc (fun u v => -coulombFieldY u (-a) v)
    (continuous_fieldY (neg_ne_zero.mpr ha.ne')).neg hn hn
  rw [cubeFlux, topFaceFlux, bottomFaceFlux, rightFaceFlux, leftFaceFlux, frontFaceFlux,
    backFaceFlux, e1, e2, e3, e4, e5, e6, boxFlux]
  simp only [intervalIntegral.integral_neg]
  ring

/-- **Gauss flux through any box enclosing a point charge.** For a box
`[a₀, b₀] × [a₁, b₁] × [a₂, b₂]` with the unit charge at the origin in its interior,
the outward flux of r/|r|³ is `4π`. -/
theorem boxFlux_eq_four_pi {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (ha₁ : a₁ < 0) (hb₁ : 0 < b₁) (ha₂ : a₂ < 0) (hb₂ : 0 < b₂) :
    boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = 4 * Real.pi := by
  set ε := min (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂) / 2 with hε
  have hpos : 0 < ε := by
    simp only [hε]
    apply half_pos
    simp only [lt_min_iff]
    exact ⟨⟨⟨by linarith, hb₀⟩, ⟨by linarith, hb₁⟩⟩, ⟨by linarith, hb₂⟩⟩
  have l0 : ε < -a₀ := by
    have := min_le_left (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂)
    have := min_le_left (min (-a₀) b₀) (min (-a₁) b₁)
    have := min_le_left (-a₀) b₀
    linarith
  have u0 : ε < b₀ := by
    have := min_le_left (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂)
    have := min_le_left (min (-a₀) b₀) (min (-a₁) b₁)
    have := min_le_right (-a₀) b₀
    linarith
  have l1 : ε < -a₁ := by
    have := min_le_left (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂)
    have := min_le_right (min (-a₀) b₀) (min (-a₁) b₁)
    have := min_le_left (-a₁) b₁
    linarith
  have u1 : ε < b₁ := by
    have := min_le_left (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂)
    have := min_le_right (min (-a₀) b₀) (min (-a₁) b₁)
    have := min_le_right (-a₁) b₁
    linarith
  have l2 : ε < -a₂ := by
    have := min_le_right (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂)
    have := min_le_left (-a₂) b₂
    linarith
  have u2 : ε < b₂ := by
    have := min_le_right (min (min (-a₀) b₀) (min (-a₁) b₁)) (min (-a₂) b₂)
    have := min_le_right (-a₂) b₂
    linarith
  have hε0 : ε ≠ 0 := hpos.ne'
  have hnε0 : -ε ≠ 0 := neg_ne_zero.mpr hε0
  have free_neg : ∀ {t lo hi : ℝ}, hi < 0 → t ∈ Icc lo hi → t ≠ 0 :=
    fun h ht => (lt_of_le_of_lt ht.2 h).ne
  have free_pos : ∀ {t lo hi : ℝ}, 0 < lo → t ∈ Icc lo hi → t ≠ 0 :=
    fun h ht => (lt_of_lt_of_le h ht.1).ne'
  have sq0 : ∀ {x y z : ℝ}, x ≠ 0 → x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 :=
    fun h => (sq_sum_pos_of_ne h _ _).ne'
  have sq1 : ∀ {x y z : ℝ}, y ≠ 0 → x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := fun {x y z} h => by
    have := sq_sum_pos_of_ne h x z; intro h'; linarith
  have sq2 : ∀ {x y z : ℝ}, z ≠ 0 → x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := fun {x y z} h => by
    have := sq_sum_pos_of_ne h x y; intro h'; linarith
  have Hx1 := boxFlux_split_x (a₀ := a₀) (b₀ := b₀) (-ε) ha₁.ne hb₁.ne' ha₂.ne hb₂.ne'
  have Hx2 := boxFlux_split_x (a₀ := -ε) (b₀ := b₀) ε ha₁.ne hb₁.ne' ha₂.ne hb₂.ne'
  have Zx1 : boxFlux a₀ a₁ a₂ (-ε) b₁ b₂ = 0 := boxFlux_eq_zero (by linarith) (by linarith)
    (by linarith) fun x y z hx _ _ => sq0 (free_neg (by linarith : -ε < 0) hx)
  have Zx2 : boxFlux ε a₁ a₂ b₀ b₁ b₂ = 0 := boxFlux_eq_zero (by linarith) (by linarith)
    (by linarith) fun x y z hx _ _ => sq0 (free_pos hpos hx)
  have Hy1 := boxFlux_split_y (a₀ := -ε) (b₀ := ε) (a₁ := a₁) (b₁ := b₁) (-ε) hnε0 hε0
    ha₂.ne hb₂.ne'
  have Hy2 := boxFlux_split_y (a₀ := -ε) (b₀ := ε) (a₁ := -ε) (b₁ := b₁) ε hnε0 hε0
    ha₂.ne hb₂.ne'
  have Zy1 : boxFlux (-ε) a₁ a₂ ε (-ε) b₂ = 0 := boxFlux_eq_zero (by linarith) (by linarith)
    (by linarith) fun x y z _ hy _ => sq1 (free_neg (by linarith : -ε < 0) hy)
  have Zy2 : boxFlux (-ε) ε a₂ ε b₁ b₂ = 0 := boxFlux_eq_zero (by linarith) (by linarith)
    (by linarith) fun x y z _ hy _ => sq1 (free_pos hpos hy)
  have Hz1 := boxFlux_split_z (a₀ := -ε) (b₀ := ε) (a₁ := -ε) (b₁ := ε) (a₂ := a₂) (b₂ := b₂)
    (-ε) hnε0 hε0 hnε0 hε0
  have Hz2 := boxFlux_split_z (a₀ := -ε) (b₀ := ε) (a₁ := -ε) (b₁ := ε) (a₂ := -ε) (b₂ := b₂)
    ε hnε0 hε0 hnε0 hε0
  have Zz1 : boxFlux (-ε) (-ε) a₂ ε ε (-ε) = 0 := boxFlux_eq_zero (by linarith) (by linarith)
    (by linarith) fun x y z _ _ hz => sq2 (free_neg (by linarith : -ε < 0) hz)
  have Zz2 : boxFlux (-ε) (-ε) ε ε ε b₂ = 0 := boxFlux_eq_zero (by linarith) (by linarith)
    (by linarith) fun x y z _ _ hz => sq2 (free_pos hpos hz)
  rw [Hx1, Hx2, Zx1, Zx2, Hy1, Hy2, Zy1, Zy2, Hz1, Hz2, Zz1, Zz2, boxFlux_cube hpos,
    cubeFlux_eq ε hpos]
  ring

/-- SI form: with the prefactor q/(4π ε₀), the flux through any box enclosing
the charge is q/ε₀. -/
theorem boxFlux_SI (q ε₀ : ℝ) (hε₀ : 0 < ε₀) {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (ha₀ : a₀ < 0)
    (hb₀ : 0 < b₀) (ha₁ : a₁ < 0) (hb₁ : 0 < b₁) (ha₂ : a₂ < 0) (hb₂ : 0 < b₂) :
    q / (4 * Real.pi * ε₀) * boxFlux a₀ a₁ a₂ b₀ b₁ b₂ = q / ε₀ := by
  rw [boxFlux_eq_four_pi ha₀ hb₀ ha₁ hb₁ ha₂ hb₂]
  field_simp [Real.pi_ne_zero, hε₀.ne']

end Coelestis.Electromagnetism
