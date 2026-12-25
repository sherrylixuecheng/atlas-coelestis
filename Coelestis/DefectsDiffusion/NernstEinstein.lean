import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Coelestis.ContinuumMechanics.StokesSphereTraction

/-!
# Nernst–Einstein relation σ = n q² D / kT (DD-01)

One species of mobile charge carriers with charge `q ≠ 0` moves in one dimension through a
medium at temperature `T > 0` (Boltzmann constant `k > 0`). Two transport coefficients describe
it: the diffusion coefficient `D` of Fick's law and the absolute (mechanical) mobility `B`, the
drift velocity per unit force, so that in an electric field `E` the drift velocity is
`v = B q E`. The particle flux in a potential `φ(x)` (field `E = −φ'`) is the drift–diffusion
(Nernst–Planck) flux

  `J(x) = −D n'(x) + B n(x) q (−φ'(x))`.

**Einstein relation from zero flux.** In thermal equilibrium the carriers have the Boltzmann
profile `n(x) = n₀ exp(−q φ(x)/kT)`. For a uniform field (linear potential `φ(x) = −E x`,
`E ≠ 0`), this profile carries zero flux everywhere if and only if `D = B k T`
(`zeroFlux_iff_einstein`). Writing the electrical mobility as `u = q B`, this is `u = q D/kT`.

**Nernst–Einstein relation.** For a uniform carrier concentration `n` the electric current
density is `j = q n v = q n B q E`. Under the Einstein relation this equals `σ E` with
`σ = n q² D / (k T)` (`driftCurrent_eq_nernstEinstein`); chaining the two results, zero flux
of the Boltzmann profile in any one non-zero field fixes `σ` for every field
(`driftCurrent_eq_nernstEinstein_of_zeroFlux`). Conversely a measured drift conductivity
`σ = n q² B` gives the diffusion coefficient `D = σ k T / (n q²)` (`diffusivity_of_conductivity`).

**General potential and Stokes–Einstein.** In any differentiable potential `φ` whose field is
non-zero at one point, the Boltzmann profile carries zero flux if and only if `D = B k T`
(`zeroFlux_iff_einstein_of_potential`); with charge `1` and `φ = V` this is the Einstein relation
for a mechanical mobility `B` in a potential energy `V` (PS-05). A sphere of radius `a` dragged
through a fluid of viscosity `η` at constant velocity has the mobility `B = 1/(6 π η a)` by force
balance against the explicit Stokes flow of FL-06, so zero flux gives the Stokes–Einstein
coefficient `D = k T/(6 π η a)` (`stokesEinstein_of_zeroFlux`).

Assumptions (all explicit): one carrier species, non-interacting (dilute) carriers so that the
equilibrium profile is Boltzmann, linear response (mobility independent of field), one spatial
dimension (isotropic medium), constant `D` and `B`.

Not covered: the Haven ratio and correlation factor between tracer and charge diffusivities
(the `D` here is the charge or "conductivity" diffusion coefficient), several carrier species
(σ is then a sum), concentration-dependent `D` and activity corrections, AC response, the
mean square displacement `2 D t`, and the microscopic justification of the Boltzmann profile
(it is the hypothesis of the zero-flux steps).

Proof sketch: `n' = n · qE/(kT)`, so `J = n q E (B − D/(kT))`, which vanishes iff
`D = B k T` since `n, q, E ≠ 0`; the rest is algebra. In a general potential the same factorisation
`J = n q (−φ') (B − D/(kT))` is evaluated at a point where `φ' ≠ 0`.

Catalogue id: DD-01 (depends on PS-05, the Einstein relation `D = B k T` for a mechanical
mobility, imported from FormalChem in its harmonic-trap form).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- Drift–diffusion (Nernst–Planck) particle flux of carriers of charge `q` with diffusion
coefficient `D` and absolute mobility `B` (drift velocity per unit force), for a concentration
profile `n` in an electric potential `φ`. -/
noncomputable def particleFlux (D B q : ℝ) (n φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * deriv n x + B * n x * (q * -(deriv φ x))

/-- Boltzmann concentration profile `n₀ exp(−q φ(x)/kT)` in the potential `φ`. -/
noncomputable def boltzmannProfile (n₀ q k T : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  n₀ * Real.exp (-(q * φ x) / (k * T))

/-- Electric potential of a uniform field `E`: `φ(x) = −E x`. -/
def uniformFieldPotential (E : ℝ) (x : ℝ) : ℝ := -E * x

/-- Nernst–Einstein conductivity `n q² D / (k T)`. -/
noncomputable def nernstEinsteinConductivity (n q D k T : ℝ) : ℝ :=
  n * q ^ 2 * D / (k * T)

/-- Electric current density `j = q n v` carried by a uniform concentration `n` drifting with
velocity `v = B q E`. -/
def driftCurrent (n q B E : ℝ) : ℝ := q * n * (B * (q * E))

theorem hasDerivAt_boltzmannProfile_uniform (n₀ q k T E x : ℝ) :
    HasDerivAt (boltzmannProfile n₀ q k T (uniformFieldPotential E))
      (boltzmannProfile n₀ q k T (uniformFieldPotential E) x * (q * E / (k * T))) x := by
  have hlin : HasDerivAt (fun y : ℝ => -(q * (-E * y)) / (k * T)) (q * E / (k * T)) x := by
    have h := (hasDerivAt_id x).const_mul (q * E / (k * T))
    rw [mul_one] at h
    convert h using 1
    funext y
    simp only [id]
    ring
  have h := (hlin.exp).const_mul n₀
  unfold boltzmannProfile uniformFieldPotential
  convert h using 1
  ring

/-- DD-01.1. The Boltzmann profile in a uniform non-zero field carries zero drift–diffusion
flux everywhere if and only if the Einstein relation `D = B k T` holds. -/
theorem zeroFlux_iff_einstein {n₀ q k T E D B : ℝ} (hk : 0 < k) (hT : 0 < T) (hn₀ : 0 < n₀)
    (hq : q ≠ 0) (hE : E ≠ 0) :
    (∀ x, particleFlux D B q (boltzmannProfile n₀ q k T (uniformFieldPotential E))
      (uniformFieldPotential E) x = 0) ↔ D = B * k * T := by
  have hkT : k * T ≠ 0 := (mul_pos hk hT).ne'
  have hφ : ∀ x, deriv (uniformFieldPotential E) x = -E := by
    intro x
    have : HasDerivAt (uniformFieldPotential E) (-E) x := by
      unfold uniformFieldPotential
      simpa using (hasDerivAt_id x).const_mul (-E)
    exact this.deriv
  have hflux : ∀ x, particleFlux D B q (boltzmannProfile n₀ q k T (uniformFieldPotential E))
      (uniformFieldPotential E) x =
      boltzmannProfile n₀ q k T (uniformFieldPotential E) x * (q * E) * (B - D / (k * T)) := by
    intro x
    unfold particleFlux
    rw [(hasDerivAt_boltzmannProfile_uniform n₀ q k T E x).deriv, hφ]
    field_simp
    ring
  have hpos : ∀ x, 0 < boltzmannProfile n₀ q k T (uniformFieldPotential E) x := fun x =>
    mul_pos hn₀ (Real.exp_pos _)
  constructor
  · intro h
    have h0 := h 0
    rw [hflux] at h0
    have hne : boltzmannProfile n₀ q k T (uniformFieldPotential E) 0 * (q * E) ≠ 0 :=
      mul_ne_zero (hpos 0).ne' (mul_ne_zero hq hE)
    have := (mul_eq_zero.mp h0).resolve_left hne
    rw [sub_eq_zero, eq_div_iff hkT] at this
    rw [← this]; ring
  · intro hD x
    rw [hflux, hD]
    field_simp
    ring

/-- DD-01.2. Under the Einstein relation `D = B k T`, the drift current density of a uniform
carrier concentration is `σ E` with the Nernst–Einstein conductivity `σ = n q² D / (k T)`. -/
theorem driftCurrent_eq_nernstEinstein {n q k T D B E : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hEinstein : D = B * k * T) :
    driftCurrent n q B E = nernstEinsteinConductivity n q D k T * E := by
  have hkT : k * T ≠ 0 := (mul_pos hk hT).ne'
  unfold driftCurrent nernstEinsteinConductivity
  rw [hEinstein]
  field_simp

/-- DD-01.3. If the Boltzmann profile carries zero flux in some uniform non-zero field `E₀`, then
in every field `E` a uniform concentration `n` carries the drift current `σ E` with
`σ = n q² D / (k T)`. -/
theorem driftCurrent_eq_nernstEinstein_of_zeroFlux {n₀ n q k T E₀ D B : ℝ} (hk : 0 < k)
    (hT : 0 < T) (hn₀ : 0 < n₀) (hq : q ≠ 0) (hE₀ : E₀ ≠ 0)
    (hZero : ∀ x, particleFlux D B q (boltzmannProfile n₀ q k T (uniformFieldPotential E₀))
      (uniformFieldPotential E₀) x = 0) (E : ℝ) :
    driftCurrent n q B E = nernstEinsteinConductivity n q D k T * E :=
  driftCurrent_eq_nernstEinstein hk hT ((zeroFlux_iff_einstein hk hT hn₀ hq hE₀).mp hZero)

/-- DD-01.4. Inverse direction: if the measured conductivity is the drift conductivity
`σ = n q² B` and the Einstein relation holds, the diffusion coefficient is
`D = σ k T / (n q²)`. -/
theorem diffusivity_of_conductivity {n q k T D B σ : ℝ} (hn : 0 < n) (hq : q ≠ 0)
    (hEinstein : D = B * k * T) (hσ : σ = n * q ^ 2 * B) :
    D = σ * k * T / (n * q ^ 2) := by
  have hnq : n * q ^ 2 ≠ 0 := mul_ne_zero hn.ne' (pow_ne_zero 2 hq)
  rw [hσ, hEinstein]
  field_simp

/-- Derivative of the Boltzmann profile in a differentiable potential `φ`. -/
theorem hasDerivAt_boltzmannProfile {n₀ q k T : ℝ} {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (x : ℝ) :
    HasDerivAt (boltzmannProfile n₀ q k T φ)
      (boltzmannProfile n₀ q k T φ x * (-(q * deriv φ x) / (k * T))) x := by
  have hlin : HasDerivAt (fun y => -(q * φ y) / (k * T)) (-(q * deriv φ x) / (k * T)) x :=
    (((hφ x).hasDerivAt.const_mul q).neg).div_const (k * T)
  have h := hlin.exp.const_mul n₀
  unfold boltzmannProfile
  convert h using 1
  ring

/-- DD-01.7. Einstein relation in a general potential. In a differentiable potential `φ` whose
field `−φ'` is non-zero at some point, the Boltzmann profile `n₀ exp(−q φ/kT)` carries zero
drift–diffusion flux everywhere if and only if `D = B k T`. With `q = 1` and `φ = V` this is the
Einstein relation for a particle of mechanical mobility `B` in a potential energy `V`.
The hypothesis `hField` cannot be dropped: in a constant potential the flux vanishes for every
`D`. -/
theorem zeroFlux_iff_einstein_of_potential {n₀ q k T D B : ℝ} {φ : ℝ → ℝ} (hk : 0 < k)
    (hT : 0 < T) (hn₀ : 0 < n₀) (hq : q ≠ 0) (hφ : Differentiable ℝ φ)
    (hField : ∃ x, deriv φ x ≠ 0) :
    (∀ x, particleFlux D B q (boltzmannProfile n₀ q k T φ) φ x = 0) ↔ D = B * k * T := by
  have hkT : k * T ≠ 0 := (mul_pos hk hT).ne'
  have hflux : ∀ x, particleFlux D B q (boltzmannProfile n₀ q k T φ) φ x =
      boltzmannProfile n₀ q k T φ x * (q * -(deriv φ x)) * (B - D / (k * T)) := by
    intro x
    unfold particleFlux
    rw [(hasDerivAt_boltzmannProfile hφ x).deriv]
    ring
  have hpos : ∀ x, 0 < boltzmannProfile n₀ q k T φ x := fun x =>
    mul_pos hn₀ (Real.exp_pos _)
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hField
    have h0 := h x₀
    rw [hflux] at h0
    have hne : boltzmannProfile n₀ q k T φ x₀ * (q * -(deriv φ x₀)) ≠ 0 :=
      mul_ne_zero (hpos x₀).ne' (mul_ne_zero hq (neg_ne_zero.mpr hx₀))
    have hzero := (mul_eq_zero.mp h0).resolve_left hne
    rw [sub_eq_zero, eq_div_iff hkT] at hzero
    rw [← hzero]; ring
  · intro hD x
    rw [hflux, hD, show B * k * T / (k * T) = B by
      rw [mul_assoc, mul_div_assoc, div_self hkT, mul_one], sub_self, mul_zero]

/-- DD-01.8. Stokes–Einstein relation. A sphere of radius `a > 0` in a fluid of viscosity
`η > 0` is pulled by a force `F ≠ 0` along the first axis and drifts at the velocity `B F`.
In the rest frame of the sphere the fluid streams past it at `−B F`, and the force balance
`hBalance` says that the applied force and the fluid force of the explicit Stokes flow (FL-06)
sum to zero; this fixes the mobility `B = 1/(6 π η a)`. If in addition the Boltzmann density in
a potential energy `V` with a non-zero force somewhere carries zero flux, then
`D = k T / (6 π η a)`. -/
theorem stokesEinstein_of_zeroFlux {n₀ k T D B η a F : ℝ} {V : ℝ → ℝ} (hk : 0 < k)
    (hT : 0 < T) (hn₀ : 0 < n₀) (hη : 0 < η) (ha : 0 < a) (hF : F ≠ 0)
    (hBalance : F + ContinuumMechanics.stokesSphereForce a η (-(B * F)) ![1, 0, 0] 0 = 0)
    (hV : Differentiable ℝ V) (hField : ∃ x, deriv V x ≠ 0)
    (hZero : ∀ x, particleFlux D B 1 (boltzmannProfile n₀ 1 k T V) V x = 0) :
    D = k * T / (6 * Real.pi * η * a) := by
  have hD := (zeroFlux_iff_einstein_of_potential hk hT hn₀ one_ne_zero hV hField).mp hZero
  rw [ContinuumMechanics.stokes_sphere_cartesian_drag a η _ _ 0 ha] at hBalance
  have he : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
  rw [he] at hBalance
  have h6 : 6 * Real.pi * η * a ≠ 0 := by positivity
  have hprod : F * (1 - 6 * Real.pi * η * a * B) = 0 := by linear_combination hBalance
  have h1 : 1 - 6 * Real.pi * η * a * B = 0 := (mul_eq_zero.mp hprod).resolve_left hF
  rw [hD, eq_div_iff h6]
  linear_combination (-(k * T)) * h1

end Coelestis.DefectsDiffusion
