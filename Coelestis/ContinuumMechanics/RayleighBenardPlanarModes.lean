import Coelestis.ContinuumMechanics.RayleighBenardInitialValue
import PDE.Parabolic.Heat.Spectral.L2Cauchy

/-!
# FL-20 · Plane-mode velocity and pressure reconstruction

For one horizontal wavenumber (k>0) and one vertical sine mode (n>0)
in a unit-height layer, arbitrary initial vertical-velocity and temperature
amplitudes generate a divergence-free time-dependent solution of the full
two-component linear Boussinesq equations. The horizontal velocity uses the
cosine vertical mode, and the pressure comes from the buoyancy contribution
to the pressure Poisson equation. The free-slip and fixed-temperature traces
follow from the sine factors at both plates.
-/

set_option autoImplicit false

open scoped NNReal

namespace Coelestis.ContinuumMechanics

/-- The planar Laplacian with horizontal coordinate `x` and vertical coordinate `z`. -/
noncomputable def rayleighPlanarLaplacian (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv (fun y => deriv (fun s => f s z) y) x +
    deriv (fun y => deriv (f x) y) z

private theorem scaled_sin_deriv (a x : ℝ) :
    HasDerivAt (fun y => Real.sin (a * y)) (a * Real.cos (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).sin

private theorem scaled_cos_deriv (a x : ℝ) :
    HasDerivAt (fun y => Real.cos (a * y)) (-(a * Real.sin (a * x))) x := by
  refine ((hasDerivAt_id x).const_mul a).cos.congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

private theorem planar_product_dx (A : ℝ) (X X' Z : ℝ → ℝ)
    (hX : ∀ x, HasDerivAt X (X' x) x) (x z : ℝ) :
    deriv (fun y => A * X y * Z z) x = A * X' x * Z z :=
  (((hX x).const_mul A).mul_const (Z z)).deriv

private theorem planar_product_dz (A : ℝ) (X Z Z' : ℝ → ℝ)
    (hZ : ∀ z, HasDerivAt Z (Z' z) z) (x z : ℝ) :
    deriv (fun y => A * X x * Z y) z = A * X x * Z' z :=
  ((hZ z).const_mul (A * X x)).deriv

private theorem planar_product_laplacian (A k a : ℝ) (X X' Z Z' : ℝ → ℝ)
    (hX : ∀ x, HasDerivAt X (X' x) x) (hZ : ∀ z, HasDerivAt Z (Z' z) z)
    (hXX : ∀ x, HasDerivAt X' (-(k ^ 2) * X x) x)
    (hZZ : ∀ z, HasDerivAt Z' (-(a ^ 2) * Z z) z) (x z : ℝ) :
    rayleighPlanarLaplacian (fun y s => A * X y * Z s) x z =
      -(k ^ 2 + a ^ 2) * (A * X x * Z z) := by
  unfold rayleighPlanarLaplacian
  simp_rw [planar_product_dx A X X' Z hX, planar_product_dz A X Z Z' hZ]
  rw [planar_product_dx A X' _ Z hXX, planar_product_dz A X Z' _ hZZ]
  ring

/-- The time-dependent planar sine mode realizes its prescribed initial amplitudes,
solves the linear momentum, heat and incompressibility equations pointwise, and
satisfies the free isothermal plate conditions. -/
theorem rayleigh_benard_planar_mode_ivp (k Pr Ra W₀ T₀ : ℝ) (hk : 0 < k) (n : ℕ)
    (hn : 0 < n) :
    let a := (n : ℝ) * Real.pi
    let q := k ^ 2 + a ^ 2
    ∃ (W T : ℝ → ℝ), W 0 = W₀ ∧ T 0 = T₀ ∧
      let u := fun (t x z : ℝ) => -(a / k) * W t * Real.sin (k * x) * Real.cos (a * z)
      let w := fun (t x z : ℝ) => W t * Real.cos (k * x) * Real.sin (a * z)
      let θ := fun (t x z : ℝ) => T t * Real.cos (k * x) * Real.sin (a * z)
      let p := fun (t x z : ℝ) => -(a * Pr * Ra / q) * T t * Real.cos (k * x) * Real.cos (a * z)
      (∀ t x z,
        deriv (fun y => u t y z) x + deriv (w t x) z = 0 ∧
        deriv (fun s => u s x z) t =
          -deriv (fun y => p t y z) x + Pr * rayleighPlanarLaplacian (u t) x z ∧
        deriv (fun s => w s x z) t =
          -deriv (p t x) z + Pr * rayleighPlanarLaplacian (w t) x z + Pr * Ra * θ t x z ∧
        deriv (fun s => θ s x z) t = rayleighPlanarLaplacian (θ t) x z + w t x z) ∧
      ∀ t x, w t x 0 = 0 ∧ w t x 1 = 0 ∧ θ t x 0 = 0 ∧ θ t x 1 = 0 ∧
        deriv (u t x) 0 = 0 ∧ deriv (u t x) 1 = 0 := by
  dsimp only
  have ha : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := (n : ℝ) * Real.pi
  let q := k ^ 2 + a ^ 2
  have hq : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg k)
    (sq_pos_of_pos (mul_pos ha Real.pi_pos))
  obtain ⟨W, T, hW₀, hT₀, hODE⟩ := rayleigh_benard_sine_ivp k Pr Ra W₀ T₀ n
  refine ⟨W, T, hW₀, hT₀, ?_⟩
  let S (b : ℝ) := fun y => Real.sin (b * y)
  let C (b : ℝ) := fun y => Real.cos (b * y)
  let u := fun (t x z : ℝ) => -(a / k) * W t * S k x * C a z
  let w := fun (t x z : ℝ) => W t * C k x * S a z
  let θ := fun (t x z : ℝ) => T t * C k x * S a z
  let p := fun (t x z : ℝ) => -(a * Pr * Ra / q) * T t * C k x * C a z
  have hS (b y : ℝ) : HasDerivAt (S b) (b * C b y) y := scaled_sin_deriv b y
  have hC (b y : ℝ) : HasDerivAt (C b) (-(b * S b y)) y := scaled_cos_deriv b y
  have hSS (b y : ℝ) : HasDerivAt (fun s => b * C b s) (-(b ^ 2) * S b y) y :=
    ((hC b y).const_mul b).congr_deriv (by ring)
  have hCC (b y : ℝ) : HasDerivAt (fun s => -(b * S b s)) (-(b ^ 2) * C b y) y :=
    ((hS b y).const_mul b).neg.congr_deriv (by ring)
  have huL (t x z : ℝ) : rayleighPlanarLaplacian (u t) x z = -q * u t x z :=
    planar_product_laplacian _ k a _ _ _ _ (hS k) (hC a) (hSS k) (hCC a) x z
  have hwL (t x z : ℝ) : rayleighPlanarLaplacian (w t) x z = -q * w t x z :=
    planar_product_laplacian _ k a _ _ _ _ (hC k) (hS a) (hCC k) (hSS a) x z
  have hθL (t x z : ℝ) : rayleighPlanarLaplacian (θ t) x z = -q * θ t x z :=
    planar_product_laplacian _ k a _ _ _ _ (hC k) (hS a) (hCC k) (hSS a) x z
  have huZ (t x z : ℝ) : deriv (u t x) z = -(a / k) * W t * S k x * (-(a * S a z)) :=
    planar_product_dz _ _ _ _ (hC a) x z
  constructor
  · intro t x z
    change deriv (fun y => u t y z) x + deriv (w t x) z = 0 ∧
      deriv (fun s => u s x z) t = -deriv (fun y => p t y z) x +
        Pr * rayleighPlanarLaplacian (u t) x z ∧
      deriv (fun s => w s x z) t = -deriv (p t x) z +
        Pr * rayleighPlanarLaplacian (w t) x z + Pr * Ra * θ t x z ∧
      deriv (fun s => θ s x z) t = rayleighPlanarLaplacian (θ t) x z + w t x z
    have htu : deriv (fun s => u s x z) t =
        -(a / k) * (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) * S k x * C a z :=
      ((((hODE t).1.const_mul (-(a / k))).mul_const (S k x)).mul_const (C a z)).deriv
    have htw : deriv (fun s => w s x z) t =
        (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) * C k x * S a z :=
      (((hODE t).1.mul_const (C k x)).mul_const (S a z)).deriv
    have htθ : deriv (fun s => θ s x z) t = (W t - q * T t) * C k x * S a z :=
      (((hODE t).2.mul_const (C k x)).mul_const (S a z)).deriv
    refine ⟨?_, ?_, ?_, ?_⟩
    · change deriv (fun y => -(a / k) * W t * S k y * C a z) x +
        deriv (fun y => W t * C k x * S a y) z = 0
      rw [planar_product_dx _ _ _ _ (hS k), planar_product_dz _ _ _ _ (hS a)]
      field_simp [hk.ne']
      ring
    · rw [htu, huL]
      change _ = -deriv (fun y => -(a * Pr * Ra / q) * T t * C k y * C a z) x + Pr * (-q * u t x z)
      rw [planar_product_dx _ _ _ _ (hC k)]
      dsimp only [u]
      field_simp [hk.ne', hq.ne']
      ring
    · rw [htw, hwL]
      change _ = -deriv (fun y => -(a * Pr * Ra / q) * T t * C k x * C a y) z +
        Pr * (-q * w t x z) + Pr * Ra * θ t x z
      rw [planar_product_dz _ _ _ _ (hC a)]
      dsimp only [w, θ, q]
      field_simp [hq.ne']
      ring
    · rw [htθ, hθL]
      dsimp only [θ, w]
      ring
  · intro t x
    change w t x 0 = 0 ∧ w t x 1 = 0 ∧ θ t x 0 = 0 ∧ θ t x 1 = 0 ∧
      deriv (u t x) 0 = 0 ∧ deriv (u t x) 1 = 0
    have hPlate₀ : S a 0 = 0 := by simp [S]
    have hPlate₁ : S a 1 = 0 := by simp [S, a, Real.sin_nat_mul_pi]
    simp [w, θ, huZ, hPlate₀, hPlate₁]

/-- The physical kinetic weight of a nonzero horizontal Fourier mode accounts for the
longitudinal velocity determined by incompressibility. Its energy estimate is uniform in
the horizontal and vertical frequencies except for the explicit dissipative eigenvalue. -/
theorem rayleigh_benard_kinetic_mode_bound (k Pr Ra : ℝ) (hk : 0 < k)
    (n : ℕ) (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (hODE : ∀ t > 0,
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
      HasDerivAt T (W t - q * T t) t) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    let mass := q / k ^ 2
    ∀ t ≥ 0, mass * W t ^ 2 + T t ^ 2 ≤
      (mass * W 0 ^ 2 + T 0 ^ 2) * Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t) := by
  dsimp only at hODE ⊢
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  let mass := q / k ^ 2
  let b := Pr * Ra * k ^ 2 / q
  let V := fun t => mass * W t ^ 2 + T t ^ 2
  let V' := fun t => -2 * Pr * q * (mass * W t ^ 2) - 2 * q * T t ^ 2 +
    2 * (Pr * Ra + 1) * (W t * T t)
  have hq : 0 < q := by dsimp [q]; positivity
  have hk₂ : 0 < k ^ 2 := sq_pos_of_pos hk
  have hMass : 1 ≤ mass := (le_div_iff₀ hk₂).mpr (by dsimp [q]; nlinarith)
  have hMassPos : 0 ≤ mass := zero_le_one.trans hMass
  have hCouple : mass * b = Pr * Ra := by
    dsimp only [mass, b]
    field_simp [hq.ne', hk.ne']
  have hV' (t : ℝ) (ht : 0 < t) : HasDerivAt V (V' t) t := by
    obtain ⟨hdW, hdT⟩ := hODE t ht
    change HasDerivAt W (-(Pr * q) * W t + b * T t) t at hdW
    change HasDerivAt T (W t - q * T t) t at hdT
    refine (((hdW.pow 2).const_mul mass).add (hdT.pow 2)).congr_deriv ?_
    dsimp only [V']
    linear_combination (2 * W t * T t) * hCouple
  let μ := 2 * min Pr 1 * q - |Pr * Ra + 1|
  have hdiff (t : ℝ) (ht : 0 < t) : V' t ≤ -μ * V t := by
    have hWq : 0 ≤ (Pr - min Pr 1) * q * (mass * W t ^ 2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) hq.le)
        (mul_nonneg hMassPos (sq_nonneg _))
    have hTq : 0 ≤ (1 - min Pr 1) * q * T t ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) hq.le) (sq_nonneg _)
    have hWmass : W t ^ 2 ≤ mass * W t ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hMass
    have hpair : 2 * |W t * T t| ≤ V t := by
      rw [abs_mul]
      dsimp only [V]
      nlinarith [sq_nonneg (|W t| - |T t|), sq_abs (W t), sq_abs (T t)]
    have hcross : 2 * ((Pr * Ra + 1) * (W t * T t)) ≤ |Pr * Ra + 1| * V t := calc
      _ ≤ 2 * |(Pr * Ra + 1) * (W t * T t)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ = |Pr * Ra + 1| * (2 * |W t * T t|) := by rw [abs_mul]; ring
      _ ≤ |Pr * Ra + 1| * V t := mul_le_mul_of_nonneg_left hpair (abs_nonneg _)
    dsimp only [V', μ, V] at hcross ⊢
    nlinarith only [hcross, hWq, hTq]
  have hV : Continuous V := ((hW.pow 2).const_mul mass).add (hT.pow 2)
  intro t ht
  simpa only [show -μ = |Pr * Ra + 1| - 2 * min Pr 1 * q by dsimp [μ]; ring] using
    decay_of_deriv_le V V' μ hV hV' hdiff t ht

/-- The zero-horizontal thermal sector has a classical positive-time temperature and
hydrostatic pressure for every square-integrable temperature profile. Its real
interval (L²) trajectory attains the supplied initial data. -/
theorem rayleigh_benard_horizontal_mean_thermal_ivp (Pr Ra : ℝ) (θ₀ : ℝ → ℝ)
    (hInit : MeasureTheory.MemLp θ₀ 2
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∃ (θ p : ℝ → ℝ → ℝ) (U : ℝ≥0 → MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))),
      ContinuousOn (fun y : ℝ × ℝ => θ y.1 y.2) {y | 0 < y.1} ∧
      (∀ t > 0, ∀ z, DifferentiableAt ℝ (θ t) z ∧
        DifferentiableAt ℝ (deriv (θ t)) z ∧ DifferentiableAt ℝ (fun s => θ s z) t ∧
        HasDerivAt (p t) (Pr * Ra * θ t z) z) ∧
      (∀ t > 0, ∀ z, deriv (fun s => θ s z) t = deriv (deriv (θ t)) z) ∧
      (∀ t > 0, θ t 0 = 0 ∧ θ t 1 = 0) ∧
      Continuous U ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) →
        Filter.EventuallyEq (MeasureTheory.ae
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) (U t) (θ t)) ∧
      U 0 = hInit.toLp θ₀ := by
  obtain ⟨θ, U, _, hCont, hD, _, _, _, hHeat, hPlate, hU, hUt, hU₀, _⟩ :=
    HeatEquation.exists_classical_intervalHeatSolution_of_memLp θ₀ hInit
  let p := fun t z => Pr * Ra * ∫ y in (0 : ℝ)..z, θ t y
  refine ⟨θ, p, U, hCont, ?_, hHeat, hPlate, hU, hUt, hU₀⟩
  intro t ht z
  obtain ⟨hx, hxx, ht'⟩ := hD t ht z
  refine ⟨hx.differentiableAt, hxx.differentiableAt, ht'.differentiableAt, ?_⟩
  have hθ : Continuous (θ t) :=
    continuous_iff_continuousAt.mpr (fun x => (hD t ht x).1.continuousAt)
  have hp := intervalIntegral.integral_hasDerivAt_right (hθ.intervalIntegrable 0 z)
    hθ.aestronglyMeasurable.stronglyMeasurableAtFilter hθ.continuousAt
  exact hp.const_mul (Pr * Ra)

end Coelestis.ContinuumMechanics
