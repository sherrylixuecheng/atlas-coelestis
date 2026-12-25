import Coelestis.Plasma.VlasovPhaseSpaceConservation
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# PL-05 · Tests for the `d`-dimensional Vlasov conservation laws

* Witness (phase-space theorems): in `d = 1` with the harmonic force `E(t, x) = -x`, the
  stationary distribution `f(t, x, v) = b(x² + v²)`, with `b` a smooth bump supported in
  `[-2, 2]`, is `C¹`, compactly supported and solves the Vlasov equation; the mass, Casimir and
  kinetic-energy theorems apply to it.
* Witness (self-consistent energy and momentum): the stationary well solution
  `f = γ(v²/2 - β(x))`, `φ = -β`, `n₀ = ρ + Δφ` (nonzero, compactly supported) satisfies every
  hypothesis of `vlasov_poisson_energy_conserved` and `vlasov_poisson_momentum_balance`; the
  vacuum is checked as well.
* Witness (torus `𝕋¹ × ℝ`): the free-streaming solution `f = β(v) cos(2π(x - v t))` with
  `E = 0` is time-dependent, periodic, `C¹` and vanishes for `|v| > 2`; the torus mass,
  Casimir and kinetic-energy theorems apply to it, and `f(0, 0, 0) = 1`.
* Witness (torus Vlasov–Poisson, uniform background): `f = β(v)`, `φ = 0`, `n̄ = ∫ β`
  satisfies `vlasov_torus_poisson_energy_conserved` and
  `vlasov_torus_poisson_momentum_conserved`.
* Witness (torus Vlasov–Poisson, nonzero field): the periodic stationary solution
  `f = γ(v²/2 - cos 2πx)`, `φ = -cos 2πx`, `n₀ = ρ + Δφ` satisfies
  `vlasov_torus_poisson_energy_conserved` and `vlasov_torus_poisson_momentum_balance`;
  `f(0, 0, 1) = 1` and `E = -2π sin 2πx`.
* Witness (torus Vlasov–Poisson in `d = 2`, uniform background, nonzero field): the stationary
  solution `f = G(|v|²/2 + cos 2πx₀)`, `φ = cos 2πx₀`, with the constant background
  `n̄ = 2πC - 4π²` obtained from the polar-coordinate velocity integral, satisfies
  `vlasov_torus_poisson_momentum_conserved` and `vlasov_torus_poisson_energy_conserved`. The
  self-force density `∂₀∂₀φ ∂₀φ` is nonzero (`4π³` at `x₀ = 1/8`).
* Known answers: the unit cell `[0,1]` has volume `1`; for `φ(t, x) = t · x₀` the definitions give `∂₀φ = t` and `∂ₜφ = x₀`.
-/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open MeasureTheory Coelestis.Plasma Set

/-- A smooth bump on `ℝ` equal to `1` on `[-1, 1]` and supported in `[-2, 2]`. -/
noncomputable def testBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Stationary distribution `b(x² + v²)` for the harmonic force in one dimension. -/
noncomputable def testDist (_t : ℝ) (z : VlasovPhaseSpace 1) : ℝ :=
  testBump (z.1 0 ^ 2 + z.2 0 ^ 2)

/-- Harmonic force `E(x) = -x`. -/
def testForce (_t : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := -x

theorem testDist_contDiff : ContDiff ℝ 1 (Function.uncurry testDist) := by
  have h : Function.uncurry testDist =
      fun p : ℝ × VlasovPhaseSpace 1 => testBump (p.2.1 0 ^ 2 + p.2.2 0 ^ 2) := rfl
  rw [h]
  exact testBump.contDiff.comp (by fun_prop)

theorem testForce_continuous (t : ℝ) : Continuous (testForce t) := continuous_neg

theorem testDist_support (t₀ : ℝ) : ∃ K : Set (VlasovPhaseSpace 1), IsCompact K ∧
    ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, testDist t z = 0 := by
  refine ⟨{z | z.1 0 ^ 2 + z.2 0 ^ 2 ≤ 2}, ?_, ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : VlasovPhaseSpace 1)) (r := 2)).subset ?_
    intro z hz
    have hz' : z.1 0 ^ 2 + z.2 0 ^ 2 ≤ 2 := hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    have h1 := sq_nonneg (z.1 0)
    have h2 := sq_nonneg (z.2 0)
    have hx : |z.1 0| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hv : |z.2 0| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_,
      (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_⟩
    · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
      exact hx
    · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
      exact hv
  · intro t _ z hz
    have hz' : 2 < z.1 0 ^ 2 + z.2 0 ^ 2 := lt_of_not_ge hz
    refine testBump.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hz'.le

theorem testDist_vlasov (t : ℝ) (z : VlasovPhaseSpace 1) :
    fderiv ℝ (Function.uncurry testDist) (t, z) (1, (z.2, testForce t z.1)) = 0 := by
  set w : ℝ × VlasovPhaseSpace 1 := (1, (z.2, testForce t z.1))
  set r : ℝ := z.1 0 ^ 2 + z.2 0 ^ 2
  have hL := ((testDist_contDiff.differentiable one_ne_zero) (t, z)).hasFDerivAt.hasLineDerivAt w
  have hline : (fun s : ℝ => Function.uncurry testDist ((t, z) + s • w)) =
      fun s => testBump ((1 + s ^ 2) * r) := by
    funext s
    change testDist ((t, z) + s • w).1 ((t, z) + s • w).2 = _
    simp only [w, r, testForce, testDist, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    congr 1
    ring
  have hinner : HasDerivAt (fun s : ℝ => (1 + s ^ 2) * r) 0 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1 |>.mul_const r
    simpa using h
  have hb := ((testBump.contDiff (n := 1)).differentiable one_ne_zero
    ((1 + (0 : ℝ) ^ 2) * r)).hasDerivAt.comp (0 : ℝ) hinner
  have hzero : HasDerivAt (fun s : ℝ => Function.uncurry testDist ((t, z) + s • w)) 0 0 := by
    rw [hline]
    convert hb using 1 <;> simp [Function.comp_def]
  exact hL.unique hzero

/-- Non-vacuity: mass conservation applies to the harmonic-force stationary solution. -/
example (t : ℝ) : ∫ z, testDist t z = ∫ z, testDist 0 z :=
  vlasov_mass_conserved testDist testForce testDist_contDiff testForce_continuous
    testDist_support testDist_vlasov t

/-- Non-vacuity: the Casimir `∫ f²` is conserved for the same solution. -/
example (t : ℝ) : ∫ z, testDist t z ^ 2 = ∫ z, testDist 0 z ^ 2 :=
  vlasov_casimir_conserved testDist testForce (fun y => y ^ 2) testDist_contDiff
    testForce_continuous (by fun_prop) (by norm_num) testDist_support testDist_vlasov t

/-- Non-vacuity: the kinetic-energy balance applies to the same solution. -/
example (t : ℝ) : HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * testDist s z)
    (∫ z, (∑ i, z.2 i * testForce t z.1 i) * testDist t z) t :=
  vlasov_kinetic_energy_balance testDist testForce testDist_contDiff testForce_continuous
    testDist_support testDist_vlasov t

/-- Known answer: the definitions return the partial derivatives of `φ(t, x) = t · x₀`. -/
theorem testPot_derivs (t : ℝ) (x : Fin 1 → ℝ) :
    vlasovPotDx (fun t x => t * x 0) 0 t x = t ∧ vlasovPotDt (fun t x => t * x 0) t x = x 0 := by
  have hfun : Function.uncurry (fun (t : ℝ) (x : Fin 1 → ℝ) => t * x 0) =
      fun p : ℝ × (Fin 1 → ℝ) => p.1 * p.2 0 := rfl
  have hd : HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) => p.1 * p.2 0)
      (t • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))) +
        x 0 • ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)) (t, x) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).mul
      ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).comp (t, x) (hasFDerivAt_snd (𝕜 := ℝ)))
  refine ⟨?_, ?_⟩
  · simp [vlasovPotDx, hfun, hd.fderiv]
  · simp [vlasovPotDt, hfun, hd.fderiv]

/-- Non-vacuity of the self-consistent energy theorem: the vacuum. -/
example {d : ℕ} (t : ℝ) :
    vlasovPhaseKinetic (fun _ (_ : VlasovPhaseSpace d) => (0 : ℝ)) t +
        vlasovFieldEnergy (fun _ (_ : Fin d → ℝ) => (0 : ℝ)) t =
      vlasovPhaseKinetic (fun _ (_ : VlasovPhaseSpace d) => (0 : ℝ)) 0 +
        vlasovFieldEnergy (fun _ (_ : Fin d → ℝ) => (0 : ℝ)) 0 := by
  have hφ0 : Function.uncurry (fun (_ : ℝ) (_ : Fin d → ℝ) => (0 : ℝ)) = fun _ => 0 := rfl
  have hf0 : Function.uncurry (fun (_ : ℝ) (_ : VlasovPhaseSpace d) => (0 : ℝ)) =
      fun _ => 0 := rfl
  refine vlasov_poisson_energy_conserved (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 0) (by rw [hf0]; exact contDiff_const) (by rw [hφ0]; exact contDiff_const)
    continuous_const HasCompactSupport.zero
    (fun _ => ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals simp [hf0, hφ0, vlasovPotDx, vlasovPotDt, vlasovPotDxx, vlasovPotDxt,
    vlasovPhaseDensity]
  exact fun _ => ⟨0, integrable_zero _ _ _, fun _ _ _ => le_rfl⟩

/-! ## A stationary self-consistent solution with `f ≠ 0`

In one dimension take the potential well `φ(x) = -β(x)` (`β = testBump`), the field
`E = -∂ₓφ = β'`, and `f(x, v) = γ(v²/2 - β(x))` with `γ` a bump supported in `[-3/4, -1/4]`.
Then `f` is a function of the particle energy, hence a stationary Vlasov solution, and its
support is compact. The static background is chosen as `n₀ = ρ + Δφ`, so Poisson's equation
`-Δφ = ρ - n₀` holds exactly; `n₀` is continuous and supported in `[-2, 2]`. -/

/-- Energy profile: a bump at `-1/2` supported in `[-3/4, -1/4]`. -/
noncomputable def energyBump : ContDiffBump (-1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Potential well `φ(x) = -β(x₀)`. -/
noncomputable def wellPot (_t : ℝ) (x : Fin 1 → ℝ) : ℝ := -testBump (x 0)

/-- Distribution `f(x, v) = γ(v₀²/2 - β(x₀))`, a function of the particle energy. -/
noncomputable def wellDist (_t : ℝ) (z : VlasovPhaseSpace 1) : ℝ :=
  energyBump (z.2 0 ^ 2 / 2 - testBump (z.1 0))

/-- Electric field `E = -∇φ`. -/
noncomputable def wellField (t : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun i => -vlasovPotDx wellPot i t x

/-- Static background `n₀ = ρ + Δφ`. -/
noncomputable def wellBackground (x : Fin 1 → ℝ) : ℝ :=
  vlasovPhaseDensity wellDist 0 x + ∑ i, vlasovPotDxx wellPot i 0 x

theorem norm_fin_one (y : Fin 1 → ℝ) : ‖y‖ = |y 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0

theorem testBump_eq_zero {y : ℝ} (hy : 2 ≤ |y|) : testBump y = 0 :=
  testBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hy)

theorem wellPot_contDiff : ContDiff ℝ 2 (Function.uncurry wellPot) := by
  have h : Function.uncurry wellPot = fun p : ℝ × (Fin 1 → ℝ) => -testBump (p.2 0) := rfl
  rw [h]
  exact (testBump.contDiff.comp (by fun_prop)).neg

theorem wellPot_fderiv_shift (p : ℝ × (Fin 1 → ℝ)) (t : ℝ) :
    fderiv ℝ (Function.uncurry wellPot) (p + (t, 0)) = fderiv ℝ (Function.uncurry wellPot) p := by
  have h : (fun q => Function.uncurry wellPot (q + (t, 0))) = Function.uncurry wellPot := by
    funext q
    show -testBump ((q + (t, 0)).2 0) = -testBump (q.2 0)
    simp
  rw [← fderiv_comp_add_right, h]

theorem wellPot_fderiv2_shift (p : ℝ × (Fin 1 → ℝ)) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (Function.uncurry wellPot)) (p + (t, 0)) =
      fderiv ℝ (fderiv ℝ (Function.uncurry wellPot)) p := by
  have h : (fun q => fderiv ℝ (Function.uncurry wellPot) (q + (t, 0))) =
      fderiv ℝ (Function.uncurry wellPot) := funext fun q => wellPot_fderiv_shift q t
  rw [← fderiv_comp_add_right, h]

theorem shift_pair (t : ℝ) (x : Fin 1 → ℝ) : ((0 : ℝ), x) + (t, 0) = (t, x) := by
  ext <;> simp

theorem wellPot_eventually_zero (t : ℝ) (x : Fin 1 → ℝ) (hx : 2 < ‖x‖) :
    Function.uncurry wellPot =ᶠ[nhds (t, x)] fun _ => 0 := by
  have hopen : IsOpen {q : ℝ × (Fin 1 → ℝ) | 2 < ‖q.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  filter_upwards [hopen.mem_nhds (show (t, x) ∈ {q : ℝ × (Fin 1 → ℝ) | 2 < ‖q.2‖} from hx)]
    with q hq
  have hq' : 2 < ‖q.2‖ := hq
  rw [norm_fin_one] at hq'
  show -testBump (q.2 0) = 0
  rw [testBump_eq_zero hq'.le, neg_zero]

theorem wellPot_D_zero (t : ℝ) (x : Fin 1 → ℝ) (hx : 2 < ‖x‖) :
    fderiv ℝ (Function.uncurry wellPot) (t, x) = 0 := by
  rw [(wellPot_eventually_zero t x hx).fderiv_eq]
  exact fderiv_const_apply _

theorem wellPot_D2_zero (t : ℝ) (x : Fin 1 → ℝ) (hx : 2 < ‖x‖) :
    fderiv ℝ (fderiv ℝ (Function.uncurry wellPot)) (t, x) = 0 := by
  have h := (wellPot_eventually_zero t x hx).fderiv (𝕜 := ℝ)
  rw [h.fderiv_eq]
  have hc : fderiv ℝ (fun _ : ℝ × (Fin 1 → ℝ) => (0 : ℝ)) = fun _ => 0 := by
    funext q
    exact fderiv_const_apply _
  rw [hc]
  exact fderiv_const_apply _

theorem wellPot_Dx (t : ℝ) (x : Fin 1 → ℝ) :
    vlasovPotDx wellPot 0 t x = -deriv testBump (x 0) := by
  have hb := ((testBump.contDiff (n := 1)).differentiable one_ne_zero (x 0)).hasDerivAt
  have hc := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).comp (t, x)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin 1 → ℝ) (p := (t, x)))
  have h := (hb.comp_hasFDerivAt (t, x) hc).neg
  have hfun : Function.uncurry wellPot =
      -(testBump ∘ (fun f : Fin 1 → ℝ => f 0) ∘ Prod.snd) := rfl
  simp only [vlasovPotDx]
  rw [hfun, h.fderiv]
  simp

theorem wellField_zero (t : ℝ) (x : Fin 1 → ℝ) : wellField t x 0 = deriv testBump (x 0) := by
  simp [wellField, wellPot_Dx]

theorem wellDist_contDiff : ContDiff ℝ 1 (Function.uncurry wellDist) := by
  have h : Function.uncurry wellDist = fun p : ℝ × VlasovPhaseSpace 1 =>
      energyBump (p.2.2 0 ^ 2 / 2 - testBump (p.2.1 0)) := rfl
  rw [h]
  exact energyBump.contDiff.comp ((by fun_prop : ContDiff ℝ 1 fun p : ℝ × VlasovPhaseSpace 1 =>
    p.2.2 0 ^ 2 / 2).sub (testBump.contDiff.comp (by fun_prop)))

theorem energy_profile_vlasov (B G : ℝ → ℝ) (hB : ContDiff ℝ 1 B) (hG : ContDiff ℝ 1 G)
    (t : ℝ) (z : VlasovPhaseSpace 1) :
    fderiv ℝ (fun p : ℝ × VlasovPhaseSpace 1 => G (p.2.2 0 ^ 2 / 2 - B (p.2.1 0))) (t, z)
      (1, (z.2, fun _ => deriv B (z.1 0))) = 0 := by
  have hC : ContDiff ℝ 1 fun p : ℝ × VlasovPhaseSpace 1 => G (p.2.2 0 ^ 2 / 2 - B (p.2.1 0)) :=
    hG.comp ((by fun_prop : ContDiff ℝ 1 fun p : ℝ × VlasovPhaseSpace 1 => p.2.2 0 ^ 2 / 2).sub
      (hB.comp (by fun_prop)))
  set e : ℝ := deriv B (z.1 0) with he
  have hL := ((hC.differentiable one_ne_zero) (t, z)).hasFDerivAt.hasLineDerivAt
    ((1 : ℝ), (z.2, fun _ : Fin 1 => e))
  have hline : (fun s : ℝ => (fun p : ℝ × VlasovPhaseSpace 1 => G (p.2.2 0 ^ 2 / 2 - B (p.2.1 0)))
      ((t, z) + s • ((1 : ℝ), (z.2, fun _ : Fin 1 => e)))) =
      fun s => G ((z.2 0 + s * e) ^ 2 / 2 - B (z.1 0 + s * z.2 0)) := by
    funext s
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hb : HasDerivAt B e (z.1 0 + 0 * z.2 0) := by
    rw [zero_mul, add_zero, he]
    exact ((hB.differentiable one_ne_zero) (z.1 0)).hasDerivAt
  have hin1 : HasDerivAt (fun s : ℝ => z.1 0 + s * z.2 0) (z.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z.2 0)).const_add (z.1 0)
  have hx : HasDerivAt (fun s : ℝ => B (z.1 0 + s * z.2 0)) (e * z.2 0) 0 :=
    HasDerivAt.comp (h₂ := B) (h := fun s : ℝ => z.1 0 + s * z.2 0) 0 hb hin1
  have hin2 : HasDerivAt (fun s : ℝ => z.2 0 + s * e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add (z.2 0)
  have hv : HasDerivAt (fun s : ℝ => (z.2 0 + s * e) ^ 2 / 2) (z.2 0 * e) 0 := by
    have h := (hin2.pow 2).div_const 2
    convert h using 1
    simp
    ring
  have hin := hv.sub hx
  have hg : HasDerivAt G (deriv G ((z.2 0 + 0 * e) ^ 2 / 2 - B (z.1 0 + 0 * z.2 0)))
      ((fun s : ℝ => (z.2 0 + s * e) ^ 2 / 2 - B (z.1 0 + s * z.2 0)) 0) :=
    ((hG.differentiable one_ne_zero) _).hasDerivAt
  have hcomp := HasDerivAt.comp (h₂ := G)
    (h := fun s : ℝ => (z.2 0 + s * e) ^ 2 / 2 - B (z.1 0 + s * z.2 0)) 0 hg hin
  have hzero : HasLineDerivAt ℝ
      (fun p : ℝ × VlasovPhaseSpace 1 => G (p.2.2 0 ^ 2 / 2 - B (p.2.1 0))) 0 (t, z)
      ((1 : ℝ), (z.2, fun _ : Fin 1 => e)) := by
    unfold HasLineDerivAt
    rw [hline]
    convert hcomp using 1 <;> first | rfl | ring
  exact hL.unique hzero

theorem wellField_eq (t : ℝ) (x : Fin 1 → ℝ) :
    wellField t x = fun _ => deriv testBump (x 0) := by
  funext i
  rw [Subsingleton.elim i 0, wellField_zero]

theorem wellDist_vlasov (t : ℝ) (z : VlasovPhaseSpace 1) :
    fderiv ℝ (Function.uncurry wellDist) (t, z) (1, (z.2, wellField t z.1)) = 0 := by
  rw [wellField_eq]
  exact energy_profile_vlasov testBump energyBump testBump.contDiff energyBump.contDiff t z

theorem wellDist_eq_zero (t : ℝ) (z : VlasovPhaseSpace 1) (hz : 2 < ‖z‖) : wellDist t z = 0 := by
  have hnot : ¬ (‖z.1‖ ≤ 2 ∧ ‖z.2‖ ≤ 2) := fun h => (not_le.2 hz) (norm_prod_le_iff.2 h)
  rw [norm_fin_one, norm_fin_one] at hnot
  refine energyBump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  change 1 / 4 ≤ |z.2 0 ^ 2 / 2 - testBump (z.1 0) - -1 / 2|
  have hb1 : testBump (z.1 0) ≤ 1 := testBump.le_one
  have hv := sq_nonneg (z.2 0)
  by_cases hx : 2 ≤ |z.1 0|
  · rw [testBump_eq_zero hx, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hv2 : 2 < |z.2 0| := by
      by_contra hcon
      exact hnot ⟨(not_le.1 hx).le, not_lt.1 hcon⟩
    have hsq : 4 < z.2 0 ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg (z.2 0)]) hv2
      rw [sq_abs] at this
      nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

theorem wellDist_ne_zero : wellDist 0 (0, fun _ => 1) = 1 := by
  have hb : testBump ((0 : Fin 1 → ℝ) 0) = 1 :=
    testBump.one_of_mem_closedBall (by simp [testBump])
  simp only [wellDist, hb]
  exact energyBump.one_of_mem_closedBall (by norm_num [energyBump])

theorem wellDist_support (t₀ : ℝ) : ∃ K : Set (VlasovPhaseSpace 1), IsCompact K ∧
    ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, wellDist t z = 0 :=
  ⟨Metric.closedBall 0 2, isCompact_closedBall 0 2, fun t _ z hz =>
    wellDist_eq_zero t z (by simpa using hz)⟩

theorem wellDist_density_continuous : Continuous (vlasovPhaseDensity wellDist 0) := by
  have hc : Continuous (Function.uncurry wellDist) := wellDist_contDiff.continuous
  refine MeasureTheory.continuous_of_dominated (F := fun x v => wellDist 0 (x, v))
    (bound := (Metric.closedBall (0 : Fin 1 → ℝ) 2).indicator fun _ => 1)
    (fun x => (hc.comp (Continuous.prodMk_right 0) |>.comp
      (Continuous.prodMk_right x)).aestronglyMeasurable) (fun x => ae_of_all _ fun v => ?_)
    ((integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall)
    (ae_of_all _ fun v => (hc.comp (Continuous.prodMk_right 0)).comp
      (Continuous.prodMk_left v))
  by_cases hv : v ∈ Metric.closedBall (0 : Fin 1 → ℝ) 2
  · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
    unfold wellDist
    rw [abs_of_nonneg energyBump.nonneg]
    exact energyBump.le_one
  · rw [Set.indicator_of_notMem hv, wellDist_eq_zero 0 (x, v), norm_zero]
    have : 2 < ‖v‖ := by simpa using hv
    exact lt_of_lt_of_le this (norm_snd_le (x, v))

theorem wellBackground_eq_zero (x : Fin 1 → ℝ) (hx : 2 < ‖x‖) : wellBackground x = 0 := by
  have hρ : vlasovPhaseDensity wellDist 0 x = 0 := by
    have h : (fun v => wellDist 0 (x, v)) = fun _ => 0 := funext fun v =>
      wellDist_eq_zero 0 (x, v) (lt_of_lt_of_le hx (norm_fst_le (x, v)))
    simp [vlasovPhaseDensity, h]
  simp [wellBackground, hρ, vlasovPotDxx, wellPot_D2_zero 0 x hx]

theorem wellPot_D_cont : Continuous (fderiv ℝ (Function.uncurry wellPot)) :=
  wellPot_contDiff.continuous_fderiv two_ne_zero

theorem wellPot_D2_cont : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry wellPot))) :=
  (wellPot_contDiff.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero

theorem wellBackground_continuous : Continuous wellBackground := by
  have h2 : ∀ i, Continuous fun x => vlasovPotDxx wellPot i 0 x := by
    intro i
    unfold vlasovPotDxx
    exact ((wellPot_D2_cont.comp (Continuous.prodMk_right 0)).clm_apply continuous_const).clm_apply
      continuous_const
  unfold wellBackground
  have hρ := wellDist_density_continuous
  fun_prop

theorem integrable_of_zero_outside (g : (Fin 1 → ℝ) → ℝ) (hg : Continuous g)
    (hz : ∀ x, 2 < ‖x‖ → g x = 0) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 2)
    fun x hx => hz x (by simpa using hx))

/-- Continuity of the first and second derivative coefficients of `φ` in `x`. -/
theorem wellPot_coeff_cont (t : ℝ) (w : ℝ × (Fin 1 → ℝ)) :
    Continuous (fun x => fderiv ℝ (Function.uncurry wellPot) (t, x) w) :=
  (wellPot_D_cont.comp (Continuous.prodMk_right t)).clm_apply continuous_const

theorem wellPot_coeff2_cont (t : ℝ) (v w : ℝ × (Fin 1 → ℝ)) :
    Continuous (fun x => fderiv ℝ (fderiv ℝ (Function.uncurry wellPot)) (t, x) v w) :=
  ((wellPot_D2_cont.comp (Continuous.prodMk_right t)).clm_apply continuous_const).clm_apply
    continuous_const

theorem wellPot_cont (t : ℝ) : Continuous (wellPot t) :=
  (testBump.contDiff (n := 0)).continuous.comp (continuous_apply 0) |>.neg

/-- Non-vacuity with `f ≠ 0`: energy conservation applies to the stationary well solution. -/
example (t : ℝ) :
    vlasovPhaseKinetic wellDist t + vlasovFieldEnergy wellPot t =
      vlasovPhaseKinetic wellDist 0 + vlasovFieldEnergy wellPot 0 := by
  have hz1 : ∀ s x, 2 < ‖x‖ → ∀ w, fderiv ℝ (Function.uncurry wellPot) (s, x) w = 0 :=
    fun s x hx w => by rw [wellPot_D_zero s x hx]; rfl
  have hz2 : ∀ s x, 2 < ‖x‖ → ∀ v w,
      fderiv ℝ (fderiv ℝ (Function.uncurry wellPot)) (s, x) v w = 0 :=
    fun s x hx v w => by rw [wellPot_D2_zero s x hx]; rfl
  have hz0 : ∀ s x, 2 < ‖x‖ → wellPot s x = 0 := fun s x hx => by
    simp [wellPot, testBump_eq_zero (by rw [← norm_fin_one]; exact hx.le)]
  refine vlasov_poisson_energy_conserved wellDist wellField wellPot wellBackground
    wellDist_contDiff wellPot_contDiff wellBackground_continuous
    (HasCompactSupport.intro (isCompact_closedBall 0 2)
      fun x hx => wellBackground_eq_zero x (by simpa using hx))
    wellDist_support wellDist_vlasov (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro s x
    have hxx : ∀ i, vlasovPotDxx wellPot i s x = vlasovPotDxx wellPot i 0 x := by
      intro i
      simp only [vlasovPotDxx]
      rw [← shift_pair s x, wellPot_fderiv2_shift]
    simp only [hxx, wellBackground]
    change _ = vlasovPhaseDensity wellDist 0 x - _
    ring
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_coeff_cont s _).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [vlasovPotDx, hz1 s x hx]
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_cont s).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [hz0 s x hx]
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_cont s).mul (wellPot_coeff2_cont s _ _))
      fun x hx => by simp [hz0 s x hx]
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_coeff_cont s _).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [vlasovPotDt, hz1 s x hx]
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_coeff_cont s _).mul (wellPot_coeff2_cont s _ _))
      fun x hx => by simp [vlasovPotDt, hz1 s x hx]
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_coeff2_cont s _ _).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [vlasovPotDxt, hz2 s x hx]
  · intro t₀
    refine ⟨fun x => |∑ i, vlasovPotDx wellPot i 0 x * vlasovPotDxt wellPot i 0 x|, ?_, ?_⟩
    · refine integrable_of_zero_outside _ ?_ fun x hx => by simp [vlasovPotDx, hz1 0 x hx]
      have h1 : ∀ i, Continuous fun x => vlasovPotDx wellPot i 0 x := fun i =>
        wellPot_coeff_cont 0 _
      have h2 : ∀ i, Continuous fun x => vlasovPotDxt wellPot i 0 x := fun i =>
        wellPot_coeff2_cont 0 _ _
      fun_prop
    · intro s _ x
      simp only [vlasovPotDx, vlasovPotDxt]
      rw [← shift_pair s x, wellPot_fderiv_shift, wellPot_fderiv2_shift]

/-- Non-vacuity of the self-consistent momentum balance on the stationary well solution. -/
example (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 0 * wellDist s z)
      (-∫ x, vlasovPotDx wellPot 0 t x * wellBackground x) t := by
  have hz1 : ∀ s x, 2 < ‖x‖ → ∀ w, fderiv ℝ (Function.uncurry wellPot) (s, x) w = 0 :=
    fun s x hx w => by rw [wellPot_D_zero s x hx]; rfl
  have hz2 : ∀ s x, 2 < ‖x‖ → ∀ v w,
      fderiv ℝ (fderiv ℝ (Function.uncurry wellPot)) (s, x) v w = 0 :=
    fun s x hx v w => by rw [wellPot_D2_zero s x hx]; rfl
  refine vlasov_poisson_momentum_balance wellDist wellField wellPot wellBackground
    wellDist_contDiff wellPot_contDiff wellBackground_continuous
    (HasCompactSupport.intro (isCompact_closedBall 0 2)
      fun x hx => wellBackground_eq_zero x (by simpa using hx))
    wellDist_support wellDist_vlasov (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ 0 t
  · intro s x
    have hxx : ∀ i, vlasovPotDxx wellPot i s x = vlasovPotDxx wellPot i 0 x := by
      intro i
      simp only [vlasovPotDxx]
      rw [← shift_pair s x, wellPot_fderiv2_shift]
    simp only [hxx, wellBackground]
    change _ = vlasovPhaseDensity wellDist 0 x - _
    ring
  · intro s i
    exact integrable_of_zero_outside _ ((wellPot_coeff_cont s _).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [vlasovPotDx, hz1 s x hx]
  · intro s i k
    exact integrable_of_zero_outside _ ((wellPot_coeff_cont s _).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [vlasovPotDx, hz1 s x hx]
  · intro s i k
    exact integrable_of_zero_outside _ ((wellPot_coeff_cont s _).mul (wellPot_coeff2_cont s _ _))
      fun x hx => by simp [vlasovPotDx, hz1 s x hx]
  · intro s i k
    exact integrable_of_zero_outside _ ((wellPot_coeff2_cont s _ _).mul (wellPot_coeff_cont s _))
      fun x hx => by simp [vlasovPotDxy, hz2 s x hx]

/-- The stationary well solution is not the vacuum. -/
example : wellDist 0 (0, fun _ => 1) ≠ 0 := by
  rw [wellDist_ne_zero]
  exact one_ne_zero

/-! ## A periodic free-streaming solution on `𝕋¹ × ℝ`

With no force, `f(t, x, v) = β(v) cos(2π(x - v t))` (`β = testBump`) is a time-dependent,
`1`-periodic, `C¹` solution of the Vlasov equation, vanishing for `|v| > 2`. -/

/-- Free-streaming torus solution `β(v) cos(2π(x - v t))`. -/
noncomputable def streamDist (t : ℝ) (z : VlasovPhaseSpace 1) : ℝ :=
  testBump (z.2 0) * Real.cos (2 * Real.pi * (z.1 0 - z.2 0 * t))

theorem streamDist_contDiff : ContDiff ℝ 1 (Function.uncurry streamDist) := by
  have h : Function.uncurry streamDist = fun p : ℝ × VlasovPhaseSpace 1 =>
      testBump (p.2.2 0) * Real.cos (2 * Real.pi * (p.2.1 0 - p.2.2 0 * p.1)) := rfl
  rw [h]
  exact (testBump.contDiff.comp (by fun_prop)).mul (Real.contDiff_cos.comp (by fun_prop))

theorem streamDist_periodic (t : ℝ) (x v : Fin 1 → ℝ) (i : Fin 1) :
    streamDist t (x + Pi.single i 1, v) = streamDist t (x, v) := by
  rw [Subsingleton.elim i 0]
  simp only [streamDist, Pi.add_apply, Pi.single_eq_same]
  rw [show 2 * Real.pi * (x 0 + 1 - v 0 * t) = 2 * Real.pi * (x 0 - v 0 * t) + 2 * Real.pi by
    ring, Real.cos_add_two_pi]

theorem streamDist_velocity (t₀ : ℝ) : ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v : Fin 1 → ℝ,
    R < ‖v‖ → streamDist t (x, v) = 0 := by
  refine ⟨2, fun t _ x v hv => ?_⟩
  have hb : testBump (v 0) = 0 := by
    refine testBump.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    have : ‖v‖ = |v 0| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
      · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    show (2 : ℝ) ≤ |v 0|
    rw [← this]
    exact hv.le
  simp [streamDist, hb]

theorem streamDist_vlasov (t : ℝ) (z : VlasovPhaseSpace 1) :
    fderiv ℝ (Function.uncurry streamDist) (t, z)
      (1, (z.2, (fun _ _ => 0 : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) t z.1)) = 0 := by
  set w : ℝ × VlasovPhaseSpace 1 := (1, (z.2, 0))
  have hL := ((streamDist_contDiff.differentiable one_ne_zero) (t, z)).hasFDerivAt.hasLineDerivAt w
  have hline : (fun s : ℝ => Function.uncurry streamDist ((t, z) + s • w)) =
      fun _ => streamDist t z := by
    funext s
    change streamDist ((t, z) + s • w).1 ((t, z) + s • w).2 = _
    simp only [w, streamDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_zero, add_zero, Pi.zero_apply]
    congr 2
    ring
  have hzero : HasDerivAt (fun s : ℝ => Function.uncurry streamDist ((t, z) + s • w)) 0 0 := by
    rw [hline]
    exact hasDerivAt_const _ _
  exact hL.unique hzero

/-- Non-vacuity of the torus mass theorem: the free-streaming solution. -/
example (t : ℝ) : ∫ z, streamDist t z ∂(vlasovTorusMeasure 1) =
    ∫ z, streamDist 0 z ∂(vlasovTorusMeasure 1) :=
  vlasov_torus_mass_conserved streamDist (fun _ _ => 0) streamDist_contDiff
    (fun _ => continuous_const) streamDist_periodic streamDist_velocity streamDist_vlasov t

/-- Non-vacuity of the torus Casimir theorem: `∫ f²` for the free-streaming solution. -/
example (t : ℝ) : ∫ z, streamDist t z ^ 2 ∂(vlasovTorusMeasure 1) =
    ∫ z, streamDist 0 z ^ 2 ∂(vlasovTorusMeasure 1) :=
  vlasov_torus_casimir_conserved streamDist (fun _ _ => 0) (fun y => y ^ 2) streamDist_contDiff
    (fun _ => continuous_const) (by fun_prop) (by norm_num) streamDist_periodic
    streamDist_velocity streamDist_vlasov t

/-- Non-vacuity of the torus kinetic-energy balance. -/
example (t : ℝ) : HasDerivAt
    (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * streamDist s z ∂(vlasovTorusMeasure 1))
    (∫ z, (∑ i, z.2 i * (fun _ _ => 0 : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) t z.1 i) *
      streamDist t z ∂(vlasovTorusMeasure 1)) t :=
  vlasov_torus_kinetic_energy_balance streamDist (fun _ _ => 0) streamDist_contDiff
    (fun _ => continuous_const) streamDist_periodic streamDist_velocity streamDist_vlasov t

/-- The free-streaming solution is not the vacuum. -/
theorem streamDist_ne_zero : streamDist 0 (0, 0) = 1 := by
  have hb : testBump (0 : ℝ) = 1 :=
    testBump.one_of_mem_closedBall (by simp [testBump])
  simp [streamDist, hb]

/-- Known answer: the unit cell has volume `1`. -/
example : volume (vlasovCell 1) = 1 := by
  simp [vlasovCell, Real.volume_Icc_pi]

/-! ## Vlasov–Poisson on `𝕋¹ × ℝ` with a uniform background

The spatially homogeneous distribution `f(t, x, v) = β(v)` (`β = testBump`) with `φ = 0`,
`E = 0` and the uniform background `n̄ = ∫ β` solves the periodic Vlasov–Poisson system
`-Δφ = ρ - n̄` exactly. -/

/-- Homogeneous distribution `β(v₀)`. -/
noncomputable def homogDist (_t : ℝ) (z : VlasovPhaseSpace 1) : ℝ := testBump (z.2 0)

/-- Zero potential. -/
def zeroPot (_t : ℝ) (_x : Fin 1 → ℝ) : ℝ := 0

/-- Uniform neutralising background `n̄ = ∫ β`. -/
noncomputable def homogBackground : ℝ := ∫ v : Fin 1 → ℝ, testBump (v 0)

theorem zeroPot_fderiv (p : ℝ × (Fin 1 → ℝ)) : fderiv ℝ (Function.uncurry zeroPot) p = 0 := by
  have h : Function.uncurry zeroPot = fun _ => (0 : ℝ) := rfl
  rw [h]
  exact fderiv_const_apply _

theorem zeroPot_fderiv2 (p : ℝ × (Fin 1 → ℝ)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry zeroPot)) p = 0 := by
  have h : fderiv ℝ (Function.uncurry zeroPot) = fun _ => 0 := funext zeroPot_fderiv
  rw [h]
  exact fderiv_const_apply _

theorem homogDist_contDiff : ContDiff ℝ 1 (Function.uncurry homogDist) := by
  have h : Function.uncurry homogDist = fun p : ℝ × VlasovPhaseSpace 1 => testBump (p.2.2 0) :=
    rfl
  rw [h]
  exact testBump.contDiff.comp (by fun_prop)

theorem homogDist_velocity (t₀ : ℝ) : ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v : Fin 1 → ℝ,
    R < ‖v‖ → homogDist t (x, v) = 0 :=
  ⟨2, fun _ _ _ v hv => testBump_eq_zero (by rw [← norm_fin_one]; exact hv.le)⟩

theorem homogDist_vlasov (t : ℝ) (z : VlasovPhaseSpace 1) :
    fderiv ℝ (Function.uncurry homogDist) (t, z)
      (1, (z.2, (fun _ _ => 0 : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) t z.1)) = 0 := by
  have hb := ((testBump.contDiff (n := 1)).differentiable one_ne_zero (z.2 0)).hasDerivAt
  have hc : HasFDerivAt (fun p : ℝ × VlasovPhaseSpace 1 => p.2.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (VlasovPhaseSpace 1)))) (t, z) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (VlasovPhaseSpace 1)))).hasFDerivAt
  have h := hb.comp_hasFDerivAt (t, z) hc
  have hfun : Function.uncurry homogDist =
      testBump ∘ fun p : ℝ × VlasovPhaseSpace 1 => p.2.2 0 := rfl
  rw [hfun, h.fderiv]
  simp

theorem homogDist_poisson (t : ℝ) (x : Fin 1 → ℝ) :
    -∑ i, vlasovPotDxx zeroPot i t x = vlasovPhaseDensity homogDist t x - homogBackground := by
  simp [vlasovPotDxx, zeroPot_fderiv2, vlasovPhaseDensity, homogDist, homogBackground]

theorem homogDist_field (t : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    (fun _ _ => 0 : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ)) t x i = -vlasovPotDx zeroPot i t x := by
  simp [vlasovPotDx, zeroPot_fderiv]

theorem zeroPot_contDiff : ContDiff ℝ 2 (Function.uncurry zeroPot) := contDiff_const

/-- Non-vacuity of the torus Vlasov–Poisson energy theorem with the uniform background `n̄`. -/
example (t : ℝ) :
    vlasovTorusKinetic homogDist t + vlasovTorusFieldEnergy zeroPot t =
      vlasovTorusKinetic homogDist 0 + vlasovTorusFieldEnergy zeroPot 0 :=
  vlasov_torus_poisson_energy_conserved homogDist (fun _ _ => 0) zeroPot
    (fun _ => homogBackground) homogDist_contDiff zeroPot_contDiff continuous_const
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) homogDist_velocity homogDist_vlasov homogDist_field
    homogDist_poisson t

/-- Non-vacuity of torus momentum conservation with the uniform background `n̄`. -/
example (t : ℝ) : ∫ z, z.2 0 * homogDist t z ∂(vlasovTorusMeasure 1) =
    ∫ z, z.2 0 * homogDist 0 z ∂(vlasovTorusMeasure 1) :=
  vlasov_torus_poisson_momentum_conserved homogDist (fun _ _ => 0) zeroPot homogBackground
    homogDist_contDiff zeroPot_contDiff (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    homogDist_velocity homogDist_vlasov homogDist_field homogDist_poisson 0 t

/-- The homogeneous solution is not the vacuum. -/
example : homogDist 0 (0, 0) = 1 :=
  testBump.one_of_mem_closedBall (by simp [testBump])

/-- Known answer: the zero potential has zero field energy. -/
example (t : ℝ) : vlasovTorusFieldEnergy zeroPot t = 0 := by
  simp [vlasovTorusFieldEnergy, vlasovPotDx, zeroPot_fderiv]

/-! ## A stationary periodic solution with a nonzero field on `𝕋¹ × ℝ`

Take the periodic potential `φ(x) = -cos(2πx)`, `E = -∂ₓφ`, and the energy profile
`f(x, v) = γ(v²/2 - cos(2πx))` (`γ = energyBump`, supported in `[-3/4, -1/4]`). Then `f` is a
stationary, periodic Vlasov solution vanishing for `|v| > 2`; the static background is chosen as
`n₀ = ρ + Δφ`, so `-Δφ = ρ - n₀` holds exactly. -/

/-- The periodic profile `cos(2πy)`. -/
noncomputable def cosProfile (y : ℝ) : ℝ := Real.cos (2 * Real.pi * y)

theorem cosProfile_contDiff : ContDiff ℝ 2 cosProfile :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem cosProfile_periodic (y : ℝ) : cosProfile (y + 1) = cosProfile y := by
  simp only [cosProfile]
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Periodic potential `φ(x) = -cos(2πx₀)`. -/
noncomputable def cosPot (_t : ℝ) (x : Fin 1 → ℝ) : ℝ := -cosProfile (x 0)

/-- Stationary distribution `γ(v₀²/2 - cos(2πx₀))`. -/
noncomputable def cosDist (_t : ℝ) (z : VlasovPhaseSpace 1) : ℝ :=
  energyBump (z.2 0 ^ 2 / 2 - cosProfile (z.1 0))

/-- Electric field `E = -∇φ`. -/
noncomputable def cosField (t : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun i => -vlasovPotDx cosPot i t x

/-- Static background `n₀ = ρ + Δφ`. -/
noncomputable def cosBackground (x : Fin 1 → ℝ) : ℝ :=
  vlasovPhaseDensity cosDist 0 x + ∑ i, vlasovPotDxx cosPot i 0 x

theorem cosPot_contDiff : ContDiff ℝ 2 (Function.uncurry cosPot) := by
  have h : Function.uncurry cosPot = fun p : ℝ × (Fin 1 → ℝ) => -cosProfile (p.2 0) := rfl
  rw [h]
  exact (cosProfile_contDiff.comp (by fun_prop)).neg

theorem cosPot_periodic (t : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    cosPot t (x + Pi.single i 1) = cosPot t x := by
  rw [Subsingleton.elim i 0]
  simp only [cosPot, Pi.add_apply, Pi.single_eq_same, cosProfile_periodic]

theorem cosPot_fderiv_shift (p : ℝ × (Fin 1 → ℝ)) (t : ℝ) :
    fderiv ℝ (Function.uncurry cosPot) (p + (t, 0)) = fderiv ℝ (Function.uncurry cosPot) p := by
  have h : (fun q => Function.uncurry cosPot (q + (t, 0))) = Function.uncurry cosPot := by
    funext ⟨a, b⟩
    simp only [Prod.mk_add_mk, add_zero, Function.uncurry_apply_pair, cosPot]
  rw [← fderiv_comp_add_right, h]

theorem cosPot_fderiv2_shift (p : ℝ × (Fin 1 → ℝ)) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (Function.uncurry cosPot)) (p + (t, 0)) =
      fderiv ℝ (fderiv ℝ (Function.uncurry cosPot)) p := by
  have h : (fun q => fderiv ℝ (Function.uncurry cosPot) (q + (t, 0))) =
      fderiv ℝ (Function.uncurry cosPot) := funext fun q => cosPot_fderiv_shift q t
  rw [← fderiv_comp_add_right, h]

theorem cosPot_Dx (t : ℝ) (x : Fin 1 → ℝ) :
    vlasovPotDx cosPot 0 t x = -deriv cosProfile (x 0) := by
  have hb := ((cosProfile_contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
    one_ne_zero (x 0)).hasDerivAt
  have hc := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).comp (t, x)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin 1 → ℝ) (p := (t, x)))
  have h := (hb.comp_hasFDerivAt (t, x) hc).neg
  have hfun : Function.uncurry cosPot =
      -(cosProfile ∘ (fun f : Fin 1 → ℝ => f 0) ∘ Prod.snd) := rfl
  simp only [vlasovPotDx]
  rw [hfun, h.fderiv]
  simp

theorem cosField_eq (t : ℝ) (x : Fin 1 → ℝ) :
    cosField t x = fun _ => deriv cosProfile (x 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [cosField, cosPot_Dx]

theorem cosDist_contDiff : ContDiff ℝ 1 (Function.uncurry cosDist) := by
  have h : Function.uncurry cosDist = fun p : ℝ × VlasovPhaseSpace 1 =>
      energyBump (p.2.2 0 ^ 2 / 2 - cosProfile (p.2.1 0)) := rfl
  rw [h]
  exact energyBump.contDiff.comp ((by fun_prop : ContDiff ℝ 1 fun p : ℝ × VlasovPhaseSpace 1 =>
    p.2.2 0 ^ 2 / 2).sub ((cosProfile_contDiff.of_le (by norm_num)).comp (by fun_prop)))

theorem cosDist_vlasov (t : ℝ) (z : VlasovPhaseSpace 1) :
    fderiv ℝ (Function.uncurry cosDist) (t, z) (1, (z.2, cosField t z.1)) = 0 := by
  rw [cosField_eq]
  exact energy_profile_vlasov cosProfile energyBump (cosProfile_contDiff.of_le (by norm_num))
    energyBump.contDiff t z

theorem cosDist_periodic (t : ℝ) (x v : Fin 1 → ℝ) (i : Fin 1) :
    cosDist t (x + Pi.single i 1, v) = cosDist t (x, v) := by
  rw [Subsingleton.elim i 0]
  simp only [cosDist, Pi.add_apply, Pi.single_eq_same, cosProfile_periodic]

theorem cosDist_eq_zero (t : ℝ) (x v : Fin 1 → ℝ) (hv : 2 < ‖v‖) : cosDist t (x, v) = 0 := by
  rw [norm_fin_one] at hv
  refine energyBump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  change 1 / 4 ≤ |v 0 ^ 2 / 2 - cosProfile (x 0) - -1 / 2|
  have hc : cosProfile (x 0) ≤ 1 := Real.cos_le_one _
  have hsq : 4 < v 0 ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg (v 0)]) hv
    rw [sq_abs] at this
    nlinarith
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

theorem cosDist_velocity (t₀ : ℝ) : ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v : Fin 1 → ℝ,
    R < ‖v‖ → cosDist t (x, v) = 0 :=
  ⟨2, fun t _ x v hv => cosDist_eq_zero t x v hv⟩

theorem cosDist_ne_zero : cosDist 0 (0, fun _ => 1) = 1 := by
  have hc : cosProfile ((0 : Fin 1 → ℝ) 0) = 1 := by simp [cosProfile]
  simp only [cosDist, hc]
  exact energyBump.one_of_mem_closedBall (by norm_num [energyBump])

theorem cosDist_density_continuous : Continuous (vlasovPhaseDensity cosDist 0) := by
  have hc : Continuous (Function.uncurry cosDist) := cosDist_contDiff.continuous
  refine MeasureTheory.continuous_of_dominated (F := fun x v => cosDist 0 (x, v))
    (bound := (Metric.closedBall (0 : Fin 1 → ℝ) 2).indicator fun _ => 1)
    (fun x => (hc.comp (Continuous.prodMk_right 0) |>.comp
      (Continuous.prodMk_right x)).aestronglyMeasurable) (fun x => ae_of_all _ fun v => ?_)
    ((integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall)
    (ae_of_all _ fun v => (hc.comp (Continuous.prodMk_right 0)).comp
      (Continuous.prodMk_left v))
  by_cases hv : v ∈ Metric.closedBall (0 : Fin 1 → ℝ) 2
  · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
    unfold cosDist
    rw [abs_of_nonneg energyBump.nonneg]
    exact energyBump.le_one
  · rw [Set.indicator_of_notMem hv, cosDist_eq_zero 0 x v (by simpa using hv), norm_zero]

theorem cosBackground_continuous : Continuous cosBackground := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry cosPot))) :=
    (cosPot_contDiff.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have h2 : ∀ i, Continuous fun x => vlasovPotDxx cosPot i 0 x := by
    intro i
    unfold vlasovPotDxx
    exact ((hD2.comp (Continuous.prodMk_right 0)).clm_apply continuous_const).clm_apply
      continuous_const
  unfold cosBackground
  have hρ := cosDist_density_continuous
  fun_prop

theorem cosDist_poisson (t : ℝ) (x : Fin 1 → ℝ) :
    -∑ i, vlasovPotDxx cosPot i t x = vlasovPhaseDensity cosDist t x - cosBackground x := by
  have hxx : ∀ i, vlasovPotDxx cosPot i t x = vlasovPotDxx cosPot i 0 x := by
    intro i
    simp only [vlasovPotDxx]
    rw [← shift_pair t x, cosPot_fderiv2_shift]
  simp only [hxx, cosBackground]
  change _ = vlasovPhaseDensity cosDist 0 x - _
  ring

/-- Non-vacuity with a nonzero field: torus energy conservation for the periodic stationary
solution. -/
example (t : ℝ) :
    vlasovTorusKinetic cosDist t + vlasovTorusFieldEnergy cosPot t =
      vlasovTorusKinetic cosDist 0 + vlasovTorusFieldEnergy cosPot 0 :=
  vlasov_torus_poisson_energy_conserved cosDist cosField cosPot cosBackground cosDist_contDiff
    cosPot_contDiff cosBackground_continuous cosDist_periodic cosPot_periodic cosDist_velocity
    cosDist_vlasov (fun _ _ _ => rfl) cosDist_poisson t

/-- Non-vacuity of the torus momentum balance for the periodic stationary solution. -/
example (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 0 * cosDist s z ∂(vlasovTorusMeasure 1))
      (-∫ x in vlasovCell 1, vlasovPotDx cosPot 0 t x * cosBackground x) t :=
  vlasov_torus_poisson_momentum_balance cosDist cosField cosPot cosBackground cosDist_contDiff
    cosPot_contDiff cosBackground_continuous cosDist_periodic cosPot_periodic cosDist_velocity
    cosDist_vlasov (fun _ _ _ => rfl) cosDist_poisson 0 t

/-- The periodic stationary solution is not the vacuum. -/
example : cosDist 0 (0, fun _ => 1) ≠ 0 := by
  rw [cosDist_ne_zero]
  exact one_ne_zero

/-- Known answer: the field of `φ = -cos(2πx)` is `E = ∂ₓ cos(2πx) = -2π sin(2πx)`. -/
example (t : ℝ) (x : Fin 1 → ℝ) :
    cosField t x 0 = -(2 * Real.pi) * Real.sin (2 * Real.pi * x 0) := by
  rw [cosField_eq]
  have h := (Real.hasDerivAt_cos (2 * Real.pi * x 0)).comp (x 0)
    ((hasDerivAt_id' (x 0)).const_mul (2 * Real.pi))
  rw [show cosProfile = Real.cos ∘ fun y => 2 * Real.pi * y from rfl, h.deriv]
  ring

/-! ## A self-consistent periodic solution with a nonzero field on `𝕋² × ℝ²`

Take `φ(x) = cos(2πx₀)` on the two-torus, `E = -∇φ = (2π sin 2πx₀, 0)`, and the energy profile
`f(x, v) = G(|v|²/2 + cos 2πx₀)` with `G(E) = -2π · smoothTransition(2 - E)`, so `G = -2π` for
`E ≤ 1` and `G = 0` for `E ≥ 2`. Then `f` is a stationary, periodic Vlasov solution vanishing for
`‖v‖ > 3`. In two velocity dimensions polar coordinates give
`ρ(x) = 2π ∫_{φ(x)}^{3} G = -4π² (1 - φ(x)) + 2π C` with `C = ∫₁³ G`, so Poisson's equation
`-Δφ = 4π² φ = ρ - n̄` holds exactly with the constant background `n̄ = 2πC - 4π²`; nothing is
reverse-engineered pointwise. The density `f` is signed (`f ≤ 0`): with the sign convention
`-Δφ = ρ - n̄` and force `+E`, a nonnegative stationary profile cannot satisfy this linear
relation. The field and its self-force density `∂₀∂₀φ ∂₀φ` are nonzero, so the periodic
self-force cancellation in `vlasov_torus_poisson_momentum_conserved` is exercised, in `d = 2`. -/

/-- Energy profile `G(E) = -2π · smoothTransition(2 - E)`. -/
noncomputable def sqProfile (E : ℝ) : ℝ := -(2 * Real.pi) * Real.smoothTransition (2 - E)

theorem sqProfile_contDiff : ContDiff ℝ 1 sqProfile :=
  contDiff_const.mul ((Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub contDiff_id))

theorem sqProfile_continuous : Continuous sqProfile := sqProfile_contDiff.continuous

theorem sqProfile_low {E : ℝ} (h : E ≤ 1) : sqProfile E = -(2 * Real.pi) := by
  rw [sqProfile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem sqProfile_high {E : ℝ} (h : 2 ≤ E) : sqProfile E = 0 := by
  rw [sqProfile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- Periodic potential `φ(x) = cos(2πx₀)` on `𝕋²`. -/
noncomputable def sqPot (_t : ℝ) (x : Fin 2 → ℝ) : ℝ := cosProfile (x 0)

/-- Stationary distribution `G(v₀²/2 + v₁²/2 + cos 2πx₀)`. -/
noncomputable def sqDist (_t : ℝ) (z : VlasovPhaseSpace 2) : ℝ :=
  sqProfile (z.2 0 ^ 2 / 2 + z.2 1 ^ 2 / 2 + cosProfile (z.1 0))

/-- Electric field `E = -∇φ`. -/
noncomputable def sqField (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => -vlasovPotDx sqPot i t x

/-- `C = ∫₁³ G`. -/
noncomputable def sqC : ℝ := ∫ τ in (1 : ℝ)..3, sqProfile τ

/-- Uniform neutralising background `n̄ = 2πC - 4π²`. -/
noncomputable def sqBackground : ℝ := 2 * Real.pi * sqC - 4 * Real.pi ^ 2

/-- First derivative of `cos(2πy)`. -/
noncomputable def cosD (y : ℝ) : ℝ := -(2 * Real.pi) * Real.sin (2 * Real.pi * y)

/-- Second derivative of `cos(2πy)`. -/
noncomputable def cosDD (y : ℝ) : ℝ := -(4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * y)

theorem cosProfile_hasDerivAt (y : ℝ) : HasDerivAt cosProfile (cosD y) y := by
  have h := (Real.hasDerivAt_cos (2 * Real.pi * y)).comp y
    ((hasDerivAt_id' y).const_mul (2 * Real.pi))
  exact h.congr_deriv (by unfold cosD; ring)

theorem cosD_hasDerivAt (y : ℝ) : HasDerivAt cosD (cosDD y) y := by
  have h := ((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
    ((hasDerivAt_id' y).const_mul (2 * Real.pi))).const_mul (-(2 * Real.pi))
  exact h.congr_deriv (by unfold cosDD; ring)

/-- Coordinate `x₀` of a point `(t, x)`. -/
noncomputable def sqL : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))

theorem sqL_apply (q : ℝ × (Fin 2 → ℝ)) : sqL q = q.2 0 := rfl

theorem sqPot_fderiv : fderiv ℝ (Function.uncurry sqPot) = fun q => cosD (q.2 0) • sqL := by
  funext q
  have h : Function.uncurry sqPot = cosProfile ∘ sqL := rfl
  rw [h]
  exact ((cosProfile_hasDerivAt (sqL q)).comp_hasFDerivAt q sqL.hasFDerivAt).fderiv

theorem sqPot_fderiv2 (q : ℝ × (Fin 2 → ℝ)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry sqPot)) q = (cosDD (q.2 0) • sqL).smulRight sqL := by
  rw [sqPot_fderiv]
  have h : (fun q : ℝ × (Fin 2 → ℝ) => cosD (q.2 0)) = cosD ∘ sqL := rfl
  have hc : HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) => cosD (q.2 0)) (cosDD (q.2 0) • sqL) q := by
    rw [h]
    exact (cosD_hasDerivAt (sqL q)).comp_hasFDerivAt q sqL.hasFDerivAt
  exact (hc.smul_const sqL).fderiv

theorem sqPot_Dx (i : Fin 2) (t : ℝ) (x : Fin 2 → ℝ) :
    vlasovPotDx sqPot i t x = cosD (x 0) * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 := by
  simp only [vlasovPotDx, sqPot_fderiv, smul_apply, sqL_apply, smul_eq_mul]

theorem sqPot_Dxx (i : Fin 2) (t : ℝ) (x : Fin 2 → ℝ) :
    vlasovPotDxx sqPot i t x =
      cosDD (x 0) * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 := by
  simp only [vlasovPotDxx, sqPot_fderiv2, ContinuousLinearMap.smulRight_apply,
    smul_apply, sqL_apply, smul_eq_mul]

theorem sqField_eq (t : ℝ) (x : Fin 2 → ℝ) :
    sqField t x 0 = 2 * Real.pi * Real.sin (2 * Real.pi * x 0) ∧ sqField t x 1 = 0 := by
  simp only [sqField, sqPot_Dx, cosD]
  constructor <;> simp

theorem sqPot_contDiff : ContDiff ℝ 2 (Function.uncurry sqPot) := by
  have h : Function.uncurry sqPot = fun p : ℝ × (Fin 2 → ℝ) => cosProfile (p.2 0) := rfl
  rw [h]
  exact cosProfile_contDiff.comp (by fun_prop)

theorem sqPot_periodic (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    sqPot t (x + Pi.single i 1) = sqPot t x := by
  fin_cases i <;> simp [sqPot, cosProfile_periodic]

theorem sqDist_contDiff : ContDiff ℝ 1 (Function.uncurry sqDist) := by
  have h : Function.uncurry sqDist = fun p : ℝ × VlasovPhaseSpace 2 =>
      sqProfile (p.2.2 0 ^ 2 / 2 + p.2.2 1 ^ 2 / 2 + cosProfile (p.2.1 0)) := rfl
  rw [h]
  exact sqProfile_contDiff.comp ((by fun_prop : ContDiff ℝ 1 fun p : ℝ × VlasovPhaseSpace 2 =>
    p.2.2 0 ^ 2 / 2 + p.2.2 1 ^ 2 / 2).add
      ((cosProfile_contDiff.of_le (by norm_num)).comp (by fun_prop)))

theorem sqDist_periodic (t : ℝ) (x v : Fin 2 → ℝ) (i : Fin 2) :
    sqDist t (x + Pi.single i 1, v) = sqDist t (x, v) := by
  fin_cases i <;> simp [sqDist, cosProfile_periodic]

theorem sqDist_eq_zero (t : ℝ) (x v : Fin 2 → ℝ) (hv : 3 < ‖v‖) : sqDist t (x, v) = 0 := by
  have hi : ∃ i, 3 < |v i| := by
    by_contra hcon
    push Not at hcon
    have : ‖v‖ ≤ 3 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hcon i
    linarith
  obtain ⟨i, hi⟩ := hi
  have hsq : 9 < v i ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg (v i)]) hi
    rw [sq_abs] at this
    nlinarith
  have hc : -1 ≤ cosProfile (x 0) := Real.neg_one_le_cos _
  refine sqProfile_high ?_
  fin_cases i <;> simp at hsq <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem sqDist_velocity (t₀ : ℝ) : ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v : Fin 2 → ℝ,
    R < ‖v‖ → sqDist t (x, v) = 0 :=
  ⟨3, fun t _ x v hv => sqDist_eq_zero t x v hv⟩

theorem sq_profile_vlasov (t : ℝ) (z : VlasovPhaseSpace 2) (w : Fin 2 → ℝ)
    (hE0 : w 0 = 2 * Real.pi * Real.sin (2 * Real.pi * z.1 0)) (hE1 : w 1 = 0) :
    fderiv ℝ (fun p : ℝ × VlasovPhaseSpace 2 =>
      sqProfile (p.2.2 0 ^ 2 / 2 + p.2.2 1 ^ 2 / 2 + cosProfile (p.2.1 0))) (t, z)
      (1, (z.2, w)) = 0 := by
  have hC : ContDiff ℝ 1 fun p : ℝ × VlasovPhaseSpace 2 =>
      sqProfile (p.2.2 0 ^ 2 / 2 + p.2.2 1 ^ 2 / 2 + cosProfile (p.2.1 0)) :=
    sqDist_contDiff
  have hL := ((hC.differentiable one_ne_zero) (t, z)).hasFDerivAt.hasLineDerivAt
    ((1 : ℝ), (z.2, w))
  have hline : (fun s : ℝ => (fun p : ℝ × VlasovPhaseSpace 2 =>
      sqProfile (p.2.2 0 ^ 2 / 2 + p.2.2 1 ^ 2 / 2 + cosProfile (p.2.1 0)))
        ((t, z) + s • ((1 : ℝ), (z.2, w)))) =
      fun s => sqProfile ((z.2 0 + s * w 0) ^ 2 / 2 + (z.2 1 + s * w 1) ^ 2 / 2 +
        cosProfile (z.1 0 + s * z.2 0)) := by
    funext s
    rfl
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hsq : ∀ (a b : ℝ), HasDerivAt (fun s : ℝ => (a + s * b) ^ 2 / 2) (a * b) 0 := by
    intro a b
    have h := ((hlin a b).pow 2).div_const 2
    convert h using 1
    simp
    ring
  have hcos : HasDerivAt (fun s : ℝ => cosProfile (z.1 0 + s * z.2 0)) (cosD (z.1 0) * z.2 0) 0 := by
    have hc := cosProfile_hasDerivAt (z.1 0 + 0 * z.2 0)
    rw [zero_mul, add_zero] at hc
    exact HasDerivAt.comp (h₂ := cosProfile) (h := fun s : ℝ => z.1 0 + s * z.2 0) 0
      (by simpa using hc) (hlin _ _)
  have hin : HasDerivAt (fun s : ℝ => (z.2 0 + s * w 0) ^ 2 / 2 + (z.2 1 + s * w 1) ^ 2 / 2 +
      cosProfile (z.1 0 + s * z.2 0)) (z.2 0 * w 0 + z.2 1 * w 1 + cosD (z.1 0) * z.2 0) 0 :=
    ((hsq (z.2 0) (w 0)).add (hsq (z.2 1) (w 1))).add hcos
  have hg : HasDerivAt sqProfile
      (deriv sqProfile ((z.2 0 + 0 * w 0) ^ 2 / 2 + (z.2 1 + 0 * w 1) ^ 2 / 2 +
        cosProfile (z.1 0 + 0 * z.2 0)))
      ((z.2 0 + 0 * w 0) ^ 2 / 2 + (z.2 1 + 0 * w 1) ^ 2 / 2 + cosProfile (z.1 0 + 0 * z.2 0)) :=
    ((sqProfile_contDiff.differentiable one_ne_zero) _).hasDerivAt
  have hcomp := HasDerivAt.comp (h₂ := sqProfile) (h := fun s : ℝ =>
    (z.2 0 + s * w 0) ^ 2 / 2 + (z.2 1 + s * w 1) ^ 2 / 2 + cosProfile (z.1 0 + s * z.2 0)) 0 hg hin
  have hzero : HasLineDerivAt ℝ (fun p : ℝ × VlasovPhaseSpace 2 =>
      sqProfile (p.2.2 0 ^ 2 / 2 + p.2.2 1 ^ 2 / 2 + cosProfile (p.2.1 0))) 0 (t, z)
      ((1 : ℝ), (z.2, w)) := by
    have h0 : HasDerivAt _ (0 : ℝ) (0 : ℝ) := hcomp.congr_deriv (by rw [hE0, hE1, cosD]; ring)
    unfold HasLineDerivAt
    rw [hline]
    exact h0
  exact hL.unique hzero

theorem sqDist_vlasov (t : ℝ) (z : VlasovPhaseSpace 2) :
    fderiv ℝ (Function.uncurry sqDist) (t, z) (1, (z.2, sqField t z.1)) = 0 :=
  sq_profile_vlasov t z _ (sqField_eq t z.1).1 (sqField_eq t z.1).2

/-- Polar coordinates: `∫_{ℝ²} G(|v|²/2 + s) dv = 2π ∫_s^3 G` for `-1 ≤ s ≤ 1`. -/
theorem sqProfile_velocity_integral (s : ℝ) (hs : -1 ≤ s) :
    ∫ v : Fin 2 → ℝ, sqProfile (v 0 ^ 2 / 2 + v 1 ^ 2 / 2 + s) =
      2 * Real.pi * ∫ τ in s..3, sqProfile τ := by
  set g : ℝ × ℝ → ℝ := fun p => sqProfile (p.1 ^ 2 / 2 + p.2 ^ 2 / 2 + s) with hg
  have h1 : ∫ v : Fin 2 → ℝ, sqProfile (v 0 ^ 2 / 2 + v 1 ^ 2 / 2 + s) = ∫ p, g p :=
    (volume_preserving_finTwoArrow ℝ).integral_comp' g
  have h2 : ∫ p, g p = ∫ p in polarCoord.target, (p.1 * sqProfile (p.1 ^ 2 / 2 + s)) * 1 := by
    rw [← integral_comp_polarCoord_symm g]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hg, polarCoord_symm_apply, smul_eq_mul, mul_one]
    congr 2
    have := Real.sin_sq_add_cos_sq p.2
    linear_combination (p.1 ^ 2 / 2) * this
  have h3 : ∫ p in polarCoord.target, (p.1 * sqProfile (p.1 ^ 2 / 2 + s)) * 1 =
      (∫ r in Ioi (0 : ℝ), r * sqProfile (r ^ 2 / 2 + s)) * ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    rw [polarCoord_target, Measure.volume_eq_prod]
    exact setIntegral_prod_mul (fun r => r * sqProfile (r ^ 2 / 2 + s)) (fun _ => (1 : ℝ)) _ _
  have h4 : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul,
      mul_one]
    ring
  have hcont : Continuous fun r : ℝ => r * sqProfile (r ^ 2 / 2 + s) :=
    continuous_id.mul (sqProfile_continuous.comp (by fun_prop))
  have h5 : ∫ r in Ioi (0 : ℝ), r * sqProfile (r ^ 2 / 2 + s) =
      ∫ r in (0 : ℝ)..3, r * sqProfile (r ^ 2 / 2 + s) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun r hr => ?_
    have hr3 : 3 < r := by
      simp only [mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hr
      exact hr.2 hr.1
    rw [sqProfile_high (by nlinarith), mul_zero]
  set Γ : ℝ → ℝ := fun u => ∫ τ in (3 : ℝ)..u, sqProfile τ with hΓ
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 3,
      HasDerivAt (fun r => Γ (r ^ 2 / 2 + s)) (r * sqProfile (r ^ 2 / 2 + s)) r := by
    intro r _
    have hin : HasDerivAt (fun r : ℝ => r ^ 2 / 2 + s) r r := by
      have h := ((hasDerivAt_pow 2 r).div_const 2).add_const s
      convert h using 1
      push_cast
      ring
    have hG := (sqProfile_continuous.integral_hasStrictDerivAt 3 (r ^ 2 / 2 + s)).hasDerivAt
    exact (hG.comp r hin).congr_deriv (mul_comm _ _)
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 3)
  have hΓtop : Γ (3 ^ 2 / 2 + s) = 0 := by
    simp only [hΓ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => ?_]
    · simp
    have : 3 ≤ τ := by
      rcases le_total (3 : ℝ) (3 ^ 2 / 2 + s) with h | h
      · rw [uIcc_of_le h] at hτ; exact hτ.1
      · rw [uIcc_of_ge h] at hτ; linarith [hτ.1]
    exact sqProfile_high (by linarith)
  have hΓs : Γ (0 ^ 2 / 2 + s) = -∫ τ in s..3, sqProfile τ := by
    simp only [hΓ]
    rw [show (0 : ℝ) ^ 2 / 2 + s = s by ring, intervalIntegral.integral_symm]
  rw [h1, h2, h3, h4, h5, h6, hΓtop, hΓs]
  ring

theorem sqDist_density (t : ℝ) (x : Fin 2 → ℝ) :
    vlasovPhaseDensity sqDist t x =
      2 * Real.pi * ((1 - cosProfile (x 0)) * -(2 * Real.pi) + sqC) := by
  have hc1 : cosProfile (x 0) ≤ 1 := Real.cos_le_one _
  have hc0 : -1 ≤ cosProfile (x 0) := Real.neg_one_le_cos _
  have h := sqProfile_velocity_integral (cosProfile (x 0)) hc0
  simp only [vlasovPhaseDensity, sqDist]
  rw [h, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (sqProfile_continuous.intervalIntegrable _ _) (sqProfile_continuous.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_congr (g := fun _ => -(2 * Real.pi)) fun τ hτ => ?_]
  · rw [intervalIntegral.integral_const, smul_eq_mul, sqC]
  rw [uIcc_of_le hc1] at hτ
  exact sqProfile_low hτ.2

theorem sqDist_poisson (t : ℝ) (x : Fin 2 → ℝ) :
    -∑ i, vlasovPotDxx sqPot i t x = vlasovPhaseDensity sqDist t x - sqBackground := by
  have hs0 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := Pi.single_eq_same _ _
  have hs1 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 :=
    Pi.single_eq_of_ne (by decide) _
  rw [sqDist_density, Fin.sum_univ_two, sqPot_Dxx, sqPot_Dxx, hs0, hs1, cosDD, sqBackground,
    cosProfile]
  ring

/-- Non-vacuity in `d = 2` with a nonzero field: torus momentum conservation for the
self-consistent stationary solution with the uniform background `n̄ = 2πC - 4π²`. -/
example (k : Fin 2) (t : ℝ) :
    ∫ z, z.2 k * sqDist t z ∂(vlasovTorusMeasure 2) =
      ∫ z, z.2 k * sqDist 0 z ∂(vlasovTorusMeasure 2) :=
  vlasov_torus_poisson_momentum_conserved sqDist sqField sqPot sqBackground sqDist_contDiff
    sqPot_contDiff sqDist_periodic sqPot_periodic sqDist_velocity sqDist_vlasov
    (fun _ _ _ => rfl) sqDist_poisson k t

/-- Non-vacuity in `d = 2`: torus energy conservation for the same solution. -/
example (t : ℝ) :
    vlasovTorusKinetic sqDist t + vlasovTorusFieldEnergy sqPot t =
      vlasovTorusKinetic sqDist 0 + vlasovTorusFieldEnergy sqPot 0 :=
  vlasov_torus_poisson_energy_conserved sqDist sqField sqPot (fun _ => sqBackground)
    sqDist_contDiff sqPot_contDiff continuous_const sqDist_periodic sqPot_periodic
    sqDist_velocity sqDist_vlasov (fun _ _ _ => rfl) sqDist_poisson t

/-- The solution is not the vacuum: `f(0, 0, 0) = -2π`. -/
example : sqDist 0 (0, 0) = -(2 * Real.pi) :=
  sqProfile_low (by simp [cosProfile])

/-- Known answer: the self-force density `∂₀∂₀φ ∂₀φ` at `x₀ = 1/8` is `4π³`, so it is
nonzero and the cancellation is over the period, not pointwise. -/
example (t : ℝ) :
    vlasovPotDxx sqPot 0 t (fun _ => 1 / 8) * vlasovPotDx sqPot 0 t (fun _ => 1 / 8) =
      4 * Real.pi ^ 3 := by
  rw [sqPot_Dxx, sqPot_Dx]
  have h : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
  simp only [Pi.single_eq_same, mul_one, cosDD, cosD, h, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (2 * Real.pi ^ 3) * h2

end CoelestisTest.Plasma
