import Coelestis.Microstructure.CobleFaceEquilibrium

/-!
# Tests for MK-18 · Coble creep from conservation, face equilibrium and the mass balance

* Known answer of the face law: the equilibrium concentration at a face under normal stress `2`
  with `c₀ = Ω = 1`, `kT = 2` is `e`.
* Non-vacuity of every hypothesis of `coble_strain_rate_of_face_equilibrium`: the time-independent
  linear vacancy field on `[0, 1]` between `exp σ` and `exp (-σ)` (`c₀ = Ω = kT = D_gb,v = 1`), its
  Fick flux, and a unit grain elongating at the rate set by that flux. The theorem then gives the
  known answer `ε̇(σ) = 2 sinh σ` for `δ = 1`.
-/

set_option autoImplicit false

open Filter Topology Set

namespace CoelestisTest.Microstructure.CobleFaceEquilibrium

open Coelestis.Microstructure

/-- Known answer: `kT ln(c/c₀) − sΩ = 0` with `s = 2`, `kT = 2`, `c₀ = Ω = 1` forces `c = e`. -/
example (c : ℝ) (hc : 0 < c) (hEquil : 2 * Real.log (c / 1) - 2 * 1 = 0) : c = Real.exp 1 := by
  rw [vacancy_face_concentration c 1 2 1 2 two_pos one_pos hc hEquil]
  norm_num

/-- Slope of the linear field at stress `σ`. -/
noncomputable def slope (σ : ℝ) : ℝ := Real.exp (-σ) - Real.exp σ

/-- The time-independent linear vacancy field at stress `σ`. -/
noncomputable def field (σ : ℝ) (_t : ℝ) : ℝ → ℝ := fun x => Real.exp σ + slope σ * x

/-- Its Fick flux with `D_gb,v = 1`. -/
noncomputable def flux (σ : ℝ) : ℝ → ℝ := fun _ => -1 * slope σ

lemma field_hasDerivAt (σ t x : ℝ) : HasDerivAt (field σ t) (slope σ) x := by
  show HasDerivAt (fun y => Real.exp σ + slope σ * y) (slope σ) x
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (slope σ)).const_add (Real.exp σ)

lemma field_deriv (σ t : ℝ) : deriv (field σ t) = fun _ => slope σ :=
  funext fun x => (field_hasDerivAt σ t x).deriv

lemma field_diff (σ t : ℝ) : Differentiable ℝ (field σ t) :=
  fun x => (field_hasDerivAt σ t x).differentiableAt

lemma field_diff2 (σ t : ℝ) : Differentiable ℝ (deriv (field σ t)) := by
  rw [field_deriv]
  exact differentiable_const _

lemma flux_fick (σ x : ℝ) : flux σ x = -1 * deriv (field σ 0) x := by
  rw [field_deriv]
  rfl

lemma field_continuity (σ : ℝ) :
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => field σ t x) (-deriv (flux σ) x) 0 := by
  intro x _
  have hFlux : deriv (flux σ) x = 0 := by
    show deriv (fun _ : ℝ => -1 * slope σ) x = 0
    exact deriv_const x _
  rw [hFlux, neg_zero]
  exact hasDerivAt_const 0 _

lemma field_stationary (σ : ℝ) :
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => field σ t x) 0 0 :=
  fun _ _ => hasDerivAt_const 0 _

lemma field_left (σ : ℝ) : field σ 0 0 = Real.exp σ := by
  simp [field]

lemma field_right (σ : ℝ) : field σ 0 1 = Real.exp (-σ) := by
  simp only [field, slope]
  ring

lemma equil_tensile (σ : ℝ) : 1 * Real.log (field σ 0 0 / 1) - σ * 1 = 0 := by
  rw [field_left, div_one, Real.log_exp]
  ring

lemma equil_compressive (σ : ℝ) : 1 * Real.log (field σ 0 1 / 1) - (-σ) * 1 = 0 := by
  rw [field_right, div_one, Real.log_exp]
  ring

/-- The grain elongates at the rate `j(0) Ω / d` set by the flux (all constants `1`). -/
noncomputable def grainLength (σ : ℝ) : ℝ → ℝ := fun s => 1 + flux σ 0 * s

lemma grainLength_deposit (σ : ℝ) :
    deriv (grainLength σ) 0 * (1 * 1) = (1 * 1) * flux σ 0 * 1 := by
  have hRate : HasDerivAt (grainLength σ) (flux σ 0) 0 := by
    show HasDerivAt (fun s => 1 + flux σ 0 * s) (flux σ 0) 0
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (flux σ 0)).const_add 1
  rw [hRate.deriv]
  ring

/-- Non-vacuity of all hypotheses together, with the known answer `ε̇(σ) = 2 sinh σ`. -/
example : ∀ σ : ℝ, deriv (grainLength σ) 0 / grainLength σ 0 =
    2 * 1 * 1 / 1 ^ 3 * Real.sinh (σ * 1 / 1) :=
  (coble_strain_rate_of_face_equilibrium field flux grainLength (fun _ _ => 1)
    1 1 1 1 1 1 1 1 0 0 one_pos zero_le_one one_pos one_pos one_pos one_pos one_pos
    ⟨le_rfl, zero_le_one⟩
    (fun σ => field_diff σ 0) (fun σ => field_diff2 σ 0) flux_fick field_continuity
    field_stationary (fun σ => by rw [field_left]; exact Real.exp_pos σ)
    (fun σ => by rw [field_right]; exact Real.exp_pos (-σ)) equil_tensile equil_compressive
    (fun σ => by simp [grainLength]) (fun _ => rfl) grainLength_deposit (by norm_num)).1

end CoelestisTest.Microstructure.CobleFaceEquilibrium
