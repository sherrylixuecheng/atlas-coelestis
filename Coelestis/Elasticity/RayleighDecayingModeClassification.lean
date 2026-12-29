import Coelestis.Elasticity.RayleighSurfaceWave
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# EA-63 · Completeness of decaying sagittal traveling quadrature

For a homogeneous isotropic plane-strain half-space, a subsonic traveling mode of the
form `u = U(z) sin(k(x−ct))`, `w = W(z) cos(k(x−ct))` has the decaying P/SV potential
representation if its horizontal profile tends to zero. The divergence and shear
amplitudes obey separate scalar ODEs. The two positive-depth growing terms are
excluded in order of their growth rates using the horizontal displacement itself.
The continuous surface traces give the existing free-surface secular equation.
The physical existence and uniqueness assertion is for the speed at a fixed
positive wave number. The global `C³` profiles supply ordinary derivatives at the
surface. Only one real quadrature is asserted here. Leaky modes, SH modes and
anisotropic media are outside this scope.
-/

namespace Coelestis.Elasticity

open Filter Set
open scoped Topology ContDiff

/-- A nonzero sagittal single-quadrature solution of the actual plane-strain equations and
the traction-free boundary condition. Horizontal displacement decays at positive depth. -/
def IsDecayingRayleighQuadrature (lam mu rho k c : ℝ) (U W : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 U ∧ ContDiff ℝ 3 W ∧ Tendsto U atTop (𝓝 0) ∧
    (∃ z ≥ 0, U z ≠ 0 ∨ W z ≠ 0) ∧
    PlaneNavierHalfSpace lam mu rho
      (fun t x z => U z * Real.sin (k * (x - c * t)))
      (fun t x z => W z * Real.cos (k * (x - c * t))) ∧
    TractionFreeSurface lam mu
      (fun t x z => U z * Real.sin (k * (x - c * t)))
      (fun t x z => W z * Real.cos (k * (x - c * t)))

private lemma sag_sin_x (p k c t x : ℝ) :
    deriv (fun y => p * Real.sin (k * (y - c * t))) x =
      p * k * Real.cos (k * (x - c * t)) := by
  have h := ((hasDerivAt_id' x).sub_const (c * t)).const_mul k
  exact (h.sin.const_mul p).deriv.trans (by ring)

private lemma sag_cos_x (p k c t x : ℝ) :
    deriv (fun y => p * Real.cos (k * (y - c * t))) x =
      -(p * k) * Real.sin (k * (x - c * t)) := by
  have h := ((hasDerivAt_id' x).sub_const (c * t)).const_mul k
  exact (h.cos.const_mul p).deriv.trans (by ring)

private lemma sag_sin_t (p k c x t : ℝ) :
    deriv (fun v => p * Real.sin (k * (x - c * v))) t =
      -(p * k * c) * Real.cos (k * (x - c * t)) := by
  have h := (((hasDerivAt_id' t).const_mul c).const_sub x).const_mul k
  exact (h.sin.const_mul p).deriv.trans (by ring)

private lemma sag_cos_t (p k c x t : ℝ) :
    deriv (fun v => p * Real.cos (k * (x - c * v))) t =
      p * k * c * Real.sin (k * (x - c * t)) := by
  have h := (((hasDerivAt_id' t).const_mul c).const_sub x).const_mul k
  exact (h.cos.const_mul p).deriv.trans (by ring)

private lemma sag_depth (f : ℝ → ℝ) (hf : Differentiable ℝ f) (s z : ℝ) :
    deriv (fun y => f y * s) z = deriv f z * s :=
  ((hf z).hasDerivAt.mul_const s).deriv

private lemma sag_deriv_eqOn {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0)) :
    EqOn (deriv f) (deriv g) (Ioi 0) := by
  intro z hz
  have hNear : ∀ᶠ y in 𝓝 z, y ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds hz
  have hEq : f =ᶠ[𝓝 z] g := hNear.mono fun _ hy => h hy
  exact Filter.EventuallyEq.deriv_eq hEq

private lemma sag_extend {f g : ℝ → ℝ} (h : EqOn f g (Ioi 0))
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) :
    EqOn f g (Ici 0) ∧ EqOn (deriv f) (deriv g) (Ici 0) := by
  rw [← closure_Ioi (0 : ℝ)]
  exact ⟨h.closure hf.continuous hg.continuous,
    (sag_deriv_eqOn h).closure (hf.continuous_deriv (by norm_num))
      (hg.continuous_deriv (by norm_num))⟩

private lemma sag_profile_equations
    (lam mu rho k c : ℝ) (hk : 0 < k) (U W : ℝ → ℝ)
    (hU : ContDiff ℝ 3 U) (hW : ContDiff ℝ 3 W)
    (hNav : PlaneNavierHalfSpace lam mu rho
      (fun t x z => U z * Real.sin (k * (x - c * t)))
      (fun t x z => W z * Real.cos (k * (x - c * t)))) :
    ∀ z > 0,
      rho * c ^ 2 * k ^ 2 * U z = (lam + 2 * mu) * k ^ 2 * U z -
        mu * deriv (deriv U) z + (lam + mu) * k * deriv W z ∧
      rho * c ^ 2 * k ^ 2 * W z = mu * k ^ 2 * W z -
        (lam + 2 * mu) * deriv (deriv W) z - (lam + mu) * k * deriv U z := by
  have hUd := hU.differentiable (by norm_num)
  have hWd := hW.differentiable (by norm_num)
  intro z hz
  have hx : k * (Real.pi / (2 * k) - c * 0) = Real.pi / 2 := by
    rw [mul_zero, sub_zero, mul_div_assoc', mul_comm k Real.pi, mul_div_mul_right _ _ hk.ne']
  have hP := (hNav 0 (Real.pi / (2 * k)) z hz).1
  have hS := (hNav 0 0 z hz).2
  simp only [sag_sin_t, sag_cos_t, sag_sin_x, sag_cos_x, sag_depth _ hWd,
    hx, Real.sin_pi_div_two, mul_one] at hP
  simp only [sag_sin_t, sag_cos_t, sag_sin_x, sag_cos_x, sag_depth _ hUd] at hS
  simp only [mul_zero, sub_zero, Real.cos_zero, mul_one] at hS
  exact ⟨by linear_combination -hP, by linear_combination -hS⟩

private lemma sag_exp_deriv (r z : ℝ) :
    HasDerivAt (fun y => Real.exp (r * y)) (r * Real.exp (r * z)) z := by
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id' z).const_mul r).exp

private lemma sag_exp_limit {r : ℝ} (hr : r < 0) :
    Tendsto (fun z : ℝ => Real.exp (r * z)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)

private lemma sag_exponential_solution (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : ContDiff ℝ 2 f)
    (hODE : ∀ z > 0, deriv (deriv f) z = r ^ 2 * f z) :
    ∃ p m : ℝ, EqOn f (fun z => p * Real.exp (r * z) + m * Real.exp (-r * z)) (Ioi 0) := by
  let F : ℝ → ℝ := fun z => (deriv f z + r * f z) * Real.exp (-r * z)
  let G : ℝ → ℝ := fun z => (deriv f z - r * f z) * Real.exp (r * z)
  have hF (z : ℝ) : HasDerivAt F
      ((deriv (deriv f) z + r * deriv f z) * Real.exp (-r * z) +
        (deriv f z + r * f z) * (-r * Real.exp (-r * z))) z := by
    have hd := (hf.differentiable (by norm_num) z).hasDerivAt
    have hdd := (hf.differentiable_deriv_two z).hasDerivAt
    exact (hdd.add (hd.const_mul r)).mul (sag_exp_deriv (-r) z)
  have hG (z : ℝ) : HasDerivAt G
      ((deriv (deriv f) z - r * deriv f z) * Real.exp (r * z) +
        (deriv f z - r * f z) * (r * Real.exp (r * z))) z := by
    have hd := (hf.differentiable (by norm_num) z).hasDerivAt
    have hdd := (hf.differentiable_deriv_two z).hasDerivAt
    exact (hdd.sub (hd.const_mul r)).mul (sag_exp_deriv r z)
  obtain ⟨P, hP⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected (fun z _ => (hF z).differentiableAt.differentiableWithinAt)
    (show EqOn (deriv F) 0 (Ioi 0) from fun z hz => by rw [(hF z).deriv, hODE z hz]; change _ = 0; ring)
  obtain ⟨M, hM⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected (fun z _ => (hG z).differentiableAt.differentiableWithinAt)
    (show EqOn (deriv G) 0 (Ioi 0) from fun z hz => by rw [(hG z).deriv, hODE z hz]; change _ = 0; ring)
  refine ⟨P / (2 * r), -M / (2 * r), fun z hz => ?_⟩
  have hp := congrArg (fun y => y * Real.exp (r * z)) (hP z hz)
  have hm := congrArg (fun y => y * Real.exp (-r * z)) (hM z hz)
  dsimp only [F, G] at hp hm
  have hexp : Real.exp (-r * z) * Real.exp (r * z) = 1 := by
    rw [← Real.exp_add, show -r * z + r * z = 0 by ring, Real.exp_zero]
  rw [mul_assoc, hexp, mul_one] at hp
  rw [mul_assoc, mul_comm (Real.exp (r * z)), hexp, mul_one] at hm
  change f z = P / (2 * r) * Real.exp (r * z) + (-M) / (2 * r) * Real.exp (-r * z)
  simp only [neg_mul] at hm ⊢
  field_simp [hr.ne']
  linear_combination hp - hm

private lemma sag_two_exponents (U : ℝ → ℝ) (r s P M Q N : ℝ)
    (hs : 0 < s) (hrs : s < r) (hU : Tendsto U atTop (𝓝 0))
    (hProfile : ∀ z > 0, U z = P * Real.exp (r * z) + M * Real.exp (-r * z) +
      Q * Real.exp (s * z) + N * Real.exp (-s * z)) :
    P = 0 ∧ Q = 0 := by
  have hr : 0 < r := hs.trans hrs
  have hR : Tendsto (fun z => U z * Real.exp (-r * z)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hU.mul (sag_exp_limit (neg_lt_zero.mpr hr))
  have hR' : Tendsto (fun z => P + M * Real.exp ((-r - r) * z) +
      Q * Real.exp ((s - r) * z) + N * Real.exp ((-s - r) * z)) atTop (𝓝 P) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_const_nhds (x := P)).add
        ((sag_exp_limit (show -r - r < 0 by linarith)).const_mul M)).add
          ((sag_exp_limit (sub_neg.mpr hrs)).const_mul Q)).add
            ((sag_exp_limit (show -s - r < 0 by linarith)).const_mul N)
  have hP : P = 0 := tendsto_nhds_unique_of_eventuallyEq hR' hR <|
    (eventually_gt_atTop (0 : ℝ)).mono fun z hz => by
      change P + M * Real.exp ((-r - r) * z) + Q * Real.exp ((s - r) * z) +
        N * Real.exp ((-s - r) * z) = U z * Real.exp (-r * z)
      rw [hProfile z hz]
      simp only [add_mul, mul_assoc, ← Real.exp_add]
      rw [show r * z + -r * z = 0 by ring, Real.exp_zero, mul_one,
        show -r * z + -r * z = (-r - r) * z by ring,
        show s * z + -r * z = (s - r) * z by ring,
        show -s * z + -r * z = (-s - r) * z by ring]
  have hS : Tendsto (fun z => U z * Real.exp (-s * z)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hU.mul (sag_exp_limit (neg_lt_zero.mpr hs))
  have hS' : Tendsto (fun z => M * Real.exp ((-r - s) * z) +
      Q + N * Real.exp ((-s - s) * z)) atTop (𝓝 Q) := by
    simpa only [mul_zero, zero_add, add_zero] using
      (((sag_exp_limit (show -r - s < 0 by linarith)).const_mul M).add
        (tendsto_const_nhds (x := Q))).add
          ((sag_exp_limit (show -s - s < 0 by linarith)).const_mul N)
  refine ⟨hP, tendsto_nhds_unique_of_eventuallyEq hS' hS ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [hProfile z hz, hP, zero_mul, zero_add]
  simp only [add_mul, mul_assoc, ← Real.exp_add]
  rw [show s * z + -s * z = 0 by ring, Real.exp_zero, mul_one,
    show -r * z + -s * z = (-r - s) * z by ring,
    show -s * z + -s * z = (-s - s) * z by ring]

private lemma sag_decay_rates (lam mu rho k c : ℝ)
    (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu) (hk : 0 < k)
    (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho)) :
    let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
    let b := Real.sqrt (1 - rho * c ^ 2 / mu)
    0 < k * b ∧ k * b < k * a ∧
      (lam + 2 * mu) * (k ^ 2 - (k * a) ^ 2) = rho * c ^ 2 * k ^ 2 ∧
      mu * (k ^ 2 - (k * b) ^ 2) = rho * c ^ 2 * k ^ 2 := by
  have hL : 0 < lam + 2 * mu := by linarith
  have hR : 0 < rho * c ^ 2 := by positivity
  have hX : rho * c ^ 2 / mu < 1 := by
    rw [div_lt_one hmu]
    have hSpeed := (lt_div_iff₀ hrho).mp ((Real.lt_sqrt hc.le).mp hcT)
    simpa only [mul_comm (c ^ 2) rho] using hSpeed
  have hfrac : rho * c ^ 2 / (lam + 2 * mu) < rho * c ^ 2 / mu :=
    div_lt_div_of_pos_left hR hmu (by linarith)
  have hb : 0 < 1 - rho * c ^ 2 / mu := by linarith
  have ha : 0 < 1 - rho * c ^ 2 / (lam + 2 * mu) := by linarith
  dsimp only
  refine ⟨mul_pos hk (Real.sqrt_pos.2 hb), mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt hb.le (by linarith)) hk, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt ha.le]
    field_simp
    ring
  · rw [mul_pow, Real.sq_sqrt hb.le]
    field_simp
    ring

private lemma sag_characteristic_odes (lam mu J k : ℝ)
    (U W : ℝ → ℝ) (hU : ContDiff ℝ 3 U) (hW : ContDiff ℝ 3 W)
    (hE : ∀ z > 0,
      J * U z = (lam + 2 * mu) * k ^ 2 * U z - mu * deriv (deriv U) z +
        (lam + mu) * k * deriv W z ∧
      J * W z = mu * k ^ 2 * W z - (lam + 2 * mu) * deriv (deriv W) z -
        (lam + mu) * k * deriv U z) :
    let L := lam + 2 * mu
    let D := fun z => k * U z + deriv W z
    let C := fun z => deriv U z + k * W z
    ContDiff ℝ 2 D ∧ ContDiff ℝ 2 C ∧
      ∀ z > 0, J * U z = L * k * D z - mu * deriv C z ∧
        J * W z = mu * k * C z - L * deriv D z ∧
        J * D z = L * (k ^ 2 * D z - deriv (deriv D) z) ∧
        J * C z = mu * (k ^ 2 * C z - deriv (deriv C) z) := by
  let L := lam + 2 * mu
  let D : ℝ → ℝ := fun z => k * U z + deriv W z
  let C : ℝ → ℝ := fun z => deriv U z + k * W z
  change ContDiff ℝ 2 D ∧ ContDiff ℝ 2 C ∧ _
  have hU' : ContDiff ℝ 2 (deriv U) := hU.deriv'
  have hW' : ContDiff ℝ 2 (deriv W) := hW.deriv'
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by norm_num)
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by norm_num)
  have hD : ContDiff ℝ 2 D := by dsimp only [D]; fun_prop
  have hC : ContDiff ℝ 2 C := by dsimp only [C]; fun_prop
  have hDz (z : ℝ) : HasDerivAt D (k * deriv U z + deriv (deriv W) z) z :=
    (((hU2.differentiable (by norm_num) z).hasDerivAt).const_mul k).add
      ((hW'.differentiable (by norm_num) z).hasDerivAt)
  have hCz (z : ℝ) : HasDerivAt C (deriv (deriv U) z + k * deriv W z) z :=
    ((hU'.differentiable (by norm_num) z).hasDerivAt).add
      (((hW2.differentiable (by norm_num) z).hasDerivAt).const_mul k)
  have hX : EqOn (fun z => J * U z) (fun z => L * k * D z - mu * deriv C z) (Ioi 0) := by
    intro z hz
    have hp := (hE z hz).1
    change J * U z = L * k * D z - mu * deriv C z
    rw [(hCz z).deriv]
    dsimp only [L, D]
    linear_combination hp
  have hZ : EqOn (fun z => J * W z) (fun z => mu * k * C z - L * deriv D z) (Ioi 0) := by
    intro z hz
    have hs := (hE z hz).2
    change J * W z = mu * k * C z - L * deriv D z
    rw [(hDz z).deriv]
    dsimp only [L, C]
    linear_combination hs
  refine ⟨hD, hC, fun z hz => ⟨hX hz, hZ hz, ?_, ?_⟩⟩
  · have hz' := sag_deriv_eqOn hZ (show z ∈ Ioi (0 : ℝ) from hz)
    have hLeft := ((hW2.differentiable (by norm_num) z).hasDerivAt.const_mul J).deriv
    have hRight := ((((hC.differentiable (by norm_num) z).hasDerivAt).const_mul (mu * k)).sub
      (((hD.differentiable_deriv_two z).hasDerivAt).const_mul L)).deriv
    change deriv (fun y => J * W y) z = deriv (fun y => mu * k * C y - L * deriv D y) z at hz'
    change deriv (fun y => mu * k * C y - L * deriv D y) z = _ at hRight
    rw [hLeft, hRight] at hz'
    change J * (k * U z + deriv W z) = _
    linear_combination k * hX (show z ∈ Ioi (0 : ℝ) from hz) + hz'
  · have hx' := sag_deriv_eqOn hX (show z ∈ Ioi (0 : ℝ) from hz)
    have hLeft := ((hU2.differentiable (by norm_num) z).hasDerivAt.const_mul J).deriv
    have hRight := ((((hD.differentiable (by norm_num) z).hasDerivAt).const_mul (L * k)).sub
      (((hC.differentiable_deriv_two z).hasDerivAt).const_mul mu)).deriv
    change deriv (fun y => J * U y) z = deriv (fun y => L * k * D y - mu * deriv C y) z at hx'
    change deriv (fun y => L * k * D y - mu * deriv C y) z = _ at hRight
    rw [hLeft, hRight] at hx'
    change J * (deriv U z + k * W z) = _
    linear_combination hx' + k * hZ (show z ∈ Ioi (0 : ℝ) from hz)

private lemma sag_exp_pair_deriv (p m r z : ℝ) :
    deriv (fun y => p * Real.exp (r * y) + m * Real.exp (-r * y)) z =
      p * (r * Real.exp (r * z)) + m * (-r * Real.exp (-r * z)) :=
  (((sag_exp_deriv r z).const_mul p).add ((sag_exp_deriv (-r) z).const_mul m)).deriv

private lemma sag_psv_profiles (lam mu rho k c : ℝ)
    (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho))
    (U W : ℝ → ℝ) (hU : ContDiff ℝ 3 U) (hW : ContDiff ℝ 3 W)
    (hDecay : Tendsto U atTop (𝓝 0))
    (hNav : PlaneNavierHalfSpace lam mu rho
      (fun t x z => U z * Real.sin (k * (x - c * t)))
      (fun t x z => W z * Real.cos (k * (x - c * t)))) :
    let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
    let b := Real.sqrt (1 - rho * c ^ 2 / mu)
    ∃ A B : ℝ,
      EqOn U (fun z => -(k * A) * Real.exp (-(k * a * z)) +
        k * b * B * Real.exp (-(k * b * z))) (Ioi 0) ∧
      EqOn W (fun z => -(k * a * A) * Real.exp (-(k * a * z)) +
        k * B * Real.exp (-(k * b * z))) (Ioi 0) := by
  let L := lam + 2 * mu
  let J := rho * c ^ 2 * k ^ 2
  let a := Real.sqrt (1 - rho * c ^ 2 / L)
  let b := Real.sqrt (1 - rho * c ^ 2 / mu)
  let r := k * a
  let s := k * b
  let D : ℝ → ℝ := fun z => k * U z + deriv W z
  let C : ℝ → ℝ := fun z => deriv U z + k * W z
  have hL : 0 < L := by dsimp only [L]; linarith
  have hJ : 0 < J := by dsimp only [J]; positivity
  have eRates : 0 < s ∧ s < r ∧ L * (k ^ 2 - r ^ 2) = J ∧ mu * (k ^ 2 - s ^ 2) = J :=
    sag_decay_rates lam mu rho k c hmu hrho hlm hk hc hcT
  obtain ⟨hs, hrs, hrateD, hrateC⟩ := eRates
  have hChar : ContDiff ℝ 2 D ∧ ContDiff ℝ 2 C ∧
      ∀ z > 0, J * U z = L * k * D z - mu * deriv C z ∧
        J * W z = mu * k * C z - L * deriv D z ∧
        J * D z = L * (k ^ 2 * D z - deriv (deriv D) z) ∧
        J * C z = mu * (k ^ 2 * C z - deriv (deriv C) z) :=
    sag_characteristic_odes lam mu J k U W hU hW
      (sag_profile_equations lam mu rho k c hk U W hU hW hNav)
  obtain ⟨hD, hC, hEquations⟩ := hChar
  have hODED (z : ℝ) (hz : 0 < z) : deriv (deriv D) z = r ^ 2 * D z := by
    apply mul_left_cancel₀ hL.ne'
    linear_combination (hEquations z hz).2.2.1 + D z * hrateD
  have hODEC (z : ℝ) (hz : 0 < z) : deriv (deriv C) z = s ^ 2 * C z := by
    apply mul_left_cancel₀ hmu.ne'
    linear_combination (hEquations z hz).2.2.2 + C z * hrateC
  obtain ⟨Dp, Dm, hDexp⟩ := sag_exponential_solution D r (hs.trans hrs) hD hODED
  obtain ⟨Cp, Cm, hCexp⟩ := sag_exponential_solution C s hs hC hODEC
  have hDexp' := sag_deriv_eqOn hDexp
  have hCexp' := sag_deriv_eqOn hCexp
  have hUexp (z : ℝ) (hz : 0 < z) :
      U z = (L * k * Dp / J) * Real.exp (r * z) + (L * k * Dm / J) * Real.exp (-r * z) +
        (-mu * s * Cp / J) * Real.exp (s * z) + (mu * s * Cm / J) * Real.exp (-s * z) := by
    have hp := (hEquations z hz).1
    rw [hDexp (show z ∈ Ioi 0 from hz), hCexp' (show z ∈ Ioi 0 from hz), sag_exp_pair_deriv] at hp
    calc
      U z = (L * k * (Dp * Real.exp (r * z) + Dm * Real.exp (-r * z)) -
          mu * (Cp * (s * Real.exp (s * z)) + Cm * (-s * Real.exp (-s * z)))) / J :=
        (eq_div_iff hJ.ne').mpr (by linear_combination hp)
      _ = _ := by ring
  obtain ⟨hDp, hCp⟩ := sag_two_exponents U r s _ _ _ _ hs hrs hDecay hUexp
  have hDp0 : Dp = 0 := by
    have h := (div_eq_zero_iff.mp hDp).resolve_right hJ.ne'
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hL.ne' hk.ne')
  have hCp0 : Cp = 0 := by
    have h := (div_eq_zero_iff.mp hCp).resolve_right hJ.ne'
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hmu.ne') hs.ne')
  let A := -L * Dm / J
  let B := mu * Cm / J
  change ∃ A B : ℝ,
    EqOn U (fun z => -(k * A) * Real.exp (-(k * a * z)) +
      k * b * B * Real.exp (-(k * b * z))) (Ioi 0) ∧
    EqOn W (fun z => -(k * a * A) * Real.exp (-(k * a * z)) +
      k * B * Real.exp (-(k * b * z))) (Ioi 0)
  refine ⟨A, B, ?_, ?_⟩
  · intro z hz
    have hp := hUexp z (show 0 < z from hz)
    rw [hDp0, hCp0] at hp
    change U z = -(k * A) * Real.exp (-(r * z)) + s * B * Real.exp (-(s * z))
    rw [hp]
    simp only [mul_zero, zero_div, zero_mul, zero_add, add_zero, neg_mul]
    dsimp only [A, B]
    ring
  · intro z hz
    have hp := (hEquations z (show 0 < z from hz)).2.1
    rw [hCexp hz, hDexp' hz, sag_exp_pair_deriv, hCp0, hDp0] at hp
    change W z = -(r * A) * Real.exp (-(r * z)) + k * B * Real.exp (-(s * z))
    simp only [zero_mul, zero_add, neg_mul] at hp ⊢
    dsimp only [A, B]
    calc
      W z = (mu * k * (Cm * Real.exp (-(s * z))) +
          L * (Dm * (r * Real.exp (-(r * z))))) / J :=
        (eq_div_iff hJ.ne').mpr (by linear_combination hp)
      _ = _ := by ring

/-- The actual decaying subsonic mode has the P/SV representation, including the
free-surface traces of the same P/SV field. -/
theorem rayleigh_decaying_quadrature_potentials
    (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho))
    (U W : ℝ → ℝ) (hMode : IsDecayingRayleighQuadrature lam mu rho k c U W) :
    let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
    let b := Real.sqrt (1 - rho * c ^ 2 / mu)
    ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ t x z : ℝ, 0 ≤ z →
        U z * Real.sin (k * (x - c * t)) = rayleighU k c a b A B t x z ∧
        W z * Real.cos (k * (x - c * t)) = rayleighW k c a b A B t x z) ∧
      TractionFreeSurface lam mu (rayleighU k c a b A B) (rayleighW k c a b A B) := by
  let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
  let b := Real.sqrt (1 - rho * c ^ 2 / mu)
  obtain ⟨hU, hW, hDecay, hNonzero, hNav, hTraction⟩ := hMode
  obtain ⟨A, B, hUeq, hWeq⟩ := sag_psv_profiles lam mu rho k c
    hmu hrho hlm hk hc hcT U W hU hW hDecay hNav
  let P : ℝ → ℝ := fun z => -(k * A) * Real.exp (-(k * a * z)) +
    k * b * B * Real.exp (-(k * b * z))
  let Q : ℝ → ℝ := fun z => -(k * a * A) * Real.exp (-(k * a * z)) +
    k * B * Real.exp (-(k * b * z))
  have hP : ContDiff ℝ 3 P := by dsimp only [P]; fun_prop
  have hQ : ContDiff ℝ 3 Q := by dsimp only [Q]; fun_prop
  have hUP : EqOn U P (Ioi 0) := hUeq
  have hWQ : EqOn W Q (Ioi 0) := hWeq
  obtain ⟨hUP0, hUP1⟩ := sag_extend hUP hU hP
  obtain ⟨hWQ0, hWQ1⟩ := sag_extend hWQ hW hQ
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! hAB
    obtain ⟨z, hz, hNZ⟩ := hNonzero
    have hp := hUP0 (show z ∈ Ici 0 from hz)
    have hq := hWQ0 (show z ∈ Ici 0 from hz)
    simp only [P, Q, hAB.1, hAB.2, mul_zero, neg_zero, zero_mul, add_zero] at hp hq
    exact hNZ.elim (fun h => h hp) (fun h => h hq)
  refine ⟨A, B, hAB, ?_, ?_⟩
  · intro t x z hz
    have hzp : z ∈ Ici (0 : ℝ) := hz
    exact ⟨congrArg (fun p => p * Real.sin (k * (x - c * t))) (hUP0 hzp),
      congrArg (fun q => q * Real.cos (k * (x - c * t))) (hWQ0 hzp)⟩
  · intro t x
    have h := hTraction t x
    have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := show (0 : ℝ) ≤ 0 from le_rfl
    have hUd := hU.differentiable (by norm_num)
    have hWd := hW.differentiable (by norm_num)
    have hPd := hP.differentiable (by norm_num)
    have hQd := hQ.differentiable (by norm_num)
    change mu * (deriv (fun z => P z * Real.sin (k * (x - c * t))) 0 +
        deriv (fun y => Q 0 * Real.cos (k * (y - c * t))) x) = 0 ∧
      lam * deriv (fun y => P 0 * Real.sin (k * (y - c * t))) x +
        (lam + 2 * mu) * deriv (fun z => Q z * Real.cos (k * (x - c * t))) 0 = 0
    simp only [sag_depth _ hUd, sag_depth _ hWd, sag_sin_x, sag_cos_x,
      hUP0 h0, hWQ0 h0, hUP1 h0, hWQ1 h0] at h
    simpa only [sag_depth _ hPd, sag_depth _ hQd, sag_sin_x, sag_cos_x] using h

private lemma sag_nonzero_surface (k a b A B : ℝ) (hk : 0 < k)
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    -(k * A) + k * b * B ≠ 0 ∨ -(k * a * A) + k * B ≠ 0 := by
  by_contra! hz
  have hab : a * b < 1 := by
    have := mul_le_mul_of_nonneg_right ha1.le hb
    linarith
  have eP : A = b * B := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination -hz.1
  have eQ : B = a * A := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination hz.2
  have hzB : (1 - a * b) * B = 0 := by
    linear_combination eQ + a * eP
  have hB : B = 0 := (mul_eq_zero.mp hzB).resolve_left (sub_ne_zero.mpr hab.ne')
  rw [hB, mul_zero] at eP
  exact hAB.elim (fun h => h eP) (fun h => h hB)

private lemma sag_potentials_iff_mode
    (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho)) :
    let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
    let b := Real.sqrt (1 - rho * c ^ 2 / mu)
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      PlaneNavierHalfSpace lam mu rho (rayleighU k c a b A B) (rayleighW k c a b A B) ∧
      TractionFreeSurface lam mu (rayleighU k c a b A B) (rayleighW k c a b A B)) ↔
    (∃ U W, IsDecayingRayleighQuadrature lam mu rho k c U W) := by
  let a := Real.sqrt (1 - rho * c ^ 2 / (lam + 2 * mu))
  let b := Real.sqrt (1 - rho * c ^ 2 / mu)
  have hL : 0 < lam + 2 * mu := by linarith
  have hRates : 0 < k * b ∧ k * b < k * a ∧
      (lam + 2 * mu) * (k ^ 2 - (k * a) ^ 2) = rho * c ^ 2 * k ^ 2 ∧
      mu * (k ^ 2 - (k * b) ^ 2) = rho * c ^ 2 * k ^ 2 :=
    sag_decay_rates lam mu rho k c hmu hrho hlm hk hc hcT
  obtain ⟨hb, hab, haEq, hbEq⟩ := hRates
  constructor
  · rintro ⟨A, B, hAB, hNav, hT⟩
    let P : ℝ → ℝ := fun z => -(k * A) * Real.exp (-(k * a * z)) +
      k * b * B * Real.exp (-(k * b * z))
    let Q : ℝ → ℝ := fun z => -(k * a * A) * Real.exp (-(k * a * z)) +
      k * B * Real.exp (-(k * b * z))
    refine ⟨P, Q, ?_, ?_, ?_, ⟨0, le_rfl, ?_⟩, hNav, hT⟩
    · dsimp only [P]; fun_prop
    · dsimp only [Q]; fun_prop
    · have hpa := (sag_exp_limit (neg_lt_zero.mpr (hb.trans hab))).const_mul (-(k * A))
      have hpb := (sag_exp_limit (neg_lt_zero.mpr hb)).const_mul (k * b * B)
      simpa only [P, mul_zero, add_zero, neg_mul] using hpa.add hpb
    · have ha1 : a < 1 := by
        dsimp only [a]
        apply (Real.sqrt_lt' one_pos).mpr
        have hRatio : 0 < rho * c ^ 2 / (lam + 2 * mu) := by positivity
        linarith
      have hb1 : b < 1 := by
        dsimp only [b]
        apply (Real.sqrt_lt' one_pos).mpr
        have hRatio : 0 < rho * c ^ 2 / mu := by positivity
        linarith
      simpa only [P, Q, mul_zero, neg_zero, Real.exp_zero, mul_one] using
        sag_nonzero_surface k a b A B hk (Real.sqrt_nonneg _) ha1 (Real.sqrt_nonneg _) hb1 hAB
  · rintro ⟨U, W, hMode⟩
    obtain ⟨A, B, hAB, -, hT⟩ := rayleigh_decaying_quadrature_potentials lam mu rho k c
      hmu hrho hlm hk hc hcT U W hMode
    have hPa : (lam + 2 * mu) * (1 - a ^ 2) = rho * c ^ 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hk.ne')
      linear_combination haEq
    have hSb : mu * (1 - b ^ 2) = rho * c ^ 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hk.ne')
      linear_combination hbEq
    exact ⟨A, B, hAB, rayleigh_ansatz_navier lam mu rho k c a b A B hPa hSb, hT⟩

/-- A subsonic speed supports a decaying traveling quadrature precisely at the
classical Rayleigh root. -/
theorem rayleigh_decaying_quadrature_iff
    (lam mu rho k c : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) (hc : 0 < c) (hcT : c < Real.sqrt (mu / rho)) :
    (∃ U W, IsDecayingRayleighQuadrature lam mu rho k c U W) ↔
      rayleighCubic (mu / (lam + 2 * mu)) (rho * c ^ 2 / mu) = 0 := by
  exact (sag_potentials_iff_mode lam mu rho k c hmu hrho hlm hk hc hcT).symm.trans
    (rayleigh_surface_wave_iff lam mu rho k c hmu hrho hlm hk hc hcT)

/-- At fixed positive wave number there is exactly one positive subsonic speed in
this class of nonzero decaying traveling modes. -/
theorem rayleigh_decaying_quadrature_unique_speed
    (lam mu rho k : ℝ) (hmu : 0 < mu) (hrho : 0 < rho) (hlm : 0 < lam + mu)
    (hk : 0 < k) :
    ∃! c : ℝ, 0 < c ∧ c < Real.sqrt (mu / rho) ∧
      ∃ U W, IsDecayingRayleighQuadrature lam mu rho k c U W := by
  obtain ⟨c, ⟨hc, hcT, hPot⟩, hUnique⟩ := rayleigh_surface_wave lam mu rho k hmu hrho hlm hk
  refine ⟨c, ⟨hc, hcT, (sag_potentials_iff_mode lam mu rho k c hmu hrho hlm hk hc hcT).mp hPot⟩, ?_⟩
  rintro v ⟨hv, hvT, hMode⟩
  exact hUnique v ⟨hv, hvT, (sag_potentials_iff_mode lam mu rho k v hmu hrho hlm hk hv hvT).mpr hMode⟩

end Coelestis.Elasticity
