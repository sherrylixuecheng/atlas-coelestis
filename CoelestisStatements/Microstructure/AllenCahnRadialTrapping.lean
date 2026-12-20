import CoelestisStatements.Microstructure.AllenCahnMovingCubic
import CoelestisStatements.Microstructure.AllenCahnSphericalBarrier

/-!
# MK-14 · Radial Allen–Cahn interface confinement

On a moving tube around a sphere with R' = -m/R, compare a classical
solution against the two translated standing waves. The radius error is
at most the initial margin plus the accumulated speed allowance, provided
ordering holds initially and at the two lateral boundaries. This is a
local result before extinction, not global convergence for general fronts.
-/

set_option autoImplicit false
open Set
namespace Coelestis.Microstructure

noncomputable def acRadialWave (ε : ℝ) (r : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  allenCahnWave ε (p.2 - r p.1)

theorem ac_wave_regular (ε : ℝ) :
    Differentiable ℝ (allenCahnWave ε) ∧ Differentiable ℝ (deriv (allenCahnWave ε)) := by
  let w : ℝ := Real.sqrt 2 * ε
  have linear : ContDiff ℝ 2 (fun x : ℝ => x / w) := contDiff_id.div_const w
  have smooth : ContDiff ℝ 2 (allenCahnWave ε) := by
    change ContDiff ℝ 2 (fun x => Real.tanh (x / w))
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.contDiff_sinh.comp linear).div (Real.contDiff_cosh.comp linear)
      (fun x => (Real.cosh_pos (x / w)).ne')
  exact ⟨smooth.differentiable (by norm_num),
    (ContDiff.deriv' (n := 1) smooth).differentiable (by norm_num)⟩

theorem ac_wave_shift_deriv (ε a : ℝ) :
    deriv (fun x => allenCahnWave ε (x - a)) = fun x => deriv (allenCahnWave ε) (x - a) := by
  let shift (x : ℝ) := x - a
  funext x
  have hshift : HasDerivAt shift 1 x := (hasDerivAt_id x).sub_const a
  change deriv (allenCahnWave ε ∘ shift) x = deriv (allenCahnWave ε) (shift x)
  rw [deriv_comp x ((ac_wave_regular ε).1 _), hshift.deriv, mul_one]
  exact hshift.differentiableAt

theorem ac_radial_residual {ε : ℝ} (hε : 0 < ε) (r : ℝ → ℝ) (t x v m : ℝ)
    (hr : HasDerivAt r v t) :
    deriv (fun s => acRadialWave ε r (s,x)) t -
      (deriv (deriv (fun y => acRadialWave ε r (t,y))) x +
        m / x * deriv (fun y => acRadialWave ε r (t,y)) x +
        1 / ε ^ 2 * (acRadialWave ε r (t,x) - acRadialWave ε r (t,x) ^ 3)) =
      deriv (allenCahnWave ε) (x - r t) * (-v - m / x) := by
  let f := allenCahnWave ε
  let s := x - r t
  have hs : HasDerivAt (fun y => x - r y) (-v) t := hr.const_sub x
  have time_deriv : deriv (fun y => f (x - r y)) t = deriv f s * (-v) := by
    have hw : HasDerivAt f (deriv f s) s := ((ac_wave_regular ε).1 s).hasDerivAt
    exact (hw.comp t hs).deriv
  have space_deriv : deriv (fun y => f (y - r t)) = fun y => deriv f (y - r t) :=
    ac_wave_shift_deriv ε (r t)
  have hs' : HasDerivAt (fun y => y - r t) 1 x := (hasDerivAt_id x).sub_const _
  have space_second : deriv (fun y => deriv f (y - r t)) x = deriv (deriv f) s := by
    calc
      _ = deriv (deriv f) s * 1 :=
        (((ac_wave_regular ε).2 s).hasDerivAt.comp x hs').deriv
      _ = _ := mul_one _
  change deriv (fun y => f (x - r y)) t -
    (deriv (deriv (fun y => f (y - r t))) x +
      m / x * deriv (fun y => f (y - r t)) x + 1 / ε^2 * (f s - f s^3)) = _
  rw [time_deriv, space_deriv, space_second]
  have wave_balance : deriv (deriv f) s + 1 / ε^2 * (f s - f s^3) = 0 := by
    have h := allenCahnWave_ode hε s
    have hs0 : deriv (deriv f) s = (f s ^ 3 - f s) / ε ^ 2 := by
      apply (eq_div_iff (pow_ne_zero 2 hε.ne')).mpr
      rw [mul_comm]
      exact h
    rw [hs0]
    ring
  change deriv f s * (-v) -
    (deriv (deriv f) s + m / x * deriv f s + 1 / ε^2 * (f s - f s^3)) =
      deriv f s * (-v - m / x)
  linear_combination -wave_balance

theorem ac_radial_zero_trapping (u : ℝ × ℝ → ℝ) (R η : ℝ → ℝ)
    (T ε m δ : ℝ) (hT : 0 < T) (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 < δ)
    (hr : Differentiable ℝ R) (he : Differentiable ℝ η)
    (hR : ∀ t ∈ Icc 0 T, δ < R t)
    (hflow : ∀ t ∈ Ioc 0 T, HasDerivAt R (-(m / R t)) t)
    (hspeed : ∀ t ∈ Ioc 0 T, m * δ / (R t * (R t - δ)) ≤ deriv η t)
    (hu : Continuous u)
    (hut : ∀ x, Differentiable ℝ (fun t => u (t,x)))
    (hux : ∀ t, Differentiable ℝ (fun x => u (t,x)))
    (huxx : ∀ t, Differentiable ℝ (deriv (fun x => u (t,x))))
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (R t - δ) (R t + δ),
      deriv (fun s => u (s,x)) t = deriv (deriv (fun y => u (t,y))) x +
        m / x * deriv (fun y => u (t,y)) x + 1 / ε ^ 2 * (u (t,x) - u (t,x) ^ 3))
    (hbd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (R t - δ) (R t + δ),
      t = 0 ∨ x = R t - δ ∨ x = R t + δ →
      acRadialWave ε (R + η) (t,x) ≤ u (t,x) ∧ u (t,x) ≤ acRadialWave ε (R - η) (t,x)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (R t - δ) (R t + δ), u (t,x) = 0 → |x - R t| ≤ η t := by
  let a (t : ℝ) := R t - δ
  let b (t : ℝ) := R t + δ
  have a_cont : Continuous a := hr.continuous.sub continuous_const
  have b_cont : Continuous b := hr.continuous.add continuous_const
  have a_lt_b (t : ℝ) (_ : t ∈ Icc 0 T) : a t < b t := by
    change R t - δ < R t + δ
    linarith
  have initial (x : ℝ) (hx : x ∈ Icc (a 0) (b 0)) :=
    hbd 0 ⟨le_rfl, hT.le⟩ x hx (.inl rfl)
  have edge (t : ℝ) (ht : t ∈ Icc 0 T) :
      (acRadialWave ε (R + η) (t,a t) ≤ u (t,a t) ∧
        u (t,a t) ≤ acRadialWave ε (R - η) (t,a t)) ∧
      (acRadialWave ε (R + η) (t,b t) ≤ u (t,b t) ∧
        u (t,b t) ≤ acRadialWave ε (R - η) (t,b t)) :=
    ⟨hbd t ht (a t) ⟨le_rfl, (a_lt_b t ht).le⟩ (.inr (.inl rfl)),
      hbd t ht (b t) ⟨(a_lt_b t ht).le, le_rfl⟩ (.inr (.inr rfl))⟩
  have error (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo (a t) (b t)) :
      -deriv η t ≤ m / R t - m / x ∧ m / R t - m / x ≤ deriv η t := by
    change R t - δ < x ∧ x < R t + δ at hx
    have displacement : |x - R t| ≤ δ :=
      abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have h := allenCahn_sphere_distance_error _ _ _ _ hm hδ.le
      (hR t ⟨ht.1.le, ht.2⟩) displacement
    exact abs_le.mp (h.trans (hspeed t ht))
  let L := acRadialWave ε (R + η)
  let U := acRadialWave ε (R - η)
  have derivatives (r : ℝ → ℝ) (hdr : Differentiable ℝ r) :
      Continuous (acRadialWave ε r) ∧
        (∀ x, Differentiable ℝ (fun t => acRadialWave ε r (t,x))) ∧
        (∀ t, Differentiable ℝ (fun x => acRadialWave ε r (t,x))) ∧
        (∀ t, Differentiable ℝ (deriv (fun x => acRadialWave ε r (t,x)))) := by
    obtain ⟨hW, hW'⟩ := ac_wave_regular ε
    refine ⟨hW.continuous.comp (continuous_snd.sub (hdr.continuous.comp continuous_fst)),
      fun x => hW.comp ((differentiable_const x).sub hdr),
      fun t => hW.comp (differentiable_id.sub_const (r t)), fun t => ?_⟩
    have h := hW'.comp (differentiable_id.sub_const (r t))
    change Differentiable ℝ (deriv (fun x => allenCahnWave ε (x - r t)))
    rwa [ac_wave_shift_deriv]
  have pde_le (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo (a t) (b t)) :
      deriv (fun s => L (s,x)) t ≤
        deriv (deriv (fun y => L (t,y))) x + m / x * deriv (fun y => L (t,y)) x +
          1 / ε^2 * (L (t,x) - L (t,x)^3) := by
    apply sub_nonpos.mp
    change _ ≤ (0 : ℝ)
    rw [show L = acRadialWave ε (R + η) from rfl,
      ac_radial_residual hε _ t x _ m ((hflow t ht).add (he t).hasDerivAt)]
    exact mul_nonpos_of_nonneg_of_nonpos (allenCahnWave_deriv_pos hε _).le
      (by linarith [(error t ht x hx).2])
  have pde_ge (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) (hx : x ∈ Ioo (a t) (b t)) :
      deriv (deriv (fun y => U (t,y))) x + m / x * deriv (fun y => U (t,y)) x +
        1 / ε^2 * (U (t,x) - U (t,x)^3) ≤ deriv (fun s => U (s,x)) t := by
    apply sub_nonneg.mp
    change (0 : ℝ) ≤ _
    rw [show U = acRadialWave ε (R - η) from rfl,
      ac_radial_residual hε _ t x _ m ((hflow t ht).sub (he t).hasDerivAt)]
    exact mul_nonneg (allenCahnWave_deriv_pos hε _).le
      (by linarith [(error t ht x hx).1])
  obtain ⟨lc, lt, lx, lxx⟩ := derivatives (R + η) (hr.add he)
  obtain ⟨uc, ut, ux, uxx⟩ := derivatives (R - η) (hr.sub he)
  have lower := allenCahn_moving_cubic_comparison L u (fun _ => 1) (fun p => m / p.2)
    a b T (1 / ε^2) hT a_cont b_cont a_lt_b (fun _ => zero_le_one) (by positivity)
    lc hu lt hut lx hux lxx huxx (fun x hx => (initial x hx).1)
    (fun t ht => ⟨(edge t ht).1.1, (edge t ht).2.1⟩)
    (fun t ht x hx => by simpa only [one_mul] using pde_le t ht x hx)
    (fun t ht x hx => by simp only [one_mul, hpde t ht x hx, le_rfl])
  have upper := allenCahn_moving_cubic_comparison u U (fun _ => 1) (fun p => m / p.2)
    a b T (1 / ε^2) hT a_cont b_cont a_lt_b (fun _ => zero_le_one) (by positivity)
    hu uc hut ut hux ux huxx uxx (fun x hx => (initial x hx).2)
    (fun t ht => ⟨(edge t ht).1.2, (edge t ht).2.2⟩)
    (fun t ht x hx => by simp only [one_mul, hpde t ht x hx, le_rfl])
    (fun t ht x hx => by simpa only [one_mul] using pde_ge t ht x hx)
  have sign (y : ℝ) : allenCahnWave ε y ≤ 0 ↔ y ≤ 0 := by
    have strict := strictMono_of_deriv_pos (allenCahnWave_deriv_pos hε)
    have at_zero : allenCahnWave ε 0 = 0 := by simp [allenCahnWave]
    simpa only [at_zero] using (strict.le_iff_le (a := y) (b := 0))
  intro t ht x hx hz
  have hlow : allenCahnWave ε (x - (R t + η t)) ≤ 0 := by
    simpa only [L, acRadialWave, Prod.fst, Prod.snd, Pi.add_apply, hz] using lower t ht x hx
  have hhigh : 0 ≤ allenCahnWave ε (x - (R t - η t)) := by
    simpa only [U, acRadialWave, Prod.fst, Prod.snd, Pi.sub_apply, hz] using upper t ht x hx
  have hright : 0 ≤ x - (R t - η t) := by
    by_contra! hn
    have hneg := (strictMono_of_deriv_pos (allenCahnWave_deriv_pos hε)) hn
    simp [allenCahnWave] at hneg
    exact (not_lt_of_ge hhigh) hneg
  rw [abs_le]
  constructor <;> linarith [(sign _).mp hlow]

end Coelestis.Microstructure
