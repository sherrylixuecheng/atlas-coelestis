import Coelestis.AdvancedQuantum.LandauTorusDegeneracy
import Mathlib.Analysis.ODE.ExistUnique

/-!
# QA-19 · `C²` eigenfunctions on the flux-`N` torus are the smooth Landau states

**Theory.** Round 1 (`AdvancedQuantum.LandauTorusDegeneracy`) counted the `C^∞` magnetic-periodic
eigenfunctions of every Landau level on the integer-flux torus: `N` of them. Here the smoothness
requirement is removed down to `C²`, the least regularity at which the pointwise Hamiltonian
`H = (Πₓ² + Π_y²)/(2m)` of `LandauLevels` is the classical second-order operator: every `C²`
solution of `H ψ = ħ ω_c (n + 1/2) ψ` on the plane obeying both magnetic boundary conditions is
already one of round 1's smooth states (in particular `C^∞`), and the `C²` level space still has
dimension `N`.

**Setting and assumptions.** Spinless particle of charge `e > 0`, mass `m > 0`, field `B > 0`,
Landau gauge `A = (0, B x)` (`α = 0`), rectangular torus `Lx × Ly` (`Lx, Ly > 0`) with
`T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (multiplier `χ ≡ 1`), integer flux `e B Lx Ly = 2π ħ N`.
The regularity class reached is `ContDiff ℝ 2` on `ℝ²`; weak (Sobolev, `L²_loc`) eigenfunctions are
not covered.

**Proof.** Expand in the periodic direction: `c_k(x) = ∫₀^{Ly} e^{−i k_y t} ψ(x, t) dt`.
Differentiation under the integral and integration by parts in `t` turn `H ψ = E ψ` into the
Weber equation `c_k'' = Q_k c_k`, `Q_k = ((ħ k_y − e B x)² − 2 m E)/ħ²`, for each `k`. For two
states `ψ₁, ψ₂` of the same level the Wronskian `c_r[ψ₁] c_r[∂ₓψ₂] − c_r[∂ₓψ₁] c_r[ψ₂]` is constant
in `x`; the flux shift `c_r(x + j Lx) = c_{r − jN}(x)` and Riemann–Lebesgue (from Parseval on
the circle, with `c_k[∂ₓψ]` bounded) force it to vanish. Uniqueness for the linear ODE system
(Mathlib's Grönwall-based `ODE_solution_unique_of_mem_Ioo`) then makes `c_r[ψ₁]` and `c_r[ψ₂]`
proportional. Hence evaluating `c_0, …, c_{N−1}` at one point each is injective on the `C²` level
space (Fourier uniqueness on the circle), so its dimension is at most `N`. It contains round 1's
smooth space, of dimension exactly `N`, so the two coincide.

**Not covered.** Weak or distributional eigenfunctions (`L²_loc` with weak derivatives), the
`L²(torus)` Hamiltonian domain and its spectral projections, other gauges, oblique lattices,
nontrivial multipliers `χ`, and the spin Zeeman term.

Catalogue: QA-19 (builds on QA-19.44, QA-46).
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter
open scoped ContDiff Topology Real Interval NNReal

namespace Coelestis.AdvancedQuantum

/-! ## Uniqueness and the Wronskian for `u'' = Q u` -/

section ODE

/-- A solution of `u'' = Q u` (continuous `Q`) with vanishing Cauchy data at one point vanishes. -/
private lemma rg_ode_unique {Q u u₁ : ℝ → ℂ} (hQ : Continuous Q)
    (hu : ∀ x, HasDerivAt u (u₁ x) x) (hu₁ : ∀ x, HasDerivAt u₁ (Q x * u x) x)
    {x₀ : ℝ} (h0 : u x₀ = 0) (h1 : u₁ x₀ = 0) (x : ℝ) : u x = 0 := by
  set a := min x x₀ - 1 with ha
  set b := max x x₀ + 1 with hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hQ.continuousOn
  set K : ℝ≥0 := Real.toNNReal (max M 1) with hKdef
  have hKval : (K : ℝ) = max M 1 := Real.coe_toNNReal _ (le_max_of_le_right zero_le_one)
  set v : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p => (p.2, Q t * p.1) with hvdef
  have hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) univ := by
    intro t ht
    have hQt : ‖Q t‖ ≤ (K : ℝ) := by
      rw [hKval]; exact le_max_of_le_left (hM t (Ioo_subset_Icc_self ht))
    have h1K : (1 : ℝ) ≤ K := by rw [hKval]; exact le_max_right _ _
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun p q => ?_)
    simp only [hvdef, Prod.dist_eq]
    refine max_le ?_ ?_
    · calc dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
        _ ≤ K * max (dist p.1 q.1) (dist p.2 q.2) :=
          le_mul_of_one_le_left (le_max_of_le_left dist_nonneg) h1K
    · rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
      calc ‖Q t‖ * dist p.1 q.1 ≤ K * dist p.1 q.1 :=
            mul_le_mul_of_nonneg_right hQt dist_nonneg
        _ ≤ K * max (dist p.1 q.1) (dist p.2 q.2) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) K.2
  have hx₀ : x₀ ∈ Ioo a b :=
    ⟨by have := min_le_right x x₀; linarith, by have := le_max_right x x₀; linarith⟩
  have hx : x ∈ Ioo a b :=
    ⟨by have := min_le_left x x₀; linarith, by have := le_max_left x x₀; linarith⟩
  have hF : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (u t, u₁ t)) (v t (u t, u₁ t)) t ∧
      (u t, u₁ t) ∈ (univ : Set (ℂ × ℂ)) := fun t _ => ⟨(hu t).prodMk (hu₁ t), mem_univ _⟩
  have hG : ∀ t ∈ Ioo a b, HasDerivAt (fun _ : ℝ => (0 : ℂ × ℂ)) (v t 0) t ∧
      (0 : ℂ × ℂ) ∈ (univ : Set (ℂ × ℂ)) := fun t _ =>
    ⟨(hasDerivAt_const t (0 : ℂ × ℂ)).congr_deriv (by ext <;> simp [hvdef]), mem_univ _⟩
  have hEq := ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) hv hx₀ hF hG
    (by simp [h0, h1])
  exact congrArg Prod.fst (hEq hx)

/-- The Wronskian of two solutions of `u'' = Q u` is constant. -/
lemma rg_wronskian_const {Q f f₁ g g₁ : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (Q x * f x) x)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (Q x * g x) x) (x y : ℝ) :
    f x * g₁ x - f₁ x * g x = f y * g₁ y - f₁ y * g y := by
  have hd : ∀ t, HasDerivAt (fun t => f t * g₁ t - f₁ t * g t) 0 t := fun t => by
    have := ((hf t).mul (hg₁ t)).sub ((hf₁ t).mul (hg t))
    convert this using 1
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x y

/-- Two solutions of `u'' = Q u` with vanishing Wronskian are proportional. -/
lemma rg_dependent {Q f f₁ g g₁ : ℝ → ℂ} (hQ : Continuous Q)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (Q x * f x) x)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (Q x * g x) x)
    (hW : ∀ x, f x * g₁ x - f₁ x * g x = 0) {x₁ : ℝ} (hgx : g x₁ ≠ 0) (x : ℝ) :
    f x = f x₁ / g x₁ * g x := by
  set c := f x₁ / g x₁ with hc
  have hu : ∀ x, HasDerivAt (fun t => f t - c * g t) (f₁ x - c * g₁ x) x := fun x =>
    (hf x).sub ((hg x).const_mul c)
  have hu₁ : ∀ x, HasDerivAt (fun t => f₁ t - c * g₁ t) (Q x * (f x - c * g x)) x := fun x => by
    have := (hf₁ x).sub ((hg₁ x).const_mul c)
    convert this using 1
    ring
  have hfx : f x₁ = c * g x₁ := by rw [hc, div_mul_cancel₀ _ hgx]
  have h0 : f x₁ - c * g x₁ = 0 := by rw [hfx, sub_self]
  have h1 : f₁ x₁ - c * g₁ x₁ = 0 := by
    have hw := hW x₁
    rw [hfx] at hw
    have : g x₁ * (f₁ x₁ - c * g₁ x₁) = 0 := by linear_combination -hw
    exact (mul_eq_zero.1 this).resolve_left hgx
  have := rg_ode_unique hQ hu hu₁ h0 h1 x
  linear_combination this

end ODE

/-! ## Fourier coefficients along the periodic direction -/

section Fourier

variable {Ly : ℝ}

/-- Differentiation of a Fourier coefficient under the integral, for a jointly continuous
function with a jointly continuous `x`-derivative. -/
lemma rgCoeff_hasDerivAt {F D : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hD : Continuous (Function.uncurry D))
    (hFD : ∀ x t, HasDerivAt (fun x' => F x' t) (D x t) x) (k : ℤ) (x₀ : ℝ) :
    HasDerivAt (ltdCoeff Ly k F) (ltdCoeff Ly k D x₀) x₀ := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := Ly))
    ).exists_bound_of_continuousOn hD.continuousOn
  have hcont : ∀ x, Continuous (fun t => ltdWave Ly k t * F x t) := fun x =>
    (ltdWave_continuous k).mul (slice_continuous hF x)
  have hcont' : ∀ x, Continuous (fun t => ltdWave Ly k t * D x t) := fun x =>
    (ltdWave_continuous k).mul (slice_continuous hD x)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x t => ltdWave Ly k t * F x t) (F' := fun x t => ltdWave Ly k t * D x t)
    (x₀ := x₀) (s := Metric.ball x₀ 1) (bound := fun _ => M) (a := 0) (b := Ly)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont x₀).intervalIntegrable _ _)
    ((hcont' x₀).aestronglyMeasurable)
    (ae_of_all _ fun t ht x hx => by
      rw [norm_mul, ltdWave_norm, one_mul]
      exact hM (x, t) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ x _ => (hFD x t).const_mul (ltdWave Ly k t))
  exact key.2

/-- Integration by parts against `e^{−i k_y t}` over one period. -/
private lemma rg_parts (hLy : 0 < Ly) {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') (hper : f Ly = f 0) (k : ℤ) :
    ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * f' t =
      (I * (ltdFreq Ly k : ℂ)) * ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * f t := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := Ly)
    (u := ltdWave Ly k) (u' := fun t => -(I * (ltdFreq Ly k : ℂ)) * ltdWave Ly k t)
    (v := f) (v' := f')
    (fun t _ => ltdWave_hasDerivAt k t) (fun t _ => hf t)
    ((continuous_const.mul (ltdWave_continuous k)).intervalIntegrable _ _)
    (hf'.intervalIntegrable _ _)
  rw [hparts]
  have hLyp : ltdWave Ly k Ly = 1 := by
    simpa [ltdWave_zero] using ltdWave_period (Ly := Ly) hLy.ne' k 0
  rw [hLyp, hper, ltdWave_zero, sub_self, zero_sub]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Iterated flux shift of the labels. -/
lemma rgCoeff_iter {F : ℝ → ℝ → ℂ} {Lx : ℝ} {N : ℕ}
    (hcov : ∀ x t, F x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * F (x - Lx) t) :
    ∀ (j : ℕ) (k : ℤ) (x : ℝ), ltdCoeff Ly k F (x + j * Lx) = ltdCoeff Ly (k - j * N) F x := by
  intro j
  induction j with
  | zero => intro k x; simp
  | succ j ih =>
    intro k x
    rw [ltdCoeff_shift (N : ℤ) hcov k,
      show x + ((j + 1 : ℕ) : ℝ) * Lx - Lx = x + (j : ℝ) * Lx by push_cast; ring, ih]
    congr 1
    push_cast; ring

private lemma rg_memLp {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc 0 Ly)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Ly)).exists_bound_of_continuousOn
    hg.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) Ly)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun t ht => hC t (Ioc_subset_Icc_self ht)

private lemma rg_fourier_eq (hLy : 0 < Ly) (g : ℝ → ℂ) (k : ℤ) :
    ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t = (Ly : ℂ) * AddCircle.fourierCoeffOn hLy g k := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hint : ∫ t in (0:ℝ)..Ly, AddCircle.fourier (-k) (t : AddCircle (Ly - 0)) • g t =
      ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_eq_mul]
    congr 1
    rw [AddCircle.fourier_coe_apply, ltdWave, ltdFreq]
    congr 1
    push_cast
    rw [sub_zero]
    have hLy' : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.2 hLy.ne'
    field_simp
  rw [hint, Complex.real_smul, sub_zero, ← mul_assoc, ← ofReal_mul,
    mul_one_div_cancel hLy.ne', ofReal_one, one_mul]

/-- **Riemann–Lebesgue on the circle.** Fourier coefficients of a continuous function tend to
zero (from Parseval's identity). -/
lemma rg_coeff_tendsto (hLy : 0 < Ly) {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun k : ℤ => ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t) cofinite (𝓝 0) := by
  have hs := (AddCircle.hasSum_sq_fourierCoeffOn hLy (rg_memLp hg)).summable
    |>.tendsto_cofinite_zero
  have hn : Tendsto (fun k : ℤ => ‖AddCircle.fourierCoeffOn hLy g k‖) cofinite (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hs
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] using this
  have h0 := (tendsto_zero_iff_norm_tendsto_zero.2 hn).const_mul (Ly : ℂ)
  rw [mul_zero] at h0
  exact h0.congr fun k => (rg_fourier_eq hLy g k).symm

/-- If the coefficients of all residues `0 ≤ r < N` vanish, all coefficients vanish. -/
lemma rg_all_coeff_zero {F : ℝ → ℝ → ℂ} {Lx : ℝ} {N : ℕ} (hN : 0 < N)
    (hcov : ∀ x t, F x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * F (x - Lx) t)
    (hr : ∀ r : ℕ, r < N → ∀ x, ltdCoeff Ly r F x = 0) (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k F x = 0 := by
  have hstep : ∀ k : ℤ, (∀ x, ltdCoeff Ly k F x = 0) ↔ (∀ x, ltdCoeff Ly (k + N) F x = 0) := by
    intro k
    constructor
    · intro h x
      rw [ltdCoeff_shift (N : ℤ) hcov (k + N) x, add_sub_cancel_right]
      exact h _
    · intro h x
      have := ltdCoeff_shift (N : ℤ) hcov (k + N) (x + Lx)
      rw [add_sub_cancel_right, add_sub_cancel_right] at this
      rw [← this]
      exact h _
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := Int.emod_nonneg k hN'
  have h2 := Int.emod_lt_of_pos k (by exact_mod_cast hN : (0 : ℤ) < N)
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, (r : ℤ) = k % N := ⟨(k % N).toNat, Int.toNat_of_nonneg h1⟩
  have hlt : r < N := by
    have := h2
    rw [← hr_eq] at this
    exact_mod_cast this
  have hq : ∀ q : ℤ, ∀ x, ltdCoeff Ly ((r : ℤ) + N * q) F x = 0 := by
    intro q
    refine Int.induction_on q ?_ ?_ ?_
    · simpa using hr r hlt
    · intro i ih
      rw [show (r : ℤ) + N * ((i : ℤ) + 1) = ((r : ℤ) + N * i) + N by ring]
      exact (hstep _).1 ih
    · intro i ih
      have := (hstep ((r : ℤ) + N * (-(i : ℤ) - 1))).2
      rw [show (r : ℤ) + N * (-(i : ℤ) - 1) + N = (r : ℤ) + N * (-(i : ℤ)) by ring] at this
      exact this ih
  rw [← Int.emod_add_mul_ediv k N, ← hr_eq]
  exact hq _ x

end Fourier

/-! ## `C²` states on the torus and their coefficient equation -/

section Torus

variable {m e B Lx Ly : ℝ} {N n : ℕ}

noncomputable def rgDX (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)

private noncomputable def rgDY (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1)

private noncomputable def rgDXX (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, t) (1, 0) (1, 0)

private noncomputable def rgDYY (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, t) (0, 1) (0, 1)

/-- Coefficient potential `Q_k(x) = ((ħ k_y − e B x)² − 2 m E) / ħ²` of the equation
`c_k'' = Q_k c_k`. -/
noncomputable def rgQ (m e B Ly E : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  ((((ℏ : ℝ) : ℂ) * (ltdFreq Ly k : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 - 2 * (m : ℂ) * (E : ℂ)) /
    ((ℏ : ℝ) : ℂ) ^ 2

lemma rgQ_continuous (m e B Ly E : ℝ) (k : ℤ) : Continuous (rgQ m e B Ly E k) := by
  unfold rgQ
  have hX : Continuous (fun x : ℝ => ((e * B * x : ℝ) : ℂ)) :=
    continuous_ofReal.comp (continuous_const.mul continuous_id)
  exact (((continuous_const.sub hX).pow 2).sub continuous_const).div_const _

variable {ψ : ℝ → ℝ → ℂ}

private lemma rgDX_cont (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (rgDX ψ)) :=
  (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma rgDY_cont (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (rgDY ψ)) :=
  (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma rgDXX_cont (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (rgDXX ψ)) :=
  (((hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
    continuous_const).clm_apply continuous_const

private lemma rgDYY_cont (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (rgDYY ψ)) :=
  (((hψ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
    continuous_const).clm_apply continuous_const

private lemma rg_sliceX (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x t : ℝ) :
    HasDerivAt (fun x' => ψ x' t) (rgDX ψ x t) x :=
  hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, t))

private lemma rg_sliceY (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x t : ℝ) :
    HasDerivAt (fun t' => ψ x t') (rgDY ψ x t) t :=
  hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, t))

private lemma rg_sliceXX (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x t : ℝ) :
    HasDerivAt (fun x' => rgDX ψ x' t) (rgDXX ψ x t) x := by
  have hDiff : Differentiable ℝ (fderiv ℝ (Function.uncurry ψ)) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (hDiff (x, t)).hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (x, t))
  simpa [rgDX, rgDXX] using hasDerivAt_sliceX h

private lemma rg_sliceYY (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x t : ℝ) :
    HasDerivAt (fun t' => rgDY ψ x t') (rgDYY ψ x t) t := by
  have hDiff : Differentiable ℝ (fderiv ℝ (Function.uncurry ψ)) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (hDiff (x, t)).hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (x, t))
  simpa [rgDY, rgDYY] using hasDerivAt_sliceY h

private lemma rgDY_period (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (x t : ℝ) : rgDY ψ x (t + Ly) = rgDY ψ x t := by
  have h1 : HasDerivAt (fun t' => ψ x (t' + Ly)) (rgDY ψ x (t + Ly)) t :=
    (rg_sliceY hψ x (t + Ly)).comp_add_const t Ly
  have h2 : (fun t' => ψ x (t' + Ly)) = fun t' => ψ x t' := funext fun t' => hper x t'
  rw [h2] at h1
  exact h1.unique (rg_sliceY hψ x t)

private lemma rgDX_cov (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hcov : ∀ x t, ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x - Lx) t) (x t : ℝ) :
    rgDX ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * rgDX ψ (x - Lx) t := by
  have h1 : HasDerivAt (fun x' => cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x' - Lx) t)
      (cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * rgDX ψ (x - Lx) t) x :=
    ((rg_sliceX hψ (x - Lx) t).comp_sub_const x Lx).const_mul _
  have h2 : (fun x' => cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x' - Lx) t) =
      fun x' => ψ x' t := funext fun x' => (hcov x' t).symm
  rw [h2] at h1
  exact (rg_sliceX hψ x t).unique h1

/-- Pointwise form of `H ψ = E ψ` in the Landau gauge, solved for `ħ² ∂ₓ²ψ`. -/
private lemma rg_pointwise (hMass : 0 < m) {E : ℝ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hH : magneticHamiltonian 0 m e B ψ = (E : ℂ) • ψ) (x t : ℝ) :
    ((ℏ : ℝ) : ℂ) ^ 2 * rgDXX ψ x t =
      -((ℏ : ℝ) : ℂ) ^ 2 * rgDYY ψ x t +
        2 * I * ((ℏ : ℝ) : ℂ) * ((e * B * x : ℝ) : ℂ) * rgDY ψ x t +
        (((e * B * x : ℝ) : ℂ) ^ 2 - 2 * (m : ℂ) * (E : ℂ)) * ψ x t := by
  have h1 := congrFun (congrFun hH x) t
  simp only [magneticHamiltonian, Pi.smul_apply, smul_eq_mul] at h1
  have hm : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hMass.ne')
  rw [div_eq_iff hm, kineticSq_apply 0 e B hψ x t] at h1
  simp only [rgDXX, rgDYY, rgDY]
  push_cast at h1 ⊢
  linear_combination -h1 + ((ℏ : ℝ) : ℂ) ^ 2 *
    (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, t) (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, t) (0, 1) (0, 1)) * I_sq

/-- **Coefficient equation.** The `y`-Fourier coefficients of a `C²`, `y`-periodic solution of
`H ψ = E ψ` satisfy `c_k'' = Q_k c_k`. -/
private lemma rg_coeff_second (hMass : 0 < m) (hLy : 0 < Ly) {E : ℝ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hH : magneticHamiltonian 0 m e B ψ = (E : ℂ) • ψ)
    (hper : ∀ x t, ψ x (t + Ly) = ψ x t) (k : ℤ) (x : ℝ) :
    ltdCoeff Ly k (rgDXX ψ) x = rgQ m e B Ly E k x * ltdCoeff Ly k ψ x := by
  have hħ : ((ℏ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ℏ_pos.ne'
  have hYc : Continuous (fun t => rgDY ψ x t) := slice_continuous (rgDY_cont hψ) x
  have hYYc : Continuous (fun t => rgDYY ψ x t) := slice_continuous (rgDYY_cont hψ) x
  have hXXc : Continuous (fun t => rgDXX ψ x t) := slice_continuous (rgDXX_cont hψ) x
  have hPc : Continuous (fun t => ψ x t) := slice_continuous hψ.continuous x
  have hP1 := rg_parts hLy (f := fun t => rgDY ψ x t) (f' := fun t => rgDYY ψ x t)
    (fun t => rg_sliceYY hψ x t) hYYc (by simpa using rgDY_period hψ hper x 0) k
  have hP0 := rg_parts hLy (f := fun t => ψ x t) (f' := fun t => rgDY ψ x t)
    (fun t => rg_sliceY hψ x t) hYc (by simpa using hper x 0) k
  have hW := ltdWave_continuous (Ly := Ly) k
  have hpt : ∀ t, ltdWave Ly k t * (((ℏ : ℝ) : ℂ) ^ 2 * rgDXX ψ x t) =
      (-((ℏ : ℝ) : ℂ) ^ 2) * (ltdWave Ly k t * rgDYY ψ x t) +
        (2 * I * ((ℏ : ℝ) : ℂ) * ((e * B * x : ℝ) : ℂ)) * (ltdWave Ly k t * rgDY ψ x t) +
        (((e * B * x : ℝ) : ℂ) ^ 2 - 2 * (m : ℂ) * (E : ℂ)) * (ltdWave Ly k t * ψ x t) := by
    intro t
    rw [rg_pointwise hMass hψ hH x t]
    ring
  have hL : ((ℏ : ℝ) : ℂ) ^ 2 * ltdCoeff Ly k (rgDXX ψ) x =
      (-((ℏ : ℝ) : ℂ) ^ 2) * ((I * (ltdFreq Ly k : ℂ)) * ((I * (ltdFreq Ly k : ℂ)) *
          ltdCoeff Ly k ψ x)) +
        (2 * I * ((ℏ : ℝ) : ℂ) * ((e * B * x : ℝ) : ℂ)) * ((I * (ltdFreq Ly k : ℂ)) *
          ltdCoeff Ly k ψ x) +
        (((e * B * x : ℝ) : ℂ) ^ 2 - 2 * (m : ℂ) * (E : ℂ)) * ltdCoeff Ly k ψ x := by
    unfold ltdCoeff
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ t in (0:ℝ)..Ly, ((ℏ : ℝ) : ℂ) ^ 2 * (ltdWave Ly k t * rgDXX ψ x t) =
        ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * (((ℏ : ℝ) : ℂ) ^ 2 * rgDXX ψ x t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [hcongr, intervalIntegral.integral_congr (fun t _ => hpt t),
      intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hP1, hP0]
    · exact ((hW.mul hYYc).const_mul _).intervalIntegrable _ _
    · exact ((hW.mul hYc).const_mul _).intervalIntegrable _ _
    · exact (((hW.mul hYYc).const_mul _).add ((hW.mul hYc).const_mul _)).intervalIntegrable _ _
    · exact ((hW.mul hPc).const_mul _).intervalIntegrable _ _
  have hQ : ((ℏ : ℝ) : ℂ) ^ 2 * rgQ m e B Ly E k x =
      (((ℏ : ℝ) : ℂ) * (ltdFreq Ly k : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 -
        2 * (m : ℂ) * (E : ℂ) := by
    unfold rgQ
    field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 hħ)
  rw [hL, show ((ℏ : ℝ) : ℂ) ^ 2 * (rgQ m e B Ly E k x * ltdCoeff Ly k ψ x) =
    (((ℏ : ℝ) : ℂ) ^ 2 * rgQ m e B Ly E k x) * ltdCoeff Ly k ψ x by ring, hQ]
  linear_combination (-((ℏ : ℝ) : ℂ) ^ 2 * (ltdFreq Ly k : ℂ) ^ 2 +
    2 * ((ℏ : ℝ) : ℂ) * ((e * B * x : ℝ) : ℂ) * (ltdFreq Ly k : ℂ)) * ltdCoeff Ly k ψ x * I_sq

/-- The conditions on a `C²` magnetic-periodic state of level `n` on the torus. -/
def IsTorusC2 (m e B Lx Ly : ℝ) (n : ℕ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry ψ) ∧
    magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ ∧
    magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ

/-- The coefficient pair `(c_k, c_k')` of a torus state solves `c'' = Q_k c`. -/
lemma rg_coeff_ode (hMass : 0 < m) (hLy : 0 < Ly) (h : IsTorusC2 m e B Lx Ly n ψ)
    (k : ℤ) :
    (∀ x, HasDerivAt (ltdCoeff Ly k ψ) (ltdCoeff Ly k (rgDX ψ) x) x) ∧
      ∀ x, HasDerivAt (ltdCoeff Ly k (rgDX ψ))
        (rgQ m e B Ly (landauLevel m e B n) k x * ltdCoeff Ly k ψ x) x := by
  obtain ⟨hψ, hH, -, hTy⟩ := h
  refine ⟨fun x => rgCoeff_hasDerivAt hψ.continuous (rgDX_cont hψ)
    (fun x t => rg_sliceX hψ x t) k x, fun x => ?_⟩
  rw [← rg_coeff_second hMass hLy hψ hH (cov_period hTy) k x]
  exact rgCoeff_hasDerivAt (rgDX_cont hψ) (rgDXX_cont hψ) (fun x t => rg_sliceXX hψ x t) k x

/-- **The Wronskian vanishes.** For two torus states of the same level and each label `r`, the
Wronskian of the coefficient functions is constant along `x`; along `x + j Lx` it equals the
Wronskian of the labels `r − j N`, which tends to zero by Riemann–Lebesgue. -/
private lemma rg_wronskian_zero (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    {ψ₁ ψ₂ : ℝ → ℝ → ℂ} (h₁ : IsTorusC2 m e B Lx Ly n ψ₁) (h₂ : IsTorusC2 m e B Lx Ly n ψ₂)
    (r : ℤ) (x : ℝ) :
    ltdCoeff Ly r ψ₁ x * ltdCoeff Ly r (rgDX ψ₂) x -
      ltdCoeff Ly r (rgDX ψ₁) x * ltdCoeff Ly r ψ₂ x = 0 := by
  have hN := flux_pos hCharge hField hLx hLy hFlux
  obtain ⟨o1, o1'⟩ := rg_coeff_ode hMass hLy h₁ r
  obtain ⟨o2, o2'⟩ := rg_coeff_ode hMass hLy h₂ r
  obtain ⟨hψ₁, -, hTx₁, hTy₁⟩ := h₁
  obtain ⟨hψ₂, -, hTx₂, hTy₂⟩ := h₂
  have c₁ := cov_shift hLy hFlux hTx₁
  have c₂ := cov_shift hLy hFlux hTx₂
  have d₁ := rgDX_cov hψ₁ c₁
  have d₂ := rgDX_cov hψ₂ c₂
  obtain ⟨M₁, hM₁⟩ := ltdCoeff_bounded (Ly := Ly) (rgDX_cont hψ₁) x
  obtain ⟨M₂, hM₂⟩ := ltdCoeff_bounded (Ly := Ly) (rgDX_cont hψ₂) x
  have hinj : Function.Injective (fun j : ℕ => r - (j : ℤ) * N) := by
    intro a b hab
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have : (a : ℤ) * N = b * N := by simp only at hab; linarith
    exact_mod_cast mul_right_cancel₀ hNz this
  have hlab : Tendsto (fun j : ℕ => r - (j : ℤ) * N) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have hA := (rg_coeff_tendsto hLy (slice_continuous hψ₁.continuous x)).comp hlab
  have hB := (rg_coeff_tendsto hLy (slice_continuous hψ₂.continuous x)).comp hlab
  have hlim : Tendsto (fun j : ℕ => ‖ltdCoeff Ly (r - j * N) ψ₁ x‖ * M₂ +
      M₁ * ‖ltdCoeff Ly (r - j * N) ψ₂ x‖) atTop (𝓝 0) := by
    have := (hA.norm.mul_const M₂).add (hB.norm.const_mul M₁)
    simp only [norm_zero, zero_mul, mul_zero, add_zero] at this
    exact this
  have hconst := rg_wronskian_const o1 o1' o2 o2'
  have hbound : ∀ j : ℕ, ‖ltdCoeff Ly r ψ₁ x * ltdCoeff Ly r (rgDX ψ₂) x -
      ltdCoeff Ly r (rgDX ψ₁) x * ltdCoeff Ly r ψ₂ x‖ ≤
      ‖ltdCoeff Ly (r - j * N) ψ₁ x‖ * M₂ + M₁ * ‖ltdCoeff Ly (r - j * N) ψ₂ x‖ := by
    intro j
    rw [hconst x (x + j * Lx), rgCoeff_iter c₁ j r x, rgCoeff_iter c₂ j r x,
      rgCoeff_iter d₁ j r x, rgCoeff_iter d₂ j r x]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hM₂ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hM₁ _) (norm_nonneg _))
  have hle := ge_of_tendsto' hlim hbound
  exact norm_le_zero_iff.1 hle

/-- **Each coefficient line is at most one-dimensional.** -/
private lemma rg_coeff_dependent (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N)
    {ψ₁ ψ₂ : ℝ → ℝ → ℂ} (h₁ : IsTorusC2 m e B Lx Ly n ψ₁) (h₂ : IsTorusC2 m e B Lx Ly n ψ₂)
    (r : ℤ) {x₁ : ℝ} (hx₁ : ltdCoeff Ly r ψ₂ x₁ ≠ 0) (x : ℝ) :
    ltdCoeff Ly r ψ₁ x = ltdCoeff Ly r ψ₁ x₁ / ltdCoeff Ly r ψ₂ x₁ * ltdCoeff Ly r ψ₂ x := by
  obtain ⟨o1, o1'⟩ := rg_coeff_ode hMass hLy h₁ r
  obtain ⟨o2, o2'⟩ := rg_coeff_ode hMass hLy h₂ r
  exact rg_dependent (rgQ_continuous _ _ _ _ _ r) o1 o1' o2 o2'
    (rg_wronskian_zero hMass hCharge hField hLx hLy hFlux h₁ h₂ r) hx₁ x

end Torus

/-! ## The `C²` state space and its dimension -/

section Space

variable {m e B Lx Ly : ℝ} {N n : ℕ}

private lemma rg_kineticX_add {f g : ℝ → ℝ → ℂ}
    (hf : ∀ x y, DifferentiableAt ℝ (fun x' => f x' y) x)
    (hg : ∀ x y, DifferentiableAt ℝ (fun x' => g x' y) x) :
    kineticX 0 e B (f + g) = kineticX 0 e B f + kineticX 0 e B g := by
  funext x y
  rw [kineticX_apply_of_hasDerivAt (g := f + g) ((hf x y).hasDerivAt.add (hg x y).hasDerivAt)]
  show _ = kineticX 0 e B f x y + kineticX 0 e B g x y
  rw [kineticX_apply_of_hasDerivAt (hf x y).hasDerivAt,
    kineticX_apply_of_hasDerivAt (hg x y).hasDerivAt]
  simp only [Pi.add_apply]
  ring

private lemma rg_kineticY_add {f g : ℝ → ℝ → ℂ}
    (hf : ∀ x y, DifferentiableAt ℝ (fun y' => f x y') y)
    (hg : ∀ x y, DifferentiableAt ℝ (fun y' => g x y') y) :
    kineticY 0 e B (f + g) = kineticY 0 e B f + kineticY 0 e B g := by
  funext x y
  rw [kineticY_apply_of_hasDerivAt (g := f + g) ((hf x y).hasDerivAt.add (hg x y).hasDerivAt)]
  show _ = kineticY 0 e B f x y + kineticY 0 e B g x y
  rw [kineticY_apply_of_hasDerivAt (hf x y).hasDerivAt,
    kineticY_apply_of_hasDerivAt (hg x y).hasDerivAt]
  simp only [Pi.add_apply]
  ring

/-- `H` is additive on `C²` wave functions. -/
private lemma rg_hamiltonian_add {ψ φ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    magneticHamiltonian 0 m e B (ψ + φ) =
      magneticHamiltonian 0 m e B ψ + magneticHamiltonian 0 m e B φ := by
  have hX := rg_kineticX_add (e := e) (B := B) (f := ψ) (g := φ)
    (fun x y => (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))).differentiableAt)
    (fun x y => (hasDerivAt_sliceX (hasFDerivAt_uncurry hφ (x, y))).differentiableAt)
  have hY := rg_kineticY_add (e := e) (B := B) (f := ψ) (g := φ)
    (fun x y => (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))).differentiableAt)
    (fun x y => (hasDerivAt_sliceY (hasFDerivAt_uncurry hφ (x, y))).differentiableAt)
  have hXX := rg_kineticX_add (e := e) (B := B)
    (fun x y => (hasDerivAt_kineticX_x 0 e B hψ x y).differentiableAt)
    (fun x y => (hasDerivAt_kineticX_x 0 e B hφ x y).differentiableAt)
  have hYY := rg_kineticY_add (e := e) (B := B)
    (fun x y => (hasDerivAt_kineticY_y 0 e B hψ x y).differentiableAt)
    (fun x y => (hasDerivAt_kineticY_y 0 e B hφ x y).differentiableAt)
  funext x y
  simp only [magneticHamiltonian, hX, hY, hXX, hYY, Pi.add_apply]
  ring

/-- The `C²` magnetic-periodic states of level `n` on the torus. -/
private def rgSpace (m e B Lx Ly : ℝ) (n : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | IsTorusC2 m e B Lx Ly n ψ}
  add_mem' {ψ φ} hψ hφ := by
    obtain ⟨h1, h2, h3, h4⟩ := hψ
    obtain ⟨k1, k2, k3, k4⟩ := hφ
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ContDiff ℝ 2 (fun p : ℝ × ℝ => ψ p.1 p.2 + φ p.1 p.2)
      exact h1.add k1
    · rw [rg_hamiltonian_add h1 k1, h2, k2, smul_add]
    · rw [magneticTranslation_add, h3, k3]
    · rw [magneticTranslation_add, h4, k4]
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ContDiff ℝ 2 (fun _ : ℝ × ℝ => (0 : ℂ))
      exact contDiff_const
    · have h0 := magneticHamiltonian_smul (α := 0) (e := e) (B := B) m 0 0
      simp only [zero_smul] at h0
      rw [h0, smul_zero]
    · funext x y; simp [magneticTranslation]
    · funext x y; simp [magneticTranslation]
  smul_mem' c {ψ} hψ := by
    obtain ⟨h1, h2, h3, h4⟩ := hψ
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ContDiff ℝ 2 (fun p : ℝ × ℝ => c * ψ p.1 p.2)
      exact contDiff_const.mul h1
    · rw [magneticHamiltonian_smul, h2, smul_comm]
    · rw [magneticTranslation_smul, h3]
    · rw [magneticTranslation_smul, h4]

/-- **Dimension bound.** The `C²` torus states of level `n` form a space of dimension at most
`N`: evaluating the coefficients `c_r`, `0 ≤ r < N`, at one point each is injective. -/
private lemma rgSpace_finite_le (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    FiniteDimensional ℂ (rgSpace m e B Lx Ly n) ∧
      Module.finrank ℂ (rgSpace m e B Lx Ly n) ≤ N := by
  have hN := flux_pos hCharge hField hLx hLy hFlux
  have hwit : ∀ r : Fin N, ∃ x₀ : ℝ, ∀ ψ ∈ rgSpace m e B Lx Ly n,
      ltdCoeff Ly (r : ℕ) ψ x₀ = 0 → ∀ x, ltdCoeff Ly (r : ℕ) ψ x = 0 := by
    intro r
    by_cases h : ∃ φ ∈ rgSpace m e B Lx Ly n, ∃ x₁, ltdCoeff Ly (r : ℕ) φ x₁ ≠ 0
    · obtain ⟨φ, hφ, x₁, hx₁⟩ := h
      refine ⟨x₁, fun ψ hψ h0 x => ?_⟩
      rw [rg_coeff_dependent hMass hCharge hField hLx hLy hFlux hψ hφ _ hx₁ x, h0, zero_div,
        zero_mul]
    · push Not at h
      exact ⟨0, fun ψ hψ _ x => h ψ hψ x⟩
  choose x₀ hx₀ using hwit
  let Φ : rgSpace m e B Lx Ly n →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun ψ r => ltdCoeff Ly (r : ℕ) ψ.1 (x₀ r)
      map_add' := fun ψ φ => by
        funext r
        exact ltdCoeff_add ψ.2.1.continuous φ.2.1.continuous _ _
      map_smul' := fun c ψ => by
        funext r
        exact ltdCoeff_smul c _ _ }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ0
    obtain ⟨hψ, -, hTx, hTy⟩ := ψ.2
    have hr : ∀ r : ℕ, r < N → ∀ x, ltdCoeff Ly r ψ.1 x = 0 := fun r hr =>
      hx₀ ⟨r, hr⟩ ψ.1 ψ.2 (congrFun hψ0 ⟨r, hr⟩)
    have hall := rg_all_coeff_zero hN (cov_shift hLy hFlux hTx) hr
    apply Subtype.ext
    funext x t
    exact congrFun (ltd_eq_zero_of_coeff hLy (slice_continuous hψ.continuous x)
      (fun t => cov_period hTy x t) (fun k => hall k x)) t
  have : FiniteDimensional ℂ (rgSpace m e B Lx Ly n) := FiniteDimensional.of_injective Φ hinj
  refine ⟨inferInstance, ?_⟩
  calc Module.finrank ℂ (rgSpace m e B Lx Ly n) ≤ Module.finrank ℂ (Fin N → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = N := Module.finrank_fin_fun ℂ

/-- The smooth level space lies in the `C²` one. -/
private lemma rg_smooth_le :
    landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n ≤
      rgSpace m e B Lx Ly n := by
  intro φ hφ
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hφ
  obtain ⟨hsm, hH⟩ := mem_landauLevelSpace.1 hlev
  refine ⟨landauLadder_contDiff_two hsm, hH, ?_, ?_⟩
  · simpa using hcov (Lx, 0) (by simp)
  · simpa using hcov (0, Ly) (by simp)

end Space

/-! ## Main results -/

section Main

variable {m e B Lx Ly : ℝ} {N : ℕ}

/-- The `C²` level space equals round 1's smooth level space. -/
private lemma rg_space_eq (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n =
      rgSpace m e B Lx Ly n := by
  obtain ⟨hfin, hle⟩ := rgSpace_finite_le (n := n) hMass hCharge hField hLx hLy hFlux
  exact Submodule.eq_of_le_of_finrank_le rg_smooth_le
    (by rw [landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n]; exact hle)

end Main

/-- **`C²` torus eigenfunctions are smooth Landau states.** For `m, e, B, Lx, Ly > 0` and integer
flux `e B Lx Ly = 2π ħ N`, every `C²` solution on the plane of `H ψ = ħ ω_c (n + 1/2) ψ` in the
Landau gauge with `T_(Lx,0) ψ = ψ` and `T_(0,Ly) ψ = ψ` lies in the smooth level space of round 1. -/
theorem landau_torus_contDiff_two_mem {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hH : magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ)
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ) :
    ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n := by
  rw [rg_space_eq hMass hCharge hField hLx hLy hFlux n]
  exact ⟨hψ, hH, hTx, hTy⟩

/-- **Automatic smoothness.** Under the same hypotheses a `C²` magnetic-periodic Landau-level
eigenfunction on the integer-flux torus is `C^∞`. -/
theorem landau_torus_contDiff_two_smooth {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hH : magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ)
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ) :
    ContDiff ℝ ∞ (Function.uncurry ψ) :=
  (mem_landauLevelSpace.1 (Submodule.mem_inf.1
    (landau_torus_contDiff_two_mem hMass hCharge hField hLx hLy hFlux n hψ hH hTx hTy)).1).1

/-- **Every `C²` Landau level on the flux-`N` torus has `N` states.** The span of the `C²`
magnetic-periodic solutions of `H ψ = ħ ω_c (n + 1/2) ψ` (which is already their set) has
dimension `N`. -/
theorem landau_torus_contDiff_two_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ | ContDiff ℝ 2 (Function.uncurry ψ) ∧
      magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ}) = N := by
  have hspan : Submodule.span ℂ {ψ : ℝ → ℝ → ℂ | ContDiff ℝ 2 (Function.uncurry ψ) ∧
      magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ} =
      rgSpace m e B Lx Ly n :=
    Submodule.span_eq (rgSpace m e B Lx Ly n)
  rw [hspan, ← rg_space_eq hMass hCharge hField hLx hLy hFlux n]
  exact landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n

end Coelestis.AdvancedQuantum
