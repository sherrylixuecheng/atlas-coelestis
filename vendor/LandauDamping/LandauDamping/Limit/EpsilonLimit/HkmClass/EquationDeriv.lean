import LandauDamping.Limit.EpsilonLimit.HkmClass.RhsLineBound

/-!
# R9 — `eq:unreg-profile` at every retained moment, from the `α = 0` equation

This is `MATH-R9-limit-class-membership` item (c): the per-moment equation

    ∂_t â_γ(t, k, η) = −(𝓕[â₀(t)]·(∇_v f̂⁰)_γ)(k, η) − unregQuad W t â γ (k, η)

for every retained `γ`, given it at `γ = 0` together with the velocity-moment naming identity.

## Why this needs an argument at all

With the naming identity in hand `â_γ` **is** `i^{−|γ|}∂_η^γ â₀`, so the `γ`-th equation is forced
to be the `γ`-fold `η`-derivative of the zeroth one — but only once `∂_t` and `∂_η` are known to
commute on this family, and that is not free: the limiting fibre is differentiable only as far as
the moment budget reaches and is never known to be `C^∞`, so no Clairaut/Schwarz theorem applies.

## The route, and why it is not the integral one

The obvious route is Duhamel: integrate the `γ = 0` equation in time, differentiate under the time
integral in `η`, and run FTC-2 back.  That needs interval integrability of the right-hand side, a
dominating function for the `η`-derivative, **and** continuity in time of the differentiated
right-hand side — three separate developments, the last of which
(`JointRegularity/TimeContinuity.lean`) exists only at `γ = 0`.

The route taken instead uses `hasDerivAt_of_tendstoUniformlyOn` again, with the approximating family
indexed by the **`η`-difference-quotient step** `h` rather than by the regularization scale:

* `f_h(s) := (â_γ(s,k,η+h e_i) − â_γ(s,k,η))/h` differentiates in `s` by the inductive hypothesis
  read at the two frequencies;
* `f_h(s) → i·â_{γ+e_i}(s,k,η)` pointwise in `s`, which is exactly the naming identity as a slope;
* the derivatives `(R_γ(s,η+h e_i) − R_γ(s,η))/h` converge to `i·R_{γ+e_i}(s,η)` **uniformly in
  `s`**, by a second-order Taylor estimate whose only input is a bound on `R_{γ+2e_i}` on the
  horizon — no continuity in time, no integrability, no integral at all.

That is why the packet's analytic cost is two extra moment orders (`|γ| + 2 ≤ N`) and nothing else.

Interval and regime: the open horizon `(0,T)` — inherited from the `γ = 0` equation, see
`PointwiseEquation.lean`'s "The interval, disclosed" — every lattice mode, every velocity
frequency, every retained `γ` with `|γ| + 1 ≤ N`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## A second-order Taylor estimate for the first difference quotient -/

/-- **The difference quotient is within `M·|h|` of the derivative**, `M` a bound on the second
derivative over the segment.  This is the only place a second derivative is used, and it is what
buys uniformity of the convergence in the *other* variable. -/
theorem norm_slope_sub_deriv_le_of_second {φ φ' φ'' : ℝ → ℂ} {M h : ℝ}
    (hM0 : 0 ≤ M) (hφ : ∀ r : ℝ, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r : ℝ, HasDerivAt φ' (φ'' r) r)
    (hbd : ∀ r ∈ Set.uIcc (0 : ℝ) h, ‖φ'' r‖ ≤ M) (hh : h ≠ 0) :
    ‖h⁻¹ • (φ h - φ 0) - φ' 0‖ ≤ M * |h| := by
  classical
  have hconv : Convex ℝ (Set.uIcc (0 : ℝ) h) := convex_uIcc 0 h
  have h0mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) h := Set.left_mem_uIcc
  have hhmem : h ∈ Set.uIcc (0 : ℝ) h := Set.right_mem_uIcc
  have habs : ∀ r ∈ Set.uIcc (0 : ℝ) h, |r| ≤ |h| := by
    intro r hr
    rcases le_total (0 : ℝ) h with hpos | hneg
    · rw [Set.uIcc_of_le hpos] at hr
      rw [abs_of_nonneg hr.1, abs_of_nonneg hpos]
      exact hr.2
    · rw [Set.uIcc_of_ge hneg] at hr
      rw [abs_of_nonpos hr.2, abs_of_nonpos hneg]
      linarith [hr.1]
  have habs0 : (0 : ℝ) ≤ |h| := abs_nonneg h
  -- Step 1: the first derivative is `M|h|`-Lipschitz-close to its value at `0`
  have hstep1 : ∀ r ∈ Set.uIcc (0 : ℝ) h, ‖φ' r - φ' 0‖ ≤ M * |h| := by
    intro r hr
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ') (f' := φ'') (C := M) (s := Set.uIcc (0 : ℝ) h)
      (fun x _ => (hφ' x).hasDerivWithinAt) hbd hconv h0mem hr
    have hnorm : ‖r - (0 : ℝ)‖ = |r| := by rw [sub_zero, Real.norm_eq_abs]
    rw [hnorm] at hmvt
    exact le_trans hmvt (mul_le_mul_of_nonneg_left (habs r hr) hM0)
  -- Step 2: the first-order Taylor remainder
  have hlin : ∀ r : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) * φ' 0) (φ' 0) r := by
    intro r
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    simpa using h1.mul_const (φ' 0)
  have hψ : ∀ r : ℝ, HasDerivAt (fun x : ℝ => φ x - φ 0 - (x : ℂ) * φ' 0)
      (φ' r - φ' 0) r := fun r => ((hφ r).sub_const (φ 0)).sub (hlin r)
  have hMh0 : (0 : ℝ) ≤ M * |h| := mul_nonneg hM0 habs0
  have hstep2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => φ x - φ 0 - (x : ℂ) * φ' 0) (f' := fun r => φ' r - φ' 0)
    (C := M * |h|) (s := Set.uIcc (0 : ℝ) h)
    (fun x _ => (hψ x).hasDerivWithinAt) hstep1 hconv h0mem hhmem
  have hkey : ‖φ h - φ 0 - (h : ℂ) * φ' 0‖ ≤ M * |h| * |h| := by
    simpa [Real.norm_eq_abs] using hstep2
  -- Step 3: divide
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hsmul : h⁻¹ • (φ h - φ 0) - φ' 0
      = (φ h - φ 0 - (h : ℂ) * φ' 0) / (h : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_inv]
    field_simp
  rw [hsmul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hpos : (0 : ℝ) < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ hpos]
  exact hkey

/-! ## One inductive step: from the equation at `δ` to the equation at `δ + e_i` -/

/-- **The commutation step.**

Given the equation at `δ` at *every* velocity frequency, the naming identity at `δ`, one
`η`-derivative of the right-hand side at `δ` and at `δ + e_i`, and a bound on the right-hand side
at `δ + 2e_i`, the equation holds at `δ + e_i`.

The `i` in the conclusion's derivative is the naming identity's own factor: `∂_{η_i}â_δ = i·â_{δ+e_i}`
and `∂_{η_i}R_δ = i·R_{δ+e_i}`, so the two factors cancel and the conclusion carries none. -/
theorem hasDerivAt_moment_step {T M : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {A : (Fin d → ℕ) → ℝ → MixedCoeffField d d}
    {δ : Fin d → ℕ} (i : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hIH : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ ξ : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun r : ℝ => A δ r k ξ)
        (unregProfileRhs W f0 s (fun β => A β s) δ k ξ) s)
    (hname : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun r : ℝ => A δ s k (η + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * A (δ + Pi.single i 1) s k η) 0)
    (hR1 : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ,
      HasDerivAt (fun r : ℝ => unregProfileRhs W f0 s (fun β => A β s) δ k
          (η + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * unregProfileRhs W f0 s (fun β => A β s) (δ + Pi.single i 1) k
          (η + τ • EuclideanSpace.single i (1 : ℝ))) τ)
    (hR2 : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ,
      HasDerivAt (fun r : ℝ => unregProfileRhs W f0 s (fun β => A β s)
          (δ + Pi.single i 1) k (η + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * unregProfileRhs W f0 s (fun β => A β s)
          (δ + Pi.single i 1 + Pi.single i 1) k
          (η + τ • EuclideanSpace.single i (1 : ℝ))) τ)
    (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ, |τ| ≤ 1 →
      ‖unregProfileRhs W f0 s (fun β => A β s) (δ + Pi.single i 1 + Pi.single i 1) k
        (η + τ • EuclideanSpace.single i (1 : ℝ))‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r : ℝ => A (δ + Pi.single i 1) r k η)
      (unregProfileRhs W f0 t (fun β => A β t) (δ + Pi.single i 1) k η) t := by
  classical
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) with hv
  -- No abbreviation for the right-hand side: `set` cannot fold the hypotheses' spelled-out
  -- occurrences, and every step below has to match them syntactically.
  -- (1) each difference quotient differentiates in time
  have hd : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun r : ℝ => h⁻¹ • (A δ r k (η + h • v) - A δ r k η))
        (h⁻¹ • (unregProfileRhs W f0 s (fun b => A b s) δ k (η + h • v)
          - unregProfileRhs W f0 s (fun b => A b s) δ k η)) s := by
    refine Filter.Eventually.of_forall fun h s hs => ?_
    exact (((hIH s hs (η + h • v)).sub (hIH s hs η)).const_smul (h⁻¹ : ℝ))
  -- (2) pointwise convergence, i.e. the naming identity read as a slope
  have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      Filter.Tendsto (fun h : ℝ => h⁻¹ • (A δ s k (η + h • v) - A δ s k η)) (𝓝[≠] (0 : ℝ))
        (𝓝 (Complex.I * A (δ + Pi.single i 1) s k η)) := by
    intro s hs
    have h0 := hname s hs
    rw [hasDerivAt_iff_tendsto_slope] at h0
    have heq : slope (fun r : ℝ => A δ s k (η + r • v)) 0
        = fun h : ℝ => h⁻¹ • (A δ s k (η + h • v) - A δ s k η) := by
      funext h
      simp only [slope_def_module, sub_zero, zero_smul, add_zero]
    rw [heq] at h0
    exact h0
  -- (3) uniform convergence of the derivatives, by the Taylor estimate
  have hunif : TendstoUniformlyOn
      (fun (h : ℝ) (s : ℝ) => h⁻¹ • (unregProfileRhs W f0 s (fun b => A b s) δ k (η + h • v)
        - unregProfileRhs W f0 s (fun b => A b s) δ k η))
      (fun s : ℝ => Complex.I * unregProfileRhs W f0 s (fun b => A b s)
        (δ + Pi.single i 1) k η)
      (𝓝[≠] (0 : ℝ)) (Set.Ioo (0 : ℝ) T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    have hMpos : (0 : ℝ) < M + 1 := by linarith
    have hcut : (0 : ℝ) < min 1 (eps / (M + 1)) := by
      refine lt_min one_pos ?_
      positivity
    have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), |h| < min 1 (eps / (M + 1)) := by
      have hball := Metric.ball_mem_nhds (0 : ℝ) hcut
      filter_upwards [nhdsWithin_le_nhds hball] with h hh
      simpa [Real.dist_eq] using hh
    have hne : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), h ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
    filter_upwards [hsmall, hne] with h hh hh0 s hs
    have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < eps / (M + 1) := lt_of_lt_of_le hh (min_le_right _ _)
    have hbd : ∀ r ∈ Set.uIcc (0 : ℝ) h,
        ‖Complex.I * (Complex.I * unregProfileRhs W f0 s (fun b => A b s)
          (δ + Pi.single i 1 + Pi.single i 1) k (η + r • v))‖ ≤ M := by
      intro r hr
      have habs : |r| ≤ |h| := by
        rcases le_total (0 : ℝ) h with hpos | hneg
        · rw [Set.uIcc_of_le hpos] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg hpos]
          exact hr.2
        · rw [Set.uIcc_of_ge hneg] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos hneg]
          linarith [hr.1]
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
      exact hM s hs r (le_trans habs hh1.le)
    have htaylor := norm_slope_sub_deriv_le_of_second
      (φ := fun r : ℝ => unregProfileRhs W f0 s (fun b => A b s) δ k (η + r • v))
      (φ' := fun r : ℝ => Complex.I * unregProfileRhs W f0 s (fun b => A b s)
        (δ + Pi.single i 1) k (η + r • v))
      (φ'' := fun r : ℝ => Complex.I * (Complex.I * unregProfileRhs W f0 s (fun b => A b s)
        (δ + Pi.single i 1 + Pi.single i 1) k (η + r • v)))
      (M := M) hM0 (fun r => hR1 s hs r) (fun r => (hR2 s hs r).const_mul Complex.I) hbd hh0
    have hfinal : ‖h⁻¹ • (unregProfileRhs W f0 s (fun b => A b s) δ k (η + h • v)
          - unregProfileRhs W f0 s (fun b => A b s) δ k η)
        - Complex.I * unregProfileRhs W f0 s (fun b => A b s) (δ + Pi.single i 1) k η‖
        ≤ M * |h| := by
      simpa only [zero_smul, add_zero] using htaylor
    have hMlt : M * |h| < eps := by
      have h1 : M * |h| ≤ (M + 1) * |h| := by nlinarith [abs_nonneg h]
      have h2 : (M + 1) * |h| < eps := by
        rw [lt_div_iff₀ hMpos] at hh2
        linarith [hh2]
      linarith
    rw [dist_eq_norm]
    calc ‖Complex.I * unregProfileRhs W f0 s (fun b => A b s) (δ + Pi.single i 1) k η
          - h⁻¹ • (unregProfileRhs W f0 s (fun b => A b s) δ k (η + h • v)
            - unregProfileRhs W f0 s (fun b => A b s) δ k η)‖
        = ‖h⁻¹ • (unregProfileRhs W f0 s (fun b => A b s) δ k (η + h • v)
            - unregProfileRhs W f0 s (fun b => A b s) δ k η)
          - Complex.I * unregProfileRhs W f0 s (fun b => A b s)
              (δ + Pi.single i 1) k η‖ := norm_sub_rev _ _
      _ ≤ M * |h| := hfinal
      _ < eps := hMlt
  -- (4) the uniform limit of derivatives differentiates the limit
  have hmain := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif hd hpt ht
  -- (5) strip the factor `i`
  have hI := hmain.const_mul Complex.I⁻¹
  have hone : ∀ z : ℂ, Complex.I⁻¹ * (Complex.I * z) = z := by
    intro z
    rw [← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  have hfun : (fun s : ℝ => Complex.I⁻¹ * (Complex.I * A (δ + Pi.single i 1) s k η))
      = fun s : ℝ => A (δ + Pi.single i 1) s k η := by
    funext s
    exact hone _
  rw [hfun, hone] at hI
  exact hI

/-! ## The induction: every retained moment -/

/-- **`eq:unreg-profile` at every retained moment, from the `α = 0` equation and the naming
identity.**

The five inputs are the module docstring's: the equation at `α = 0` (`hbase`), the naming identity
in line form (`hAline`), a sup bound on the retained moments (`hAbd`), the field's `ℓ¹` mass
(`hEsum`, `hKsum`), and the equilibrium's retained moments (`hf0hom`, `hf0bd`, `hf0line`).

The order `N` is the order to which the two families are controlled; the conclusion runs at every
`|γ| + 1 ≤ N`, the shortfall of one being the extra order the Taylor step spends on the second
derivative.

Faithfulness: exact at the truncated range — `UnregProfileSolution.heqn`'s body at every
`|γ| + 1 ≤ N` and every `t` in the *open* horizon, the interval restriction inherited from the
`α = 0` equation. -/
theorem hasDerivAt_moment_of_zeroth {N : ℕ} {T CA Cf0 Ksum : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {A : (Fin d → ℕ) → ℝ → MixedCoeffField d d}
    (hT0 : 0 ≤ T) (hCA : 0 ≤ CA)
    (hAbd : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N →
      ∀ (m : LatticeVec d) (ζ : EuclideanSpace ℝ (Fin d)), ‖A γ s m ζ‖ ≤ CA)
    (hAline : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ γ : Fin d → ℕ, (∑ x, γ x) < N →
      ∀ (i : Fin d) (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      HasDerivAt (fun r : ℝ => A γ s m (ξ + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * A (γ + Pi.single i 1) s m (ξ + τ • EuclideanSpace.single i (1 : ℝ))) τ)
    (hEsum : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Summable fun l : LatticeVec d => ∑ j : Fin d, ‖bareFieldCoeff W (A 0 s) s l j‖)
    (hKsum : ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∑' l : LatticeVec d, ∑ j : Fin d, ‖bareFieldCoeff W (A 0 s) s l j‖) ≤ Ksum)
    (hf0hom : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ ζ : EuclideanSpace ℝ (Fin d), f0 γ m ζ = 0)
    (hf0bd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N →
      ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0 γ 0 ζ‖ ≤ Cf0)
    (hf0line : ∀ γ : Fin d → ℕ, (∑ x, γ x) < N → ∀ (i : Fin d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      HasDerivAt (fun r : ℝ => f0 γ m (ξ + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * f0 (γ + Pi.single i 1) m (ξ + τ • EuclideanSpace.single i (1 : ℝ))) τ)
    (hbase : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ => A 0 r m ξ)
        (unregProfileRhs W f0 s (fun b => A b s) 0 m ξ) s)
    {γ : Fin d → ℕ} (hγ : (∑ x, γ x) + 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => A γ r k η)
      (unregProfileRhs W f0 t (fun b => A b t) γ k η) t := by
  classical
  have hKsum0 : (0 : ℝ) ≤ Ksum := by
    refine le_trans ?_ (hKsum 0 ⟨le_refl 0, hT0⟩)
    exact tsum_nonneg fun l => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hCf0 : (0 : ℝ) ≤ Cf0 := le_trans (norm_nonneg _) (hf0bd 0 (by simp) 0)
  have hRline : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ β : Fin d → ℕ, (∑ x, β x) < N →
      ∀ (i : Fin d) (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      HasDerivAt (fun r : ℝ => unregProfileRhs W f0 s (fun b => A b s) β m
          (ξ + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * unregProfileRhs W f0 s (fun b => A b s) (β + Pi.single i 1) m
          (ξ + τ • EuclideanSpace.single i (1 : ℝ))) τ := by
    intro s hs β hβ i m ξ τ
    exact hasDerivAt_unregProfileRhs_line (N := N) (t := s) (CA := CA) (W := W) (f0 := f0)
      (A := fun b => A b s) (hEsum s hs) hCA
      (fun γ' hγ' => hAbd s hs γ' hγ') (fun γ' hγ' => hAline s hs γ' hγ')
      hf0hom hf0line hβ i m ξ τ
  have hRbd : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ β : Fin d → ℕ, (∑ x, β x) ≤ N →
      ∀ (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
      ‖unregProfileRhs W f0 s (fun b => A b s) β m ξ‖
        ≤ Ksum * ((‖ξ - s • (latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖
              + ((∑ x, β x : ℕ) : ℝ)) * Cf0
            + (‖ξ - s • (latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖
              + ((∑ x, β x : ℕ) : ℝ)) * CA) := by
    intro s hs β hβ m ξ
    exact norm_unregProfileRhs_le_of_sup (N := N) (t := s) (CA := CA) (Cf0 := Cf0)
      (Ksum := Ksum) (W := W) (f0 := f0) (A := fun b => A b s)
      (hEsum s hs) (hKsum s hs) hCA
      (fun γ' hγ' => hAbd s hs γ' hγ') hf0hom hf0bd hβ m ξ
  suffices H : ∀ n : ℕ, n + 1 ≤ N → ∀ β : Fin d → ℕ, (∑ x, β x) = n →
      ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun r : ℝ => A β r m ξ)
          (unregProfileRhs W f0 s (fun b => A b s) β m ξ) s by
    exact H (∑ x, γ x) hγ γ rfl t ht k η
  intro n
  induction n with
  | zero =>
      intro _ β hβ0 s hs m ξ
      have hz : β = 0 := by
        funext x
        exact Finset.sum_eq_zero_iff.mp hβ0 x (Finset.mem_univ x)
      subst hz
      exact hbase s hs m ξ
  | succ n ih =>
      intro hN β hβn s hs m ξ
      have hnz : (∑ x, β x) ≠ 0 := by omega
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      obtain ⟨δ, hδi⟩ : ∃ δ : Fin d → ℕ, δ + Pi.single i 1 = β :=
        ⟨β - Pi.single i 1, multiIndex_sub_single_add_single_self hi⟩
      have hδsum : (∑ x, δ x) = n := by
        have h := sum_multiIndex_add_single δ i
        rw [hδi, hβn] at h
        omega
      have hsIcc : s ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs
      have hsum1 : (∑ x, (δ + Pi.single i 1 : Fin d → ℕ) x) = n + 1 := by
        have h := sum_multiIndex_add_single δ i
        rw [hδsum] at h
        exact h
      have hsum2 : (∑ x, (δ + Pi.single i 1 + Pi.single i 1 : Fin d → ℕ) x) = n + 2 := by
        have h := sum_multiIndex_add_single (δ + Pi.single i 1) i
        rw [hsum1] at h
        omega
      -- the inductive hypothesis at `δ`, at every velocity frequency
      have hIH : ∀ s' ∈ Set.Ioo (0 : ℝ) T, ∀ ξ' : EuclideanSpace ℝ (Fin d),
          HasDerivAt (fun r : ℝ => A δ r m ξ')
            (unregProfileRhs W f0 s' (fun b => A b s') δ m ξ') s' :=
        fun s' hs' ξ' => ih (by omega) δ hδsum s' hs' m ξ'
      -- the naming identity at `δ`, as a slope at the base point
      have hname : ∀ s' ∈ Set.Ioo (0 : ℝ) T,
          HasDerivAt (fun r : ℝ => A δ s' m (ξ + r • EuclideanSpace.single i (1 : ℝ)))
            (Complex.I * A (δ + Pi.single i 1) s' m ξ) 0 := by
        intro s' hs'
        have h := hAline s' (Set.Ioo_subset_Icc_self hs') δ (by omega) i m ξ 0
        simpa only [zero_smul, add_zero] using h
      have hR1 : ∀ s' ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ,
          HasDerivAt (fun r : ℝ => unregProfileRhs W f0 s' (fun b => A b s') δ m
              (ξ + r • EuclideanSpace.single i (1 : ℝ)))
            (Complex.I * unregProfileRhs W f0 s' (fun b => A b s') (δ + Pi.single i 1) m
              (ξ + τ • EuclideanSpace.single i (1 : ℝ))) τ :=
        fun s' hs' τ =>
          hRline s' (Set.Ioo_subset_Icc_self hs') δ (by omega) i m ξ τ
      have hR2 : ∀ s' ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ,
          HasDerivAt (fun r : ℝ => unregProfileRhs W f0 s' (fun b => A b s')
              (δ + Pi.single i 1) m (ξ + r • EuclideanSpace.single i (1 : ℝ)))
            (Complex.I * unregProfileRhs W f0 s' (fun b => A b s')
              (δ + Pi.single i 1 + Pi.single i 1) m
              (ξ + τ • EuclideanSpace.single i (1 : ℝ))) τ :=
        fun s' hs' τ =>
          hRline s' (Set.Ioo_subset_Icc_self hs') (δ + Pi.single i 1)
            (by rw [hsum1]; omega) i m ξ τ
      -- the second-derivative bound
      set Bxi : ℝ := ‖ξ‖ + 1 + T * ‖(latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖ with hBxi
      have hBxi0 : (0 : ℝ) ≤ Bxi := by
        rw [hBxi]
        have h1 : (0 : ℝ) ≤ ‖ξ‖ := norm_nonneg _
        have h2 : (0 : ℝ) ≤ T * ‖(latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖ :=
          mul_nonneg hT0 (norm_nonneg _)
        linarith
      set Mc : ℝ := Ksum * ((Bxi + (N : ℝ)) * Cf0 + (Bxi + (N : ℝ)) * CA) with hMc
      have hNR : (0 : ℝ) ≤ Bxi + (N : ℝ) := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
        linarith
      have hMc0 : (0 : ℝ) ≤ Mc := by
        rw [hMc]
        have h1 : (0 : ℝ) ≤ (Bxi + (N : ℝ)) * Cf0 := mul_nonneg hNR hCf0
        have h2 : (0 : ℝ) ≤ (Bxi + (N : ℝ)) * CA := mul_nonneg hNR hCA
        exact mul_nonneg hKsum0 (by linarith)
      have hMbd : ∀ s' ∈ Set.Ioo (0 : ℝ) T, ∀ τ : ℝ, |τ| ≤ 1 →
          ‖unregProfileRhs W f0 s' (fun b => A b s')
            (δ + Pi.single i 1 + Pi.single i 1) m
            (ξ + τ • EuclideanSpace.single i (1 : ℝ))‖ ≤ Mc := by
        intro s' hs' τ hτ
        have hs'Icc : s' ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hs'
        have hb := hRbd s' hs'Icc (δ + Pi.single i 1 + Pi.single i 1) (by rw [hsum2]; omega) m
          (ξ + τ • EuclideanSpace.single i (1 : ℝ))
        refine hb.trans ?_
        have hvnorm : ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 := norm_euclidean_single_one i
        have hX : ‖ξ + τ • EuclideanSpace.single i (1 : ℝ)
            - s' • (latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖ ≤ Bxi := by
          have h1 := norm_sub_le (ξ + τ • EuclideanSpace.single i (1 : ℝ))
            (s' • (latticeToEuclidean m : EuclideanSpace ℝ (Fin d)))
          have h2 := norm_add_le ξ (τ • EuclideanSpace.single i (1 : ℝ))
          have h3 : ‖τ • EuclideanSpace.single i (1 : ℝ)‖ = |τ| := by
            rw [norm_smul, hvnorm, Real.norm_eq_abs, mul_one]
          have h4 : ‖s' • (latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖
              = |s'| * ‖(latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          have h5 : |s'| ≤ T := by
            rw [abs_of_nonneg hs'Icc.1]
            exact hs'Icc.2
          have h6 : |s'| * ‖(latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖
              ≤ T * ‖(latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖ :=
            mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
          rw [hBxi]
          rw [h3] at h2
          rw [h4] at h1
          linarith
        have hcast : ((∑ x, (δ + Pi.single i 1 + Pi.single i 1 : Fin d → ℕ) x : ℕ) : ℝ)
            ≤ (N : ℝ) := by
          have : (∑ x, (δ + Pi.single i 1 + Pi.single i 1 : Fin d → ℕ) x) ≤ N := by
            rw [hsum2]; omega
          exact_mod_cast this
        have hXN : ‖ξ + τ • EuclideanSpace.single i (1 : ℝ)
              - s' • (latticeToEuclidean m : EuclideanSpace ℝ (Fin d))‖
            + ((∑ x, (δ + Pi.single i 1 + Pi.single i 1 : Fin d → ℕ) x : ℕ) : ℝ)
              ≤ Bxi + (N : ℝ) := by linarith
        rw [hMc]
        refine mul_le_mul_of_nonneg_left ?_ hKsum0
        exact add_le_add (mul_le_mul_of_nonneg_right hXN hCf0)
          (mul_le_mul_of_nonneg_right hXN hCA)
      have hstep := hasDerivAt_moment_step (T := T) (M := Mc) (W := W) (f0 := f0) (A := A)
        i m ξ hIH hname hR1 hR2 hMc0 hMbd hs
      rw [← hδi]
      exact hstep

end

end Limit

end LandauDamping
