import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitEquation
import LandauDamping.Limit.EpsilonLimit.HkmClass.RhsLineBound

/-!
# R10 — the continuity equation for the density trace, derived from the profile equation

`Limit.ScatteringData` carries two fields as hypotheses, `hdtTrace` (differentiability of the bare
density trace `s ↦ â₀(s, k, s·k)`) and `hcurrent` (`lem:P15-continuity`).  This module derives
both, at the `ε` limit, from facts already in the tree — **no new estimate, and no velocity
integral**.

## The mechanism, in one line

Write `g(s) = â₀(s, k, s·k)` for the bare density trace.  Two things move with `s`: the profile's
own time dependence, and the evaluation point.  The chain rule splits them,

    g'(t) = (∂_t â₀)(t, k, t·k)  +  Σ_j k_j (∂_{η_j} â₀)(t, k, t·k) ,

and the two inputs are landed:

* the **first term vanishes identically** — `unregProfileRhs_zero_onLine` below.  Both summands of
  `eq:unreg-profile` at `α = 0` carry the streaming symbol `i(η − t·k)_j` at the *outer* frequency
  (the background one after the homogeneous collapse `shearDot_gradVCoeff_of_homogeneous` puts it
  at `ℓ = k`, the quadratic one by the shear invariance `Nonlinear.dtSymbol_shift`), and that
  symbol is `0` exactly on the trace line `η = t·k`.  This is the coefficient-side form of
  "`∫ ∇_v·(E f) dv = 0`", i.e. of the fact that the field term is a velocity divergence — the same
  mechanism `EpsilonLimit/MeanZero.lean` uses at the single total-mass mode `(0,0)`, here at
  **every** mode on its own trace line;
* the second term is the naming identity `EpsilonLimitSetup.coordDerivX_limitMomentRep`,
  `∂_{η_j} â₀ = i·â_{e_j}`.

So `g'(t) = i · Σ_j k_j â_{e_j}(t, k, t·k)`.

## ⚠ The sign: `+i`, not `−i`

`ScatteringData.hcurrent` is spelled `∂_t ρ̂ = −i Σ_j k_j (v_j f)^_k(t, tk)`.  **That sign is not
derivable here, and its negation is** — see the register entry
`MATH-R10-continuity-sign-convention`.  The reason is a convention clash internal to the
repository, not an analytic gap:

* this project's velocity-moment naming convention is `∂_η^β a_α = i^{|β|} a_{α+β}`
  (`Limit.IsVelocityMomentFamily`, `EpsilonLimitSetup.coordDerivX_limitMomentRep`,
  `ScatteringData.hvelAll`), i.e. the moment family is the one for which `∂_η` *raises* the index
  with a `+i`;
* the trace line is `η = +t·k` (`Limit.bareTrace`) and the shear shifts by `η − t·ℓ`
  (`Limit.shearDot`), which together pin the velocity Fourier convention to `e^{−i⟪η,v⟫}`, for
  which `∂_{η_j} f̂ = −i (v_j f)^`.

The two are off by `(−1)^{|β|}`: under the repository's own trace/shear structure, `a_α` is
`(−1)^{|α|}` times the mixed Fourier coefficient of `v^α f`, so the source's `−i Σ k_j (v_j f)^`
**is** the `+i Σ k_j a_{e_j}` proved below.  A one-line witness that no other reading survives:
take `W = 0`, so that `unregProfileRhs` vanishes identically and `â₀(t,k,η) = F(k,η)` is constant
in time; then `g'(t) = k·∂_η F(k,tk)`, while `−i Σ_j k_j a_{e_j} = −k·∂_η F(k,tk)`.  Nothing but the
zero family satisfies both.

`hdtTrace` therefore closes verbatim; `hcurrent` closes with the sign of its right-hand side
flipped, and the flip is a naming-convention correction rather than a weakening.

## Interval and regime

The **open** horizon `(0, T)`, every lattice mode `k`, every dimension.  The endpoint restriction
is inherited from `EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_zero` and is the standing
`MATH-P15E-pointwise-equation-endpoints`; `ScatteringData.hdtTrace`/`hcurrent` are stated on
`[0, ∞)`, which this module does not reach at `t = 0` and does not reach beyond `T`.

Budget: `d < 2q` and `1 + q ≤ ⌊P.m⌋` — one order of headroom above the naming identity's trace
order, exactly what `hasFDerivAt_limitMomentRep` at `β = 0` costs.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The right-hand side on the trace line -/

/-- **The `α = 0` right-hand side of `eq:unreg-profile` vanishes on the trace line `η = t·k`.**

Both summands carry the streaming symbol `i(η − t·k)_j` at the *outer* frequency: the background
one because spatial homogeneity of `f̂⁰` collapses the internal sum onto `ℓ = k`
(`shearDot_gradVCoeff_of_homogeneous`) and `gradVCoeff f⁰ 0 j` is `i·ζ_j·f̂⁰₀(0,ζ)` there, the
quadratic one by the shear invariance `Nonlinear.dtSymbol_shift`.  On the line the symbol is `0`.

This is the coefficient-side statement that the field term of the Vlasov equation is a velocity
divergence, and it needs **only** spatial homogeneity of the equilibrium — no summability, no size
bound, no hypothesis at all on the coefficient family `a`.

faithfulness: exact. -/
theorem unregProfileRhs_zero_onLine {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ eta : EuclideanSpace ℝ (Fin d), f0 alpha m eta = 0)
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (k : LatticeVec d) :
    unregProfileRhs W f0 t a 0 k (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) = 0 := by
  classical
  have hline : (t • (latticeToEuclidean (d := d) k) : EuclideanSpace ℝ (Fin d))
      - t • (latticeToEuclidean (d := d) k) = 0 := sub_self _
  have hbg : shearDot t (bareFieldCoeff W (a 0) t) (gradVCoeff f0 0) k
      (t • (latticeToEuclidean (d := d) k)) = 0 := by
    rw [shearDot_gradVCoeff_of_homogeneous hf0hom t (bareFieldCoeff W (a 0) t) 0 k
      (t • (latticeToEuclidean (d := d) k))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hline]
    simp
  have hquad : shearDot t (bareFieldCoeff W (a 0) t) (dtMul t (a 0)) k
      (t • (latticeToEuclidean (d := d) k)) = 0 := by
    have hsym : ∀ j : Fin d,
        Nonlinear.dtSymbol t k (t • (latticeToEuclidean (d := d) k)) j = 0 := by
      intro j
      rw [Nonlinear.dtSymbol_apply, hline]
      simp
    have hterm : ∀ l : LatticeVec d,
        (∑ j : Fin d, bareFieldCoeff W (a 0) t l j
            * dtMul t (a 0) j (k - l)
              ((t • (latticeToEuclidean (d := d) k)) - t • latticeToEuclidean l)) = 0 := by
      intro l
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dtMul_apply, Nonlinear.dtSymbol_shift, hsym j, zero_mul, mul_zero]
    rw [shearDot_apply, tsum_congr hterm]
    exact tsum_zero
  rw [unregProfileRhs_apply, unregQuad_zero, hbg, hquad]
  ring

/-! ## The chain rule at the moving evaluation point -/

/-- **The time slot contributes nothing to the trace derivative.**

If the coefficient family solves the `α = 0` profile equation at every interior horizon time and
its right-hand side is dominated by `C·‖η − r·k‖` — the shape
`norm_unregProfileRhs_le_of_sup` delivers at `β = 0`, and the honest quantitative form of
`unregProfileRhs_zero_onLine` — then the bare density trace has exactly the derivative of the
*frozen-time* profile along the trace line.

The mean value inequality on the segment between `s` and `t` gives
`‖a(s) − a(t)‖(k, s·k) ≤ C‖k‖|s − t|²`, which is `o(|s − t|)`; no joint differentiability in
`(t, η)` is used or needed, which is what makes this cheap. -/
theorem hasDerivAt_bareTrace_of_profileEquation
    {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {A : ℝ → (Fin d → ℕ) → MixedCoeffField d d} {T t Cbd : ℝ} {V : ℂ}
    (k : LatticeVec d) (ht : t ∈ Set.Ioo (0 : ℝ) T) (hCbd : 0 ≤ Cbd)
    (heqn : ∀ r ∈ Set.Ioo (0 : ℝ) T, ∀ eta : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun s : ℝ => A s 0 k eta) (unregProfileRhs W f0 r (A r) 0 k eta) r)
    (hrhs : ∀ r ∈ Set.Ioo (0 : ℝ) T, ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖unregProfileRhs W f0 r (A r) 0 k eta‖
        ≤ Cbd * ‖eta - r • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖)
    (heta : HasDerivAt
      (fun s : ℝ => A t 0 k (s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))) V t) :
    HasDerivAt (fun s : ℝ => bareTrace (A s 0) s k) V t := by
  classical
  have hbt : ∀ s : ℝ, bareTrace (A s 0) s k
      = A s 0 k (s • (latticeToEuclidean (d := d) k)) := fun _ => rfl
  simp only [hbt]
  -- the quadratic gap between the moving trace and the frozen-time curve
  have hkey : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      ‖A s 0 k (s • (latticeToEuclidean (d := d) k))
          - A t 0 k (s • (latticeToEuclidean (d := d) k))‖
        ≤ (Cbd * ‖(latticeToEuclidean (d := d) k)‖ * |s - t|) * ‖s - t‖ := by
    intro s hs
    have hsub : Set.Icc (min s t) (max s t) ⊆ Set.Ioo (0 : ℝ) T := by
      intro r hr
      exact ⟨lt_of_lt_of_le (lt_min hs.1 ht.1) hr.1, lt_of_le_of_lt hr.2 (max_lt hs.2 ht.2)⟩
    have hconv : Convex ℝ (Set.Icc (min s t) (max s t)) := convex_Icc _ _
    have hsS : s ∈ Set.Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
    have htS : t ∈ Set.Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hderiv : ∀ r ∈ Set.Icc (min s t) (max s t),
        HasDerivWithinAt (fun r' : ℝ => A r' 0 k (s • (latticeToEuclidean (d := d) k)))
          (unregProfileRhs W f0 r (A r) 0 k (s • (latticeToEuclidean (d := d) k)))
          (Set.Icc (min s t) (max s t)) r :=
      fun r hr => (heqn r (hsub hr) (s • (latticeToEuclidean (d := d) k))).hasDerivWithinAt
    have hbound : ∀ r ∈ Set.Icc (min s t) (max s t),
        ‖unregProfileRhs W f0 r (A r) 0 k (s • (latticeToEuclidean (d := d) k))‖
          ≤ Cbd * ‖(latticeToEuclidean (d := d) k)‖ * |s - t| := by
      intro r hr
      have habs : |s - r| ≤ |s - t| := by
        rcases le_total s t with h | h
        · rw [min_eq_left h, max_eq_right h] at hr
          rw [abs_of_nonpos (by linarith [hr.1] : s - r ≤ 0),
            abs_of_nonpos (by linarith : s - t ≤ 0)]
          linarith [hr.2]
        · rw [min_eq_right h, max_eq_left h] at hr
          rw [abs_of_nonneg (by linarith [hr.2] : (0 : ℝ) ≤ s - r),
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - t)]
          linarith [hr.1]
      have hnorm : ‖(s • (latticeToEuclidean (d := d) k)) - r • (latticeToEuclidean (d := d) k)‖
          = |s - r| * ‖(latticeToEuclidean (d := d) k)‖ := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have h1 : |s - r| * ‖(latticeToEuclidean (d := d) k)‖
          ≤ |s - t| * ‖(latticeToEuclidean (d := d) k)‖ :=
        mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      calc ‖unregProfileRhs W f0 r (A r) 0 k (s • (latticeToEuclidean (d := d) k))‖
          ≤ Cbd * ‖(s • (latticeToEuclidean (d := d) k))
              - r • (latticeToEuclidean (d := d) k)‖ :=
            hrhs r (hsub hr) (s • (latticeToEuclidean (d := d) k))
        _ = Cbd * (|s - r| * ‖(latticeToEuclidean (d := d) k)‖) := by rw [hnorm]
        _ ≤ Cbd * (|s - t| * ‖(latticeToEuclidean (d := d) k)‖) :=
            mul_le_mul_of_nonneg_left h1 hCbd
        _ = Cbd * ‖(latticeToEuclidean (d := d) k)‖ * |s - t| := by ring
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound htS hsS
  -- hence the gap is `o(|s − t|)`
  have hM : (0 : ℝ) ≤ Cbd * ‖(latticeToEuclidean (d := d) k)‖ :=
    mul_nonneg hCbd (norm_nonneg _)
  have hlittle : (fun s : ℝ => A s 0 k (s • (latticeToEuclidean (d := d) k))
        - A t 0 k (s • (latticeToEuclidean (d := d) k)))
      =o[𝓝 t] fun s : ℝ => s - t := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hden : (0 : ℝ) < Cbd * ‖(latticeToEuclidean (d := d) k)‖ + 1 := by linarith
    have hδpos : 0 < c / (Cbd * ‖(latticeToEuclidean (d := d) k)‖ + 1) := div_pos hc hden
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t hδpos] with s hs hball
    have hd : |s - t| < c / (Cbd * ‖(latticeToEuclidean (d := d) k)‖ + 1) := by
      rwa [Metric.mem_ball, Real.dist_eq] at hball
    have habs0 : (0 : ℝ) ≤ |s - t| := abs_nonneg _
    have h2 : Cbd * ‖(latticeToEuclidean (d := d) k)‖ * |s - t|
        ≤ Cbd * ‖(latticeToEuclidean (d := d) k)‖
            * (c / (Cbd * ‖(latticeToEuclidean (d := d) k)‖ + 1)) :=
      mul_le_mul_of_nonneg_left hd.le hM
    have h3 : Cbd * ‖(latticeToEuclidean (d := d) k)‖
          * (c / (Cbd * ‖(latticeToEuclidean (d := d) k)‖ + 1)) ≤ c := by
      rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [hc.le, hM]
    have h4 : Cbd * ‖(latticeToEuclidean (d := d) k)‖ * |s - t| ≤ c := le_trans h2 h3
    have hst : ‖s - t‖ = |s - t| := Real.norm_eq_abs _
    refine le_trans (hkey s hs) ?_
    rw [hst]
    exact mul_le_mul_of_nonneg_right h4 habs0
  have hgap : HasDerivAt (fun s : ℝ => A s 0 k (s • (latticeToEuclidean (d := d) k))
      - A t 0 k (s • (latticeToEuclidean (d := d) k))) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hlittle
  -- the explicit type keeps the sum in λ-form: `HasDerivAt.add` otherwise leaves the `Pi`
  -- addition of the two functions, which `hfun` cannot rewrite
  have hcomb : HasDerivAt (fun s : ℝ => A t 0 k (s • (latticeToEuclidean (d := d) k))
        + (A s 0 k (s • (latticeToEuclidean (d := d) k))
          - A t 0 k (s • (latticeToEuclidean (d := d) k)))) (V + 0) t := heta.add hgap
  have hfun : (fun s : ℝ => A t 0 k (s • (latticeToEuclidean (d := d) k))
        + (A s 0 k (s • (latticeToEuclidean (d := d) k))
          - A t 0 k (s • (latticeToEuclidean (d := d) k))))
      = fun s : ℝ => A s 0 k (s • (latticeToEuclidean (d := d) k)) := by
    funext s; ring
  rw [hfun, add_zero] at hcomb
  exact hcomb

/-- **The frozen-time derivative along the trace line, named.**

The Fréchet derivative of the `α = 0` fibre in the velocity frequency, contracted against the
direction `k`, is `i Σ_j k_j a_{e_j}` — the naming identity read along one line.  The hypothesis is
exactly `EpsilonLimitSetup.hasFDerivAt_limitMomentRep` at `β = 0`, with
`EpsilonLimitSetup.limitMomentFDeriv` written out. -/
theorem hasDerivAt_onLine_of_fderiv_naming
    {b : (Fin d → ℕ) → MixedCoeffField d d} (t : ℝ) (k : LatticeVec d)
    (hfd : HasFDerivAt (fun z : X d => b 0 k (xToEuclidean z))
      (∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
        (Complex.I * b (Pi.single i (1 : ℕ)) k
          (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))))
      (t • (euclideanToX (latticeToEuclidean k) : X d))) :
    HasDerivAt (fun s : ℝ => b 0 k (s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))))
      (Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ) * b (Pi.single j (1 : ℕ)) k
        (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))) t := by
  classical
  have hcurve : HasDerivAt (fun s : ℝ => s • (euclideanToX (latticeToEuclidean (d := d) k) : X d))
      (euclideanToX (latticeToEuclidean (d := d) k) : X d) t := by
    simpa using (hasDerivAt_id t).smul_const
      (euclideanToX (latticeToEuclidean (d := d) k) : X d)
  have hcomp := hfd.comp_hasDerivAt t hcurve
  have hfun : ((fun z : X d => b 0 k (xToEuclidean z))
      ∘ fun s : ℝ => s • (euclideanToX (latticeToEuclidean (d := d) k) : X d))
      = fun s : ℝ => b 0 k (s • (latticeToEuclidean (d := d) k)) := rfl
  rw [hfun] at hcomp
  have hval : (∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
        (Complex.I * b (Pi.single i (1 : ℕ)) k (t • (latticeToEuclidean (d := d) k))))
        (euclideanToX (latticeToEuclidean (d := d) k) : X d)
      = Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ) * b (Pi.single j (1 : ℕ)) k
          (t • (latticeToEuclidean (d := d) k)) := by
    rw [ContinuousLinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    have hcoord : (euclideanToX (latticeToEuclidean (d := d) k) : X d) i = ((k i : ℤ) : ℝ) := rfl
    rw [hcoord]
    -- `rw [Complex.real_smul]` does not fire: the `ℝ`-action here comes from `smulRight`'s
    -- module structure, defeq to but not syntactically `Complex`'s own, so the identification
    -- has to be made by a defeq-checking tactic
    refine Complex.real_smul.trans ?_
    push_cast
    ring
  rwa [hval] at hcomp

/-! ## The `ε` limit -/

/-- The amplitude of the trace-line bound on `eq:unreg-profile`'s `α = 0` right-hand side: the
field's `ℓ¹` lattice mass times the two sup bounds it multiplies. -/
def limitRhsLineConst {P : LDParameters d} (D : EpsilonLimitEquationSetup P) (q : ℕ) : ℝ :=
  limitFieldMass D.toEpsilonLimitSetup
    * (D.equil.C_f0 + gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M)

theorem limitRhsLineConst_nonneg {P : LDParameters d} (D : EpsilonLimitEquationSetup P) {q : ℕ}
    (hq : d < 2 * q) : 0 ≤ limitRhsLineConst D q := by
  have h1 : (0 : ℝ) ≤ limitFieldMass D.toEpsilonLimitSetup :=
    limitFieldMass_nonneg D.toEpsilonLimitSetup
  have h2 : (0 : ℝ) ≤ D.equil.C_f0 :=
    le_trans (norm_nonneg _) (D.norm_f0_zeroMode_le 0)
  have h3 : (0 : ℝ) ≤ gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M :=
    gevreyMomentSupConst_nonneg d P hq 0 D.toEpsilonLimitSetup.M_nonneg
  rw [limitRhsLineConst]
  exact mul_nonneg h1 (by linarith)

/-- **The trace-line bound at the `ε` limit.**

    ‖R[f⁰, â]_0(k, η)‖ ≤ C·‖η − t·k‖      on the horizon, uniformly in `k` and `η` .

`norm_unregProfileRhs_le_of_sup` at `β = 0` and `N = 0`, with the four inputs read off the setup:
the field's `ℓ¹` mass (`tsum_bareFieldCoeff_limitCoeffRep_le`), the horizon-uniform sup bound on
the retained moments (`norm_limitMomentRep_le_horizon`), the equilibrium's spatial homogeneity and
its zero-mode sup bound. -/
theorem EpsilonLimitEquationSetup.norm_unregProfileRhs_le_line {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q : ℕ} (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) 0 k eta‖
      ≤ limitRhsLineConst D q
          * ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
  classical
  have hz : D.toEpsilonLimitSetup.limitMomentRep 0 t = D.toEpsilonLimitSetup.limitCoeffRep t :=
    D.toEpsilonLimitSetup.limitMomentRep_zero hq hq0 ht
  have hEsum : Summable fun l : LatticeVec d =>
      ∑ j : Fin d, ‖bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitMomentRep 0 t) t l j‖ := by
    rw [hz]
    exact D.toEpsilonLimitSetup.summable_bareFieldCoeff_limitCoeffRep ht
  have hKsum : (∑' l : LatticeVec d, ∑ j : Fin d,
      ‖bareFieldCoeff D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.limitMomentRep 0 t) t l j‖)
      ≤ limitFieldMass D.toEpsilonLimitSetup := by
    rw [hz]
    exact D.toEpsilonLimitSetup.tsum_bareFieldCoeff_limitCoeffRep_le ht
  have hCA : (0 : ℝ) ≤ gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M :=
    gevreyMomentSupConst_nonneg d P hq 0 D.toEpsilonLimitSetup.M_nonneg
  have hAbd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ 0 → ∀ (m : LatticeVec d)
      (zeta : EuclideanSpace ℝ (Fin d)),
      ‖D.toEpsilonLimitSetup.limitMomentRep gam t m zeta‖
        ≤ gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M := by
    intro gam hgam m zeta
    exact D.toEpsilonLimitSetup.norm_limitMomentRep_le_horizon ht hq (by omega) m zeta
  have hf0hom : ∀ (gam : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), D.toEpsilonLimitSetup.f0 gam m zeta = 0 :=
    fun gam m hm zeta => D.toEpsilonLimitSetup.f0_eq_zero_of_ne gam hm zeta
  have hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ 0 →
      ∀ zeta : EuclideanSpace ℝ (Fin d),
        ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ D.equil.C_f0 := by
    intro gam hgam zeta
    have hgam0 : gam = 0 := by
      funext i
      have hsum : ∑ x, gam x = 0 := Nat.le_zero.mp hgam
      have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      simpa using hi
    rw [hgam0]
    exact D.norm_f0_zeroMode_le zeta
  have hbase := norm_unregProfileRhs_le_of_sup (N := 0)
    (W := D.toEpsilonLimitSetup.W) (f0 := D.toEpsilonLimitSetup.f0)
    (A := fun gam => D.toEpsilonLimitSetup.limitMomentRep gam t) (t := t)
    (CA := gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M)
    (Cf0 := D.equil.C_f0) (Ksum := limitFieldMass D.toEpsilonLimitSetup)
    hEsum hKsum hCA hAbd hf0hom hf0bd (β := 0) (by simp) k eta
  refine le_trans hbase (le_of_eq ?_)
  rw [limitRhsLineConst]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, add_zero]
  ring

/-- **`hdtTrace` and `hcurrent` together, at the `ε` limit.**

    d/ds [ â₀(s, k, s·k) ] |_{s=t}  =  i · Σ_j k_j · â_{e_j}(t, k, t·k) ,

at every interior horizon time and every lattice mode.  This is `ScatteringData.hdtTrace`'s
existence claim together with `ScatteringData.hcurrent`'s value claim, **with the sign of the
value `+i` rather than `−i`**; see the module docstring and
`MATH-R10-continuity-sign-convention`. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_bareTrace_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q : ℕ} (hq : d < 2 * q) (hq1 : 1 + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (k : LatticeVec d) :
    HasDerivAt (fun s : ℝ => bareTrace (D.toEpsilonLimitSetup.limitMomentRep 0 s) s k)
      (Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ)
        * bareTrace (D.toEpsilonLimitSetup.limitMomentRep (Pi.single j (1 : ℕ)) t) t k) t := by
  classical
  have htIcc : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := Set.Ioo_subset_Icc_self ht
  have hq0 : q ≤ Nat.floor P.m := by omega
  have hbudget : (∑ i, (0 : Fin d → ℕ) i) + 1 + q ≤ Nat.floor P.m := by simpa using hq1
  have hpt : xToEuclidean (t • (euclideanToX (latticeToEuclidean (d := d) k) : X d))
      = t • (latticeToEuclidean (d := d) k) := rfl
  have hfd : HasFDerivAt
      (fun z : X d => D.toEpsilonLimitSetup.limitMomentRep 0 t k (xToEuclidean z))
      (∑ i : Fin d, (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).smulRight
        (Complex.I * D.toEpsilonLimitSetup.limitMomentRep (Pi.single i (1 : ℕ)) t k
          (t • (latticeToEuclidean (d := d) k))))
      (t • (euclideanToX (latticeToEuclidean (d := d) k) : X d)) := by
    have h := D.toEpsilonLimitSetup.hasFDerivAt_limitMomentRep hq htIcc hbudget k
      (t • (euclideanToX (latticeToEuclidean (d := d) k) : X d))
    simpa only [EpsilonLimitSetup.limitMomentFDeriv, hpt, zero_add] using h
  have heta := hasDerivAt_onLine_of_fderiv_naming
    (b := fun gam => D.toEpsilonLimitSetup.limitMomentRep gam t) t k hfd
  refine hasDerivAt_bareTrace_of_profileEquation (W := D.toEpsilonLimitSetup.W)
    (f0 := D.toEpsilonLimitSetup.f0)
    (A := fun s gam => D.toEpsilonLimitSetup.limitMomentRep gam s)
    (T := D.toEpsilonLimitSetup.T) (Cbd := limitRhsLineConst D q)
    k ht (limitRhsLineConst_nonneg D hq) ?_ ?_ heta
  · intro r hr eta
    exact D.hasDerivAt_limitMomentRep_zero hq hq0 hr k eta
  · intro r hr eta
    exact D.norm_unregProfileRhs_le_line hq hq0 (Set.Ioo_subset_Icc_self hr) k eta

/-- **The continuity equation at the `ε` limit, in `deriv` form.**

The shape `ScatteringData.continuity_equation` re-exports, at the constructed family and with the
corrected sign. -/
theorem EpsilonLimitEquationSetup.deriv_bareTrace_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q : ℕ} (hq : d < 2 * q) (hq1 : 1 + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) (k : LatticeVec d) :
    deriv (fun s : ℝ => bareTrace (D.toEpsilonLimitSetup.limitMomentRep 0 s) s k) t
      = Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ)
          * bareTrace (D.toEpsilonLimitSetup.limitMomentRep (Pi.single j (1 : ℕ)) t) t k :=
  (D.hasDerivAt_bareTrace_limitMomentRep hq hq1 ht k).deriv

end

end Limit

end LandauDamping
