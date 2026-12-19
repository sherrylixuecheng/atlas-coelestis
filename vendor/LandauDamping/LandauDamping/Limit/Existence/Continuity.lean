import LandauDamping.Limit.Existence.Class

/-!
# P20 Layer D — continuity of the Duhamel integrand

Blueprint item 23. `Limit.duhamelMapZero`'s integral is an `intervalIntegral`, so it takes Mathlib's
junk value `0` at a frequency where the integrand is not interval-integrable, and
`intervalIntegral.integral_hasDerivAt_right` — the only route to `heqn`'s `HasDerivAt` —
additionally needs the integrand **continuous at the endpoint**. This module supplies both, from
the class of `Limit/Existence/Class.lean` and nothing else.

## Two directions, two mechanisms

* **In the velocity frequency `η`, at frozen time.** Everything in sight is a finite sum
  (`Π_ε`'s support) of products of continuous factors: the Gaussian symbol, the streaming symbol,
  the equilibrium's fibre and the datum's fibre. No analysis, only bookkeeping.
* **In the time `s`, at frozen frequency.** Here the time appears in *four* places — the field's
  datum `c_s`, the density trace's evaluation point `s·ℓ`, the streaming symbol, and the shear's
  shifted argument `η − s·ℓ` — and the class's `hlip`/`hfib` pair handles all four through
  `Limit.RegIterZero.continuousOn_comp` and `Limit.continuousOn_fieldCoeff_time`.

`Nonlinear.dtSymbol_shift` is what keeps the streaming symbol out of the `ℓ`-sum: at the shifted
frequency it is the symbol at `(k, η)`, independent of `ℓ`.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every `0 ≤ r`, every `W`.

⚠ **Base-time generalization (P20a Part A), disclosed.** The three `continuousOn_*_time` lemmas
were stated on `[-T, T]`; they are now stated on the window `Set.Icc (t0 - r) (t0 + r)` of
`Limit.RegIterZero`. No absolute-role hypothesis is needed by any of them — the proofs use only the
class and continuity of `s ↦ η − s·ℓ` — so this is a pure re-parameterization and no fidelity
verdict changes. Recovered at `(t0, r) := (0, T)`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` (`:257–279`);
`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel` (`:1694`). No item here
carries a source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Continuity of the symbols -/

/-- The Gaussian symbol is continuous in the velocity frequency. -/
theorem continuous_sepsSymbolC (ε : ℝ) (k : LatticeVec d) :
    Continuous (fun η : EuclideanSpace ℝ (Fin d) => ((sepsSymbol ε k η : ℝ) : ℂ)) :=
  (contDiff_ofReal_sepsSymbol ε k).continuous

/-- The streaming symbol is continuous in the velocity frequency. -/
theorem continuous_dtSymbol_fibre (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    Continuous (fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.dtSymbol t k η j) := by
  have hproj : Continuous (fun η : EuclideanSpace ℝ (Fin d) =>
      (((η - t • latticeToEuclidean k) j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_id.sub continuous_const))
  have heq : (fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.dtSymbol t k η j)
      = fun η : EuclideanSpace ℝ (Fin d) =>
          Complex.I * (((η - t • latticeToEuclidean k) j : ℝ) : ℂ) := by
    funext η
    rw [Nonlinear.dtSymbol_apply]
  rw [heq]
  exact continuous_const.mul hproj

/-- The streaming symbol is continuous in the time, at frozen frequency. -/
theorem continuous_dtSymbol_time (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Continuous (fun s : ℝ => Nonlinear.dtSymbol s k η j) := by
  have hproj : Continuous (fun s : ℝ => (((η - s • latticeToEuclidean k) j : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const)))
  have heq : (fun s : ℝ => Nonlinear.dtSymbol s k η j)
      = fun s : ℝ => Complex.I * (((η - s • latticeToEuclidean k) j : ℝ) : ℂ) := by
    funext s
    rw [Nonlinear.dtSymbol_apply]
  rw [heq]
  exact continuous_const.mul hproj

/-- The zeroth velocity gradient of the equilibrium, in the shape the continuity proofs use. -/
theorem gradVCoeff_zero_apply (f0 : (Fin d → ℕ) → MixedCoeffField d d) (j : Fin d)
    (m : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    gradVCoeff f0 0 j m η = Complex.I * ((η j : ℝ) : ℂ) * f0 0 m η := by
  rw [gradVCoeff_apply]
  simp

/-! ## Continuity in the velocity frequency, at frozen time -/

/-- The background term's fibre is continuous. A finite sum of products of continuous factors. -/
theorem continuous_regBg_fibre {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    (c : MixedCoeffField d d) (g : Fin d → MixedCoeffField d d)
    (hg : ∀ (j : Fin d) (m : LatticeVec d), Continuous (g j m)) (k : LatticeVec d) :
    Continuous (fun η => regBg ε W t c g k η) := by
  classical
  have heq : (fun η => regBg ε W t c g k η)
      = fun η => ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          fieldCoeff ε W c t l j * g j (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    rw [regBg]
    exact shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) (fieldCoeff ε W c t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j) g k η
  rw [heq]
  refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul ((hg j (k - l)).comp (continuous_id.sub continuous_const))

/-- The quadratic term's fibre is continuous. -/
theorem continuous_regQuad_fibre {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    (c : MixedCoeffField d d) (hc : ∀ m : LatticeVec d, Continuous (c m)) (k : LatticeVec d) :
    Continuous (fun η => regQuad ε W t c k η) := by
  classical
  have hu : ∀ (j : Fin d) (m : LatticeVec d), Continuous (dtMul t (Seps ε c) j m) := by
    intro j m
    have heq : dtMul t (Seps ε c) j m
        = fun x => Nonlinear.dtSymbol t m x j * (((sepsSymbol ε m x : ℝ) : ℂ) * c m x) := by
      funext x
      rw [dtMul_apply, Seps_apply]
    rw [heq]
    exact (continuous_dtSymbol_fibre t m j).mul
      ((continuous_sepsSymbolC ε m).mul (hc m))
  have heq : (fun η => regQuad ε W t c k η)
      = fun η => ((sepsSymbol ε k η : ℝ) : ℂ)
          * ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
              fieldCoeff ε W c t l j
                * dtMul t (Seps ε c) j (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    rw [regQuad, Seps_apply]
    congr 1
    exact shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) (fieldCoeff ε W c t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
      (dtMul t (Seps ε c)) k η
  rw [heq]
  refine (continuous_sepsSymbolC ε k).mul ?_
  refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul ((hu j (k - l)).comp (continuous_id.sub continuous_const))

/-- **The whole `α = 0` vector field has continuous velocity fibres.** This is what makes
`RegProfileSolution.hmeas` free at the constructed solution, and it is one half of blueprint item
23. -/
theorem continuous_regProfileRhsZero_fibre {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : ∀ m : LatticeVec d, Continuous (f0 0 m)) (c : MixedCoeffField d d)
    (hc : ∀ m : LatticeVec d, Continuous (c m)) (k : LatticeVec d) :
    Continuous (fun η => regProfileRhsZero ε W f0 t c k η) := by
  have hg : ∀ (j : Fin d) (m : LatticeVec d), Continuous (gradVCoeff f0 0 j m) := by
    intro j m
    have heq : gradVCoeff f0 0 j m
        = fun η => Complex.I * ((η j : ℝ) : ℂ) * f0 0 m η := by
      funext η
      exact gradVCoeff_zero_apply f0 j m η
    rw [heq]
    exact (continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul (hf0 m)
  have heq : (fun η => regProfileRhsZero ε W f0 t c k η)
      = fun η => -(regBg ε W t c (gradVCoeff f0 0) k η) - regQuad ε W t c k η := by
    funext η
    rw [regProfileRhsZero_apply]
  rw [heq]
  exact (continuous_regBg_fibre hε W t c (gradVCoeff f0 0) hg k).neg.sub
    (continuous_regQuad_fibre hε W t c hc k)

/-! ## Continuity in the time, at frozen frequency -/

/-- The background term is continuous in time along the class. -/
theorem continuousOn_regBg_time {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : ∀ m : LatticeVec d, Continuous (f0 0 m)) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s => regBg ε W s (c s) (gradVCoeff f0 0) k η)
      (Set.Icc (t0 - r) (t0 + r)) := by
  classical
  have heq : (fun s => regBg ε W s (c s) (gradVCoeff f0 0) k η)
      = fun s => ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          fieldCoeff ε W (c s) s l j
            * (Complex.I * (((η - s • latticeToEuclidean l) j : ℝ) : ℂ)
                * f0 0 (k - l) (η - s • latticeToEuclidean l)) := by
    funext s
    rw [regBg, shearDot_eq_finsetSum_of_support s (regModes (d := d) hε) (fieldCoeff ε W (c s) s)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (c s) s hl j)
      (gradVCoeff f0 0) k η]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gradVCoeff_zero_apply]
  rw [heq]
  refine continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun j _ => ?_
  have hpath : ContinuousOn (fun s : ℝ => η - s • latticeToEuclidean l)
      (Set.Icc (t0 - r) (t0 + r)) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
  refine (continuousOn_fieldCoeff_time hε hq0 W hc l j).mul ?_
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_const.mul
      ((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).comp_continuousOn hpath)
  · exact (hf0 (k - l)).comp_continuousOn hpath

/-- The quadratic term is continuous in time along the class. `Nonlinear.dtSymbol_shift` moves the
streaming symbol to the outer frequency, where it is `ℓ`-independent. -/
theorem continuousOn_regQuad_time {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s => regQuad ε W s (c s) k η) (Set.Icc (t0 - r) (t0 + r)) := by
  classical
  have heq : (fun s => regQuad ε W s (c s) k η)
      = fun s => ((sepsSymbol ε k η : ℝ) : ℂ)
          * ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
              fieldCoeff ε W (c s) s l j
                * (Nonlinear.dtSymbol s k η j
                    * (((sepsSymbol ε (k - l) (η - s • latticeToEuclidean l) : ℝ) : ℂ)
                        * c s (k - l) (η - s • latticeToEuclidean l))) := by
    funext s
    rw [regQuad, Seps_apply,
      shearDot_eq_finsetSum_of_support s (regModes (d := d) hε) (fieldCoeff ε W (c s) s)
        (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (c s) s hl j)
        (dtMul s (Seps ε (c s))) k η]
    congr 1
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dtMul_apply, Seps_apply, Nonlinear.dtSymbol_shift]
  rw [heq]
  refine continuousOn_const.mul ?_
  refine continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun j _ => ?_
  have hpath : ContinuousOn (fun s : ℝ => η - s • latticeToEuclidean l)
      (Set.Icc (t0 - r) (t0 + r)) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
  refine (continuousOn_fieldCoeff_time hε hq0 W hc l j).mul ?_
  refine ContinuousOn.mul (continuous_dtSymbol_time k η j).continuousOn ?_
  refine ContinuousOn.mul ?_ (hc.continuousOn_comp hq0 (k - l) hpath)
  exact (continuous_sepsSymbolC ε (k - l)).comp_continuousOn hpath

/-- **Blueprint item 23's continuity half: the Duhamel integrand is continuous in time.**

Both terms, assembled. With this the integrand is continuous on a compact interval, hence
interval-integrable (`Limit.intervalIntegrable_regProfileRhsZero`), and continuous at each endpoint,
which is what `intervalIntegral.integral_hasDerivAt_right` consumes. -/
theorem continuousOn_regProfileRhsZero_time {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : ∀ m : LatticeVec d, Continuous (f0 0 m)) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s => regProfileRhsZero ε W f0 s (c s) k η) (Set.Icc (t0 - r) (t0 + r)) := by
  have heq : (fun s => regProfileRhsZero ε W f0 s (c s) k η)
      = fun s => -(regBg ε W s (c s) (gradVCoeff f0 0) k η) - regQuad ε W s (c s) k η := by
    funext s
    rw [regProfileRhsZero_apply]
  rw [heq]
  exact (continuousOn_regBg_time hε hq0 W hc hf0 k η).neg.sub
    (continuousOn_regQuad_time hε hq0 W hc k η)

end

end Limit

end LandauDamping
