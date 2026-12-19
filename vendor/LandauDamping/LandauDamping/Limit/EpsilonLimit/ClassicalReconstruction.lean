import LandauDamping.Base.FieldTrace.FieldBound.ModeDerivatives
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Synthesis
import LandauDamping.Limit.EpsilonLimit.PointwiseGevrey

/-!
# R8 Stage 1 — the classical physical-space reconstruction `F`, and its separate regularity

`_formalization/r8_classical_reconstruction.blueprint.md`, Stage 1 (items 1–3), and **only**
Stage 1: `F` is built, and shown separately continuous in `x` and `C^∞` in `v`.  Joint
`C¹_{t,x,v}` is Stage 2 and is deliberately not attempted here; see the "what is *not* here"
section below.

## The object

For a mixed coefficient field `a : LatticeVec d → ℝ^d → ℂ` (the intended instance being
`D.limitCoeffRep t`, whose `α = 0` pointwise equation is the landed
`GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil`), the reconstruction is the
double Fourier inversion in the blueprint's own order — **lattice series in `k` first, then the
continuous inverse transform in `η`**:

    latticeProfile a z η      = ∑_k a(k, η) · (2π)^{-d/2} e^{i k·z}          (the `k` series)
    profileReconstruction a z v = (2π)^{-d} ∫ latticeProfile a z η · e^{i⟪η,v⟫} dη   (the `η` leg)

`reconstruction A t x v := profileReconstruction (A t) x v` is then the blueprint's
`F (t) (x) (v)`, and `EpsilonLimitSetup.classicalReconstruction` instantiates it at the landed
`limitCoeffRep`.

**Target type `ℂ`, not `ℝ`.**  `cleanLD.tex`'s classical-solution definition has a real `f(t,x,v)`,
but `MixedCoeffField` is `ℂ`-valued and no Hermitian symmetry `a(−k, −η) = conj a(k, η)` is landed
for `limitCoeffRep`, so reality of the inversion is not available and is not asserted.  Recorded as
`MATH-R8-reconstruction-real-valued`.

## Where each regularity direction comes from

* **`v`** (`contDiff_profileReconstruction`): the frequency profile `latticeProfile a z` inherits
  the joint Gevrey decay of `a` (`norm_latticeProfile_le`), so all of its velocity-polynomial
  moments are integrable and `contDiff_velocitySynthesis` — Mathlib's `Real.contDiff_fourier`
  through the repo's `2π` bridge — gives `C^∞`.  This is the Paley–Wiener direction R3's packets
  used forwards, read backwards.
* **`x`** (`continuous_profileReconstruction_position`): the lattice series converges uniformly in
  `(z, η)` because `mixedBracket` is **joint** in `k` and `η`, so the very same decay hypothesis
  that runs the `v`-direction also runs this one (`Decay.lean`'s `norm_le_split`).  The `η`-integral
  is then continuous in `z` by dominated convergence against the `z`-free majorant
  `e^{-(λ/2)⟨η⟩^s}`.  **No separate estimate was needed** — that is the concrete answer to the
  blueprint's "check, don't assume" item 1.
* **`t`**: at the level of the *coefficient*, `EpsilonLimitSetup.continuousOn_limitCoeffRep` is
  landed.  Transporting it through the inversion needs a dominated-convergence step in `t` that is
  not attempted here.

**The decay hypothesis is discharged at the object being inverted.**
`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep` proves that the landed `ε`-limit
representative belongs to `HasMixedGevreyDecay` at `(C, λ, s) = (gevreySupConst d P t M, λ(t),
P.s)`, from the genuine Gevrey sup embedding of `Limit/EpsilonLimit/PointwiseGevrey.lean`.  So the
two `EpsilonLimitSetup.*` checkpoints below take **no** decay hypothesis.  The order is `P.s` and
not `1`: `LDParameters` forces `P.s < P.sstar ≤ 1` strictly, so the analytic endpoint is not what
this project's energy delivers, and that is why the class carries the order as a parameter.

The `v`-statement is `ContDiff ℝ ∞`, not real-analyticity.  Blueprint item 2 calls the conclusion
"genuinely smooth (real-analytic-type)"; `C^∞` is strictly stronger than the `C¹` that
`cleanLD.tex`'s classical-solution definition asks for and strictly weaker than analyticity.  At
the Gevrey order `s < 1` analyticity is in fact **false** in general, so nothing stronger than
`C^∞` is available here even in principle, and none is claimed.

## What is *not* here, on purpose

* **Joint `C¹_{t,x,v}`** — Stage 2.  Nothing below combines the three directions, and none of the
  separate statements implies the joint one.
* **The free-transport shift.**  `pullbackReconstruction` is defined (it is the object
  `bareTrace`'s characteristic line `η = tk` points at, and what Stages 3–4 will need), but no
  regularity is claimed for it: `v` occurs in *both* its slots, so even its `v`-smoothness is a
  joint statement about `(z, v)` and therefore Stage 2's business, not a corollary of anything
  here.
* **Uniformity of the decay constants in `t`.**  `hasMixedGevreyDecay_limitCoeffRep` holds at each
  horizon time separately, with `C = gevreySupConst d P t M` and rate `λ(t)`; both move with `t`.
  Nothing **in this module** supplies a single pair valid on all of `[0,T]`, which is what a joint
  `t`-statement would need.  One does exist elsewhere and a joint statement should reach for it
  rather than iterate the per-time form:
  `EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep_horizon`
  (`Limit/EpsilonLimit/JointRegularity/Uniform.lean`), at the `t`-free triple
  `(gevreySupConst d P 0 M, lam P T, P.s)`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The lattice profile: the `k`-series leg of the inversion -/

/-- **The `k`-leg of the double inversion.**  At a fixed velocity frequency `η`, the lattice
Fourier series of the coefficient field:

    latticeProfile a z η = ∑'_k a(k, η) · e_k(z),   e_k(z) = (2π)^{-d/2} e^{i k·z}.

Regime: every `d`, `a`, `z`, `η`.  A `tsum`, hence junk (`0`) where the family is not summable;
`HasMixedGevreyDecay.summable_latticeTerm` is what makes it converge. -/
def latticeProfile (a : MixedCoeffField d d) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : LatticeVec d, a k eta * fourierMode k z

theorem latticeProfile_def (a : MixedCoeffField d d) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile a z eta = ∑' k : LatticeVec d, a k eta * fourierMode k z :=
  rfl

/-- The `z`- and `η`-free majorant of the `k`-th term of the lattice profile. -/
def latticeTermBound (C lam s : ℝ) (d : ℕ) (k : LatticeVec d) : ℝ :=
  fourierModeNormalization d * C * Real.exp (-(lam / 2 * latticeBracket k ^ s))

/-- The total mass of the lattice majorant — the constant of `norm_latticeProfile_le`. -/
def latticeProfileConst (C lam s : ℝ) (d : ℕ) : ℝ :=
  fourierModeNormalization d * C *
    ∑' k : LatticeVec d, Real.exp (-(lam / 2 * latticeBracket k ^ s))

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- The lattice majorant is summable — `GevreyTails`' `summable_exp_neg_mul_latticeBracket_rpow`
scaled. -/
theorem summable_latticeTermBound (h : HasMixedGevreyDecay a C lam s) :
    Summable (latticeTermBound C lam s d) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  exact (summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 h.s_pos).mul_left _

/-- Each term of the lattice profile is bounded by the majorant, uniformly in `z` **and** in `η`.
The uniformity in `η` is what `exp (-(lam/2 * ⟨η⟩^s)) ≤ 1` supplies. -/
theorem norm_latticeTerm_le (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) (k : LatticeVec d) :
    ‖a k eta * fourierMode k z‖ ≤ latticeTermBound C lam s d k := by
  have hjbr : (0 : ℝ) < jbr eta ^ s := Real.rpow_pos_of_pos (jbr_pos eta) s
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hle1 : Real.exp (-(lam / 2 * jbr eta ^ s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hsplit := h.norm_le_split k eta
  rw [norm_mul, norm_fourierMode]
  rw [latticeTermBound]
  have hstep : ‖a k eta‖ ≤ C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := by
    refine hsplit.trans ?_
    have hC := h.const_nonneg
    have : Real.exp (-(lam / 2 * latticeBracket k ^ s)) * Real.exp (-(lam / 2 * jbr eta ^ s))
        ≤ Real.exp (-(lam / 2 * latticeBracket k ^ s)) * 1 :=
      mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
    calc C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
          * Real.exp (-(lam / 2 * jbr eta ^ s)))
        ≤ C * (Real.exp (-(lam / 2 * latticeBracket k ^ s)) * 1) :=
          mul_le_mul_of_nonneg_left this hC
      _ = C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := by ring
  calc ‖a k eta‖ * fourierModeNormalization d
      ≤ (C * Real.exp (-(lam / 2 * latticeBracket k ^ s))) * fourierModeNormalization d :=
        mul_le_mul_of_nonneg_right hstep (fourierModeNormalization_nonneg d)
    _ = fourierModeNormalization d * C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := by ring

/-- The lattice series converges absolutely at every `(z, η)`. -/
theorem summable_latticeTerm (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : LatticeVec d => a k eta * fourierMode k z) :=
  Summable.of_norm_bounded h.summable_latticeTermBound (h.norm_latticeTerm_le z eta)

/-- **The lattice profile inherits the velocity-frequency decay of the coefficient field**, with a
constant that is uniform in the position `z`.

This is the single inequality that carries the whole `v`-direction of the reconstruction: the
`k`-summation costs a finite factor and leaves the `e^{-(λ/2)⟨η⟩^s}` factor untouched, precisely
because `mixedBracket` is joint. -/
theorem norm_latticeProfile_le (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖latticeProfile a z eta‖
      ≤ latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hC := h.const_nonneg
  have hsumNorm : Summable (fun k : LatticeVec d => ‖a k eta * fourierMode k z‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (h.norm_latticeTerm_le z eta)
      h.summable_latticeTermBound
  have hmaj : Summable (fun k : LatticeVec d =>
      fourierModeNormalization d * C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) *
        Real.exp (-(lam / 2 * jbr eta ^ s))) :=
    (((summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 h.s_pos)).mul_left _).mul_right _
  have hterm : ∀ k : LatticeVec d, ‖a k eta * fourierMode k z‖
      ≤ fourierModeNormalization d * C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) *
          Real.exp (-(lam / 2 * jbr eta ^ s)) := by
    intro k
    rw [norm_mul, norm_fourierMode]
    calc ‖a k eta‖ * fourierModeNormalization d
        ≤ (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s)) *
            Real.exp (-(lam / 2 * jbr eta ^ s)))) * fourierModeNormalization d :=
          mul_le_mul_of_nonneg_right (h.norm_le_split k eta) (fourierModeNormalization_nonneg d)
      _ = fourierModeNormalization d * C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) *
            Real.exp (-(lam / 2 * jbr eta ^ s)) := by ring
  calc ‖latticeProfile a z eta‖
      ≤ ∑' k : LatticeVec d, ‖a k eta * fourierMode k z‖ :=
        norm_tsum_le_tsum_norm hsumNorm
    _ ≤ ∑' k : LatticeVec d, fourierModeNormalization d * C *
          Real.exp (-(lam / 2 * latticeBracket k ^ s)) * Real.exp (-(lam / 2 * jbr eta ^ s)) :=
        hsumNorm.tsum_le_tsum hterm hmaj
    _ = latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
        rw [tsum_mul_right, tsum_mul_left, latticeProfileConst]

/-- The lattice profile is continuous in the velocity frequency, at each fixed position — the
measurability input every integrability statement below needs. -/
theorem continuous_latticeProfile_freq (h : HasMixedGevreyDecay a C lam s) (z : X d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfile a z eta) := by
  refine continuous_tsum (fun k => (h.fiber_cont k).mul continuous_const)
    h.summable_latticeTermBound (fun k eta => h.norm_latticeTerm_le z eta k)

/-- The lattice profile is continuous in the position, at each fixed velocity frequency — the
uniform-convergence half of blueprint item 3. -/
theorem continuous_latticeProfile_pos (h : HasMixedGevreyDecay a C lam s)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : X d => latticeProfile a z eta) :=
  continuous_tsum (fun k => continuous_const.mul (fourierMode_contDiff k).continuous)
    h.summable_latticeTermBound (fun k z => h.norm_latticeTerm_le z eta k)

/-- **Every velocity-polynomial moment of the lattice profile is integrable**, uniformly in the
position.  This is exactly the hypothesis family `contDiff_velocitySynthesis` consumes. -/
theorem integrable_pow_norm_mul_latticeProfile (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (n : ℕ) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      ‖eta‖ ^ n * ‖latticeProfile a z eta‖) volume := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hmajor : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d *
        (‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s)))) volume :=
    (integrable_pow_norm_mul_exp_neg_mul_jbr_rpow (d := d) hlam2 h.s_pos n).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun eta : EuclideanSpace ℝ (Fin d) => ‖eta‖ ^ n * ‖latticeProfile a z eta‖) volume :=
    ((continuous_norm.pow n).aestronglyMeasurable).mul
      ((h.continuous_latticeProfile_freq z).norm.aestronglyMeasurable)
  refine Integrable.mono' hmajor hmeas ?_
  filter_upwards with eta
  have hnn : (0 : ℝ) ≤ ‖eta‖ ^ n * ‖latticeProfile a z eta‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ‖eta‖ ^ n * ‖latticeProfile a z eta‖
      ≤ ‖eta‖ ^ n * (latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s))) :=
        mul_le_mul_of_nonneg_left (h.norm_latticeProfile_le z eta) (by positivity)
    _ = latticeProfileConst C lam s d * (‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s))) := by
        ring

/-- The lattice profile is integrable in the velocity frequency, at each fixed position. -/
theorem integrable_latticeProfile (h : HasMixedGevreyDecay a C lam s) (z : X d) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfile a z eta) volume := by
  have h0 := h.integrable_pow_norm_mul_latticeProfile z 0
  have hmeas : AEStronglyMeasurable
      (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfile a z eta) volume :=
    (h.continuous_latticeProfile_freq z).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have := h0.hasFiniteIntegral
  refine HasFiniteIntegral.congr' this ?_
  filter_upwards with eta
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, one_mul]

end HasMixedGevreyDecay

/-! ## The reconstruction -/

/-- **The double Fourier inversion of a mixed coefficient field**, blueprint item 1: the lattice
series in `k` followed by the continuous inverse transform in `η`.

Regime: every `d`, `a`, `z`, `v`.  Junk where the inputs are not summable/integrable; the
convergence is `HasMixedGevreyDecay`'s job. -/
def profileReconstruction (a : MixedCoeffField d d) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  velocitySynthesis (latticeProfile a z) v

theorem profileReconstruction_def (a : MixedCoeffField d d) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction a z v = velocitySynthesis (latticeProfile a z) v :=
  rfl

/-- **`F (t) (x) (v)`** — the blueprint's reconstruction of a time-indexed coefficient family. -/
def reconstruction (A : ℝ → MixedCoeffField d d) (t : ℝ) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  profileReconstruction (A t) x v

theorem reconstruction_def (A : ℝ → MixedCoeffField d d) (t : ℝ) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    reconstruction A t x v = profileReconstruction (A t) x v :=
  rfl

/-- The free-transport pullback of the reconstruction, evaluated at the characteristic point
`x − t·v`.  It is the object the coefficient equation's characteristic line `η = tk` (see
`Limit.bareTrace`) points at, and Stages 3–4 will need it.

**No regularity is claimed for it here, and none follows from Stage 1.**  The velocity variable
occurs in *both* slots, so even `v`-smoothness of `pullbackReconstruction a t x ·` is a joint
statement about `(z, v)` — exactly the Stage-2 content the blueprint forbids shortcutting. -/
def pullbackReconstruction (a : MixedCoeffField d d) (t : ℝ) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  profileReconstruction a (x - t • euclideanToX v) v

/-! ## Item 2 — `F(t, x, ·)` is smooth in `v` -/

/-- **Blueprint item 2.**  At each fixed position, the reconstruction is `C^∞` in the velocity.

The mechanism is Paley–Wiener run backwards: joint Gevrey decay of `a` in `(k, η)` gives Gevrey
decay of the lattice profile in `η` (`norm_latticeProfile_le`), hence integrability of
every velocity-polynomial moment, hence smoothness of the inverse transform
(`contDiff_velocitySynthesis`, i.e. Mathlib's `Real.contDiff_fourier` through the repo's `2π`
bridge).  No new estimate and no Gevrey-in-`v` carrier is involved.

The hypothesis is **discharged** at the landed `ε`-limit representative by
`EpsilonLimitSetup.contDiff_classicalReconstruction_velocity` below, which takes no decay
hypothesis at all. -/
theorem contDiff_profileReconstruction {a : MixedCoeffField d d} {C lam s : ℝ}
    (h : HasMixedGevreyDecay a C lam s) (z : X d) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞) (fun v : EuclideanSpace ℝ (Fin d) => profileReconstruction a z v) :=
  contDiff_velocitySynthesis (fun n _ => h.integrable_pow_norm_mul_latticeProfile z n)

/-- **Blueprint item 2, at `F`.**  `F(t, x, ·) ∈ C^∞(ℝ^d)` for every time and position. -/
theorem contDiff_reconstruction_velocity {A : ℝ → MixedCoeffField d d} {C lam s : ℝ} {t : ℝ}
    (h : HasMixedGevreyDecay (A t) C lam s) (x : X d) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) => reconstruction A t x v) :=
  contDiff_profileReconstruction h x

/-! ## Item 3 — `F(t, ·, v)` is continuous in `x` -/

/-- **Blueprint item 3.**  At each fixed velocity, the reconstruction is continuous in the position.

Two steps, both paid for by the *same* joint decay hypothesis:
the lattice series converges uniformly in `z` (`continuous_latticeProfile_pos`, whose majorant
`latticeTermBound` is `z`-free), and the `η`-integral is then continuous in `z` by dominated
convergence against the `z`-free bound `latticeProfileConst · e^{-(λ/2)⟨η⟩^s}`.

**This is the resolution of the blueprint's "check, don't assume" item 1**: because
`mixedBracket k η = √(1 + |k|² + ‖η‖²)` is joint, the `x`-direction needed no estimate of its
own. -/
theorem continuous_profileReconstruction_position {a : MixedCoeffField d d} {C lam s : ℝ}
    (h : HasMixedGevreyDecay a C lam s) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : X d => profileReconstruction a z v) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hbound : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s))) volume :=
    (integrable_exp_neg_mul_jbr_rpow (d := d) hlam2 h.s_pos).const_mul _
  have hint : Continuous (fun z : X d =>
      ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile a z eta * velocityMode eta v) := by
    refine continuous_of_dominated (bound := fun eta : EuclideanSpace ℝ (Fin d) =>
        latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)))
      (fun z => ((h.continuous_latticeProfile_freq z).mul
        (continuous_velocityMode_freq v)).aestronglyMeasurable)
      (fun z => ?_) hbound ?_
    · filter_upwards with eta
      rw [norm_mul, norm_velocityMode, mul_one]
      exact h.norm_latticeProfile_le z eta
    · filter_upwards with eta
      exact (h.continuous_latticeProfile_pos eta).mul continuous_const
  have hmul : Continuous (fun z : X d =>
      (velocitySynthesisNormalization d : ℂ) *
        ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile a z eta * velocityMode eta v) :=
    continuous_const.mul hint
  exact hmul

/-- **Blueprint item 3, at `F`.**  `F(t, ·, v)` is continuous on the periodic box. -/
theorem continuous_reconstruction_position {A : ℝ → MixedCoeffField d d} {C lam s : ℝ} {t : ℝ}
    (h : HasMixedGevreyDecay (A t) C lam s) (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : X d => reconstruction A t x v) :=
  continuous_profileReconstruction_position h v

/-! ## The instance at the landed `ε`-limit -/

/-- **`F` at the landed `α = 0` representative.**  The double Fourier inversion of
`EpsilonLimitSetup.limitCoeffRep`, the canonical continuous pointwise representative of the
limiting zeroth velocity moment whose pointwise equation
`GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil` is landed.

Per this project's scoping (`_formalization/r8_scoping.md`, Finding 1, confirmed exhaustively),
`limitCoeffRep t` is `F`'s own mixed Fourier transform — not the density and not a moment of `F` —
so this, and not a moment hierarchy, is what has to be inverted. -/
def EpsilonLimitSetup.classicalReconstruction {P : LDParameters d} (D : EpsilonLimitSetup P)
    (t : ℝ) (x : X d) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  reconstruction (fun s => D.limitCoeffRep s) t x v

theorem EpsilonLimitSetup.classicalReconstruction_def {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : ℝ) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalReconstruction t x v = profileReconstruction (D.limitCoeffRep t) x v :=
  rfl

/-- **The landed `ε`-limit representative belongs to the decay class.**

    ‖â₀(t, k, η)‖ ≤ gevreySupConst d P t M · e^{−λ(t)⟨k,η⟩^{P.s}} ,

with continuous fibres.  The three fields are, in order, `lam_pos`, `LDParameters.hs_lo` (which
puts `P.s` above `1/3`), `EpsilonLimitSetup.continuous_limitCoeffRep_freq` and
`EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le` — all of
`Limit/EpsilonLimit/PointwiseGevrey.lean`.

This is what makes every statement of this module unconditional at the object the packet actually
inverts, and it is what closed the deferral register entry
`MATH-R8-limitCoeffRep-pointwise-decay`.  The order is `P.s`, **not** `1`: the analytic endpoint is
not available (`LDParameters.hs`, `hsstar`), which is why the class carries the Gevrey order as a
parameter. -/
theorem EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    HasMixedGevreyDecay (D.limitCoeffRep t) (gevreySupConst d P t D.M) (lam P t) P.s where
  lam_pos := lam_pos P t
  s_pos := by have := P.hs_lo; linarith
  fiber_cont := fun k => D.continuous_limitCoeffRep_freq ht k
  norm_le := fun k eta => D.norm_limitCoeffRep_gevrey_le ht k eta

/-- **Checkpoint 1 at the `ε`-limit, velocity direction — unconditional.**  At every horizon time
and every position, the reconstruction of the landed representative is `C^∞` in `v`.

No decay hypothesis: `hasMixedGevreyDecay_limitCoeffRep` supplies it. -/
theorem EpsilonLimitSetup.contDiff_classicalReconstruction_velocity {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (x : X d) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) => D.classicalReconstruction t x v) :=
  contDiff_profileReconstruction (D.hasMixedGevreyDecay_limitCoeffRep ht) x

/-- **Checkpoint 1 at the `ε`-limit, position direction — unconditional.** -/
theorem EpsilonLimitSetup.continuous_classicalReconstruction_position {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : X d => D.classicalReconstruction t x v) :=
  continuous_profileReconstruction_position (D.hasMixedGevreyDecay_limitCoeffRep ht) v

end

end Limit

end LandauDamping
