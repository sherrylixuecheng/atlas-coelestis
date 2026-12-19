import LandauDamping.Limit.BareField
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding
import LandauDamping.Base.FieldTrace.FieldBound.Termwise
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule
import LandauDamping.Parameters
import LandauDamping.Base.GevreySymbol.MomentSup
import LandauDamping.Gevrey.Background.Field
import LandauDamping.Gevrey.Background.Scalar
import LandauDamping.Gevrey.Nonlinear.Estimates.Majorants
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum

/-!
# `lem:P15-field` — the constant, and the bracket split

The two hypothesis-free ingredients of the packet's central field bound: the constant `C_{N,P}`
of `eq:P15-field-concl` and the elementary inequality `eq:P15-bracket-split` its Step 1 is.

## The constant, and two corrections to the source's display

`eq:P15-field-concl` displays

    C_{N,P} := C_W·C_Sob(d)·(∑_{k≠0}⟨k⟩^{2(P−d/2−1−N+γ_W)})^{1/2} ,

but the proof's own Step 3 derives the exponent `2(N−γ_W−P+p)`. The two exponents sum to zero at
`p = d/2+1`, so **the displayed one has the wrong sign** and its sum diverges under the lemma's own
hypothesis `P ≥ N+d`. `fieldSumConst` carries the derived exponent.

The second correction is the factor `2^{γ_W/2}`. The source passes from `|Ŵ(k)| ≤ C_W|k|^{-1-γ_W}`
to `⟨k⟩^{-γ_W}` as if `|k|^{-γ_W} ≤ ⟨k⟩^{-γ_W}`, which is the wrong direction; the true comparison
on the punctured lattice is `⟨k⟩ ≤ √2·|k|`, i.e. `|k|^{-γ_W} ≤ 2^{γ_W/2}⟨k⟩^{-γ_W}`, and that
factor is carried explicitly here rather than absorbed silently.

## The moment order is a parameter

The source fixes `p := d/2+1` and then spends a paragraph on a `d = 1, N = 0` boundary case it
declines to resolve. Here the order `q` at which the velocity-moment Sobolev embedding is applied
is a **parameter**, constrained only by `d < 2q` — the embedding's own hypothesis — and the
finiteness condition is stated sharply as `d/2 < P + γ_W − N`. At `q = d/2+1` that is the source's
`P > N+d+1−γ_W`, and the boundary case disappears.

## Interval and regime

Nothing here is time-dependent or `ε`-dependent; `fieldSumConst` is a closed expression in
`(d, q, N, P, C_W, γ_W)` alone, which is the entire point of `lem:P15-field`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MultiIndex PeriodicBox PeriodicSynthesis
open scoped ContDiff ENNReal

variable {d : ℕ}

/-! ## Elementary comparisons for the lattice bracket -/

theorem latticeBracket_nonneg (k : LatticeVec d) : 0 ≤ latticeBracket k :=
  mixedBracket_nonneg k _

theorem one_le_latticeBracket (k : LatticeVec d) : 1 ≤ latticeBracket k :=
  one_le_mixedBracket k _

theorem latticeNorm_le_latticeBracket (k : LatticeVec d) : latticeNorm k ≤ latticeBracket k :=
  latticeNorm_le_mixedBracket k _

/-! ## `eq:P15-field-concl`, the constant clause -/

/-- **The constant `C_{N,P}` of `eq:P15-field-concl`**, with the exponent the source's Step 3
actually derives (module docstring) and with the explicit punctured-lattice comparison factor
`2^{γ_W/2}`:

    C_{N,P} := C_W·2^{γ_W/2}·C_sup(d,q,P)·(∑_k ⟨k⟩^{-2(P+γ_W−N)})^{1/2} .

`C_sup(d,q,P) = Csup d q 0 0 P` is the moment-to-sup constant of `lem:P11-sup` at the Gevrey-free
weight `⟨k,η⟩^P` — the Sobolev sup-embedding constant `CqCore d q` times the multi-index Leibniz
constant that differentiating that weight costs — and the lattice sum is
`latticeBracketConst d (P+γ_W−N)`. It depends on `d, q, N, P, C_W, γ_W` and on
nothing else — in particular not on `t`, `ε`, `T` or the datum. -/
noncomputable def fieldSumConst (d q N : ℕ) (Pw C_W gamma : ℝ) : ℝ :=
  C_W * 2 ^ (gamma / 2) * Csup d q 0 0 Pw * latticeBracketConst d (Pw + gamma - (N : ℝ))

theorem fieldSumConst_def (d q N : ℕ) (Pw C_W gamma : ℝ) :
    fieldSumConst d q N Pw C_W gamma
      = C_W * 2 ^ (gamma / 2) * Csup d q 0 0 Pw
          * latticeBracketConst d (Pw + gamma - (N : ℝ)) := rfl

/-- Positivity of `C_{N,P}`, under the embedding hypothesis `d < 2q` and the sharp finiteness
condition `d/2 < P + γ_W − N` that makes the defining lattice sum converge. -/
theorem fieldSumConst_pos {d q N : ℕ} (hq : d < 2 * q) {Pw C_W gamma : ℝ} (hCW : 0 < C_W)
    (hsum : (d : ℝ) / 2 < Pw + gamma - (N : ℝ)) :
    0 < fieldSumConst d q N Pw C_W gamma := by
  have h1 : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < Csup d q 0 0 Pw := Csup_pos d q hq 0 0 Pw
  have h3 : 0 < latticeBracketConst d (Pw + gamma - (N : ℝ)) :=
    latticeBracketConst_pos hsum
  rw [fieldSumConst]
  positivity

theorem fieldSumConst_nonneg {d q N : ℕ} (hq : d < 2 * q) {Pw C_W gamma : ℝ} (hCW : 0 < C_W)
    (hsum : (d : ℝ) / 2 < Pw + gamma - (N : ℝ)) :
    0 ≤ fieldSumConst d q N Pw C_W gamma :=
  (fieldSumConst_pos hq hCW hsum).le

/-! ## `eq:P15-bracket-split` -/

/-- `⟨η⟩ ≤ ⟨k,η⟩`. -/
theorem jbr_le_mixedBracket (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    jbr η ≤ mixedBracket k η := by
  rw [jbr]
  simp only [mixedBracket]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (latticeNorm k)])

/-- **`eq:P15-bracket-split`**, the anisotropic split of the joint bracket:

    ⟨k⟩^{2(P−p)}·⟨η⟩^{2p} ≤ ⟨k,η⟩^{2P}     for 0 ≤ p ≤ P. -/
theorem mode_bracket_split {p Pw : ℝ} (hp : 0 ≤ p) (hpP : p ≤ Pw) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ (2 * (Pw - p)) * jbr η ^ (2 * p) ≤ mixedBracket k η ^ (2 * Pw) := by
  have hlb : (0 : ℝ) ≤ latticeBracket k := latticeBracket_nonneg k
  have hjb : (0 : ℝ) ≤ jbr η := (jbr_pos η).le
  have hmb : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have h1 : latticeBracket k ^ (2 * (Pw - p)) ≤ mixedBracket k η ^ (2 * (Pw - p)) :=
    Real.rpow_le_rpow hlb (Background.latticeBracket_le_mixedBracket k η) (by linarith)
  have h2 : jbr η ^ (2 * p) ≤ mixedBracket k η ^ (2 * p) :=
    Real.rpow_le_rpow hjb (jbr_le_mixedBracket k η) (by linarith)
  calc latticeBracket k ^ (2 * (Pw - p)) * jbr η ^ (2 * p)
      ≤ mixedBracket k η ^ (2 * (Pw - p)) * mixedBracket k η ^ (2 * p) := by
        refine mul_le_mul h1 h2 (Real.rpow_nonneg hjb _) (Real.rpow_nonneg hmb.le _)
    _ = mixedBracket k η ^ (2 * Pw) := by
        rw [← Real.rpow_add hmb]; ring_nf

/-- `|k|^{-γ} ≤ 2^{γ/2}·⟨k⟩^{-γ}` for `k ≠ 0` and `γ ≥ 0`. -/
theorem latticeNorm_rpow_neg_le {k : LatticeVec d} (hk : k ≠ 0) {gamma : ℝ}
    (hg : 0 ≤ gamma) :
    latticeNorm k ^ (-gamma) ≤ 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma) := by
  have h1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hlb : (0 : ℝ) < latticeBracket k := lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hkey : latticeBracket k ≤ Real.sqrt 2 * latticeNorm k :=
    Background.latticeBracket_le_sqrt_two_mul_latticeNorm hk
  have h2 : latticeBracket k ^ gamma ≤ (Real.sqrt 2) ^ gamma * latticeNorm k ^ gamma := by
    calc latticeBracket k ^ gamma ≤ (Real.sqrt 2 * latticeNorm k) ^ gamma :=
          Real.rpow_le_rpow hlb.le hkey hg
      _ = (Real.sqrt 2) ^ gamma * latticeNorm k ^ gamma :=
          Real.mul_rpow (Real.sqrt_nonneg 2) (by linarith)
  have hsq : (Real.sqrt 2 : ℝ) ^ gamma = 2 ^ (gamma / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hsq] at h2
  have hlnpos : (0 : ℝ) < latticeNorm k := by linarith
  rw [Real.rpow_neg hlnpos.le, Real.rpow_neg hlb.le, ← one_div, ← one_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hlnpos _)]
  rw [mul_comm ((2 : ℝ) ^ (gamma / 2)) (1 / latticeBracket k ^ gamma), mul_assoc,
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (Real.rpow_pos_of_pos hlb _)]
  rw [one_mul]
  exact h2

/-! ## `lem:P15-field` Step 4 — from a mode-sum bound to `W^{N,∞}_{z,v}`

The regularizer-free replacement for `field_WNinf_bound`. The hypothesis is the mode sum
`∑'_k ⟨k⟩^N‖Ê(k)_j‖ ≤ K` — nothing else about the datum — and the conclusion carries the constant
`(1+t)^N·(2π)^{-d/2}·K`, in which **no `ε` and no `T` appear**. That is the whole point of
`lem:P15-field` and what `lem:P00-field-bound`'s `C_{ε,N,T}` fails to give.
-/

/-- `(1+x)^N ≤ 2^N(1 + x^N)` for `x ≥ 0` — the crude splitting that turns polynomial summability
against `|k|^m` into summability against `⟨k⟩^N`. -/
theorem one_add_pow_le_two_pow_mul (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ N ≤ 2 ^ N * (1 + x ^ N) := by
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hxN : (0 : ℝ) ≤ x ^ N := pow_nonneg hx N
  rcases le_total x 1 with h | h
  · have hle : (1 + x) ^ N ≤ (2 : ℝ) ^ N := by
      refine pow_le_pow_left₀ (by linarith) (by linarith) N
    nlinarith
  · have hle : (1 + x) ^ N ≤ (2 * x) ^ N := by
      refine pow_le_pow_left₀ (by linarith) (by linarith) N
    rw [mul_pow] at hle
    nlinarith

/-- `⟨k⟩ ≤ 1 + |k|`. -/
theorem latticeBracket_le_one_add_latticeNorm (k : LatticeVec d) :
    latticeBracket k ≤ 1 + latticeNorm k := by
  have h0 : (0 : ℝ) ≤ latticeNorm k := latticeNorm_nonneg k
  rw [latticeBracket_eq_sqrt]
  rw [show (1 : ℝ) + latticeNorm k = Real.sqrt ((1 + latticeNorm k) ^ 2) from
    (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Polynomial summability against `|k|^m` at every order implies summability against `⟨k⟩^N`. -/
theorem summable_latticeBracket_rpow_mul {N : ℕ} {c : LatticeVec d → ℂ}
    (hS : ∀ m : ℕ, Summable (fun k : LatticeVec d => ‖c k‖ * latticeNorm k ^ m)) :
    Summable (fun k : LatticeVec d => latticeBracket k ^ (N : ℝ) * ‖c k‖) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (((hS 0).add (hS N)).mul_left ((2 : ℝ) ^ N))
  · have : (0 : ℝ) ≤ latticeBracket k ^ (N : ℝ) :=
      Real.rpow_nonneg (latticeBracket_nonneg k) _
    positivity
  · have h0 : (0 : ℝ) ≤ latticeNorm k := latticeNorm_nonneg k
    have hnat : latticeBracket k ^ (N : ℝ) = latticeBracket k ^ N :=
      Real.rpow_natCast _ N
    have hb : latticeBracket k ^ N ≤ 2 ^ N * (1 + latticeNorm k ^ N) :=
      le_trans (pow_le_pow_left₀ (latticeBracket_nonneg k)
        (latticeBracket_le_one_add_latticeNorm k) N) (one_add_pow_le_two_pow_mul N h0)
    rw [hnat]
    calc latticeBracket k ^ N * ‖c k‖
        ≤ (2 ^ N * (1 + latticeNorm k ^ N)) * ‖c k‖ := by
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = 2 ^ N * (‖c k‖ * latticeNorm k ^ 0 + ‖c k‖ * latticeNorm k ^ N) := by
          rw [pow_zero]; ring

/-- The scalar half of Step 4: every coordinate derivative of order `≤ N` of a lattice Fourier
series is bounded, uniformly in `x`, by `(2π)^{-d/2}` times the `⟨k⟩^N`-weighted mode sum. -/
theorem norm_iteratedCoordDerivX_inverseFourierSeries_le {N : ℕ} {c : LatticeVec d → ℂ} {K : ℝ}
    (hS : ∀ m : ℕ, Summable (fun k : LatticeVec d => ‖c k‖ * latticeNorm k ^ m))
    (hK : ∑' k : LatticeVec d, latticeBracket k ^ (N : ℝ) * ‖c k‖ ≤ K)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ N) (x : X d) :
    ‖iteratedCoordDerivX β (fun x : X d => inverseFourierSeries c x) x‖
      ≤ fourierModeNormalization d * K := by
  have hsummK : Summable (fun k : LatticeVec d => latticeBracket k ^ (N : ℝ) * ‖c k‖) :=
    summable_latticeBracket_rpow_mul hS
  have hterm : ∀ k : LatticeVec d,
      ‖c k • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
        ≤ fourierModeNormalization d * (latticeBracket k ^ (N : ℝ) * ‖c k‖) := by
    intro k
    have h0 : (0 : ℝ) ≤ latticeNorm k := latticeNorm_nonneg k
    have hlb : latticeNorm k ≤ latticeBracket k := latticeNorm_le_latticeBracket k
    have hone : (1 : ℝ) ≤ latticeBracket k := one_le_latticeBracket k
    have hpow : latticeNorm k ^ (∑ i, β i) ≤ latticeBracket k ^ (N : ℝ) := by
      calc latticeNorm k ^ (∑ i, β i) ≤ latticeBracket k ^ (∑ i, β i) :=
            pow_le_pow_left₀ h0 hlb _
        _ = latticeBracket k ^ ((∑ i, β i : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ latticeBracket k ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hone (by exact_mod_cast hβ)
    rw [norm_smul]
    calc ‖c k‖ * ‖iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
        ≤ ‖c k‖ * (fourierModeNormalization d * latticeNorm k ^ (∑ i, β i)) :=
          mul_le_mul_of_nonneg_left (norm_iteratedCoordDerivX_fourierMode_le β k x)
            (norm_nonneg _)
      _ ≤ ‖c k‖ * (fourierModeNormalization d * latticeBracket k ^ (N : ℝ)) := by
          have := fourierModeNormalization_nonneg d
          gcongr
      _ = fourierModeNormalization d * (latticeBracket k ^ (N : ℝ) * ‖c k‖) := by ring
  have hnormsumm : Summable (fun k : LatticeVec d =>
      ‖c k • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm
      (hsummK.mul_left (fourierModeNormalization d))
  rw [iteratedCoordDerivX_inverseFourierSeries_eq_tsum hS β x]
  calc ‖∑' k : LatticeVec d, c k • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
      ≤ ∑' k : LatticeVec d,
          ‖c k • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖ :=
        norm_tsum_le_tsum_norm hnormsumm
    _ ≤ ∑' k : LatticeVec d,
          fourierModeNormalization d * (latticeBracket k ^ (N : ℝ) * ‖c k‖) :=
        Summable.tsum_le_tsum hterm hnormsumm (hsummK.mul_left _)
    _ = fourierModeNormalization d * ∑' k : LatticeVec d,
          latticeBracket k ^ (N : ℝ) * ‖c k‖ := tsum_mul_left
    _ ≤ fourierModeNormalization d * K :=
        mul_le_mul_of_nonneg_left hK (fourierModeNormalization_nonneg d)

/-- **`lem:P15-field` Step 4, `eq:P15-field-concl`.**

    ‖𝓕[b](t)‖_{W^{N,∞}_{z,v}} ≤ (1+t)^N · (2π)^{-d/2} · K ,

for any mode-sum bound `K` on `∑'_k ⟨k⟩^N‖Ê[b](t,k)_j‖`. The `(1+t)^N` is the chain-rule factor
`t^{|β_v|}` of the free-transport pullback; it is uniform in `ε` and in the horizon `T`. -/
theorem phaseSupSobolevNorm_barePullbackField_le {N : ℕ} {W : LatticeVec d → ℂ}
    {b : MixedCoeffField d d} {t K : ℝ} (ht : 0 ≤ t) (hK0 : 0 ≤ K)
    (hS : ∀ (j : Fin d) (m : ℕ),
      Summable (fun k : LatticeVec d => ‖bareFieldCoeff W b t k j‖ * latticeNorm k ^ m))
    (hK : ∀ j : Fin d, ∑' k : LatticeVec d,
      latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖ ≤ K) :
    phaseSupSobolevNorm N (barePullbackField W b t)
      ≤ ENNReal.ofReal ((1 + t) ^ N * (fourierModeNormalization d * K)) := by
  have hcd : ContDiff ℝ ∞ (bareField W b t) :=
    contDiff_pi.mpr fun j => contDiff_inverseFourierSeries (hS j) ⊤
  have hbound0 : (0 : ℝ) ≤ (1 + t) ^ N * (fourierModeNormalization d * K) := by
    have h1 : (0 : ℝ) ≤ (1 + t) ^ N := pow_nonneg (by linarith) N
    have h2 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
    positivity
  -- the scalar bound, uniform in `x` and `j`, at every order `≤ N`
  have hscalar : ∀ (γ : Fin d → ℕ), (∑ i, γ i) ≤ N → ∀ (x : X d) (j : Fin d),
      ‖iteratedCoordDerivX γ (fun x : X d => bareField W b t x j) x‖
        ≤ fourierModeNormalization d * K := fun γ hγ x j =>
    norm_iteratedCoordDerivX_inverseFourierSeries_le (hS j) (hK j) hγ x
  -- lift to the vector field through the `Pi` sup-norm
  have hvec : ∀ (γ : Fin d → ℕ), (∑ i, γ i) ≤ N → ∀ (x : X d),
      ‖iteratedCoordDerivX γ (bareField W b t) x‖ ≤ fourierModeNormalization d * K := by
    intro γ hγ x
    have hK0' : (0 : ℝ) ≤ fourierModeNormalization d * K :=
      mul_nonneg (fourierModeNormalization_nonneg d) hK0
    rw [pi_norm_le_iff_of_nonneg hK0']
    intro j
    have h := iteratedCoordDerivX_clm (ContinuousLinearMap.proj j) hcd γ x
    simp only [ContinuousLinearMap.proj_apply] at h
    rw [← h]
    exact hscalar γ hγ x j
  rw [phaseSupSobolevNorm_def]
  refine iSup_le fun α => iSup_le fun β => iSup_le fun hαβ =>
    iSup_le fun z => iSup_le fun v => ?_
  have hpt : iteratedPhaseDeriv α β (barePullbackField W b t) z v
      = t ^ (∑ i, β i) • iteratedCoordDerivX (α + β) (bareField W b t) (z + t • v) :=
    pullback_iteratedPhaseDeriv α β hcd t z v
  have hsum : (∑ i, (α + β) i) ≤ N := by
    have heq : (∑ i, (α + β) i) = (∑ i, α i) + ∑ i, β i := by
      simp [Pi.add_apply, Finset.sum_add_distrib]
    rw [heq]; exact hαβ
  have hbsum : (∑ i, β i) ≤ N := le_trans (Nat.le_add_left _ _) hαβ
  have htpow : t ^ (∑ i, β i) ≤ (1 + t) ^ N := by
    calc t ^ (∑ i, β i) ≤ (1 + t) ^ (∑ i, β i) := pow_le_pow_left₀ ht (by linarith) _
      _ ≤ (1 + t) ^ N := pow_le_pow_right₀ (by linarith) hbsum
  have hphase : ‖iteratedPhaseDeriv α β (barePullbackField W b t) z v‖
      ≤ (1 + t) ^ N * (fourierModeNormalization d * K) := by
    rw [hpt]
    calc ‖t ^ (∑ i, β i) • iteratedCoordDerivX (α + β) (bareField W b t) (z + t • v)‖
        ≤ ‖t ^ (∑ i, β i)‖ * ‖iteratedCoordDerivX (α + β) (bareField W b t) (z + t • v)‖ :=
          norm_smul_le _ _
      _ = t ^ (∑ i, β i)
            * ‖iteratedCoordDerivX (α + β) (bareField W b t) (z + t • v)‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht _)]
      _ ≤ (1 + t) ^ N * (fourierModeNormalization d * K) :=
          mul_le_mul htpow (hvec _ hsum _) (norm_nonneg _) (pow_nonneg (by linarith) N)
  rw [← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hphase

end Limit

end LandauDamping
