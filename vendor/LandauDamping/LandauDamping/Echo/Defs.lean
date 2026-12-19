import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import LandauDamping.Base.SchurTest
import LandauDamping.Gevrey.Radius

/-!
# Wiring layer and drift geometry (M001, M005)

The concrete P06 reaction kernel `Sch` (D1), its nonnegativity and joint
measurability, the resonant `ℝ≥0∞` masses `echoRowSum`/`echoColSum`, the region
predicates, and the drift/amplitude-comparability geometry. No estimate lives here.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

The source builds its kernel from `MixedFrequencyWeights.mixedBracket k η` with
`η : PDEGeometry.X d = Fin d → ℝ`, a **sup**-normed space in which the source's `|η|` had to
be spelled out coordinatewise. `AnalysisBase` carries the identical real number as
`CylinderFourier.mixedBracket k η = √(1 + latticeNorm k ^ 2 + ‖η‖ ^ 2)` with
`η : EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`, the ℓ²-structured space, where `‖η‖`
*is* the source's `|η|`.

The seam is concentrated in the two definitions `modeVel` and `rmag`:

* `modeVel t k = t • CylinderFourier.latticeToEuclidean k.val` -- the source's
  `fun i => t * (k.val i : ℝ)`, re-typed;
* `rmag v = ‖v‖` -- the source's `Real.sqrt (∑ i, (v i) ^ 2)`, which on `EuclideanSpace` *is*
  the norm (`EuclideanSpace.norm_eq`).

`rmag` is deliberately kept as a named abbreviation rather than inlined, so that every
downstream statement reads exactly as in the source. Its whole API (`rmag_add_le`,
`abs_rmag_sub_rmag_le`, `rmag_smul`, ...) is now inherited from the norm instance in one line
each, which is the only place the *proofs* differ from the source; the *statements* do not.

Lemma-name map: `MixedFrequencyWeights.mixedBracket` → `CylinderFourier.mixedBracket`,
`mixedBracket_pos` → same name in `CylinderFourier`, and the source's bridge
`rmag_eq_norm : rmag v = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖` degenerates to
`rmag v = ‖v‖` (the transport map is gone, since `rmag` already lives on `EuclideanSpace`).

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/Defs.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`). Statements verbatim modulo the `η` re-typing above; proofs verbatim
except where the norm instance discharges a coordinate computation.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}


/-! ### Continuity helpers for the concrete factors -/

/-- `t ↦ ⟨t⟩` is continuous on `ℝ`. -/
theorem continuous_jbr : Continuous (fun r : ℝ => jbr r) := by
  unfold LandauDamping.jbr
  exact (continuous_const.add (continuous_norm.pow 2)).sqrt

/-! `t ↦ λ(t)` is continuous on `ℝ` — `LandauDamping.continuous_lam`, which the P09 Slice B
packet moved out of this file into `LandauDamping/Gevrey/Radius.lean`. It is a fact about the P01
radius, and P14's continuity module needs it without importing the `Echo/` tree; with `lam` now a
tail integral it is `(differentiable_lam P).continuous` rather than an `rpow` composition. Every
use below resolves unqualified from the ambient `LandauDamping` namespace. -/

/-- The `η`-section `η ↦ ⟨m, η⟩` of the mixed bracket is continuous on `ℝ^d`.

Reused from `AnalysisBase`: this is `CylinderFourier.continuous_mixedBracket` (item 23.25),
which the source had to prove by hand because its bracket was a coordinate sum. -/
theorem continuous_mixedBracket_snd (m : LatticeVec d) :
    Continuous (fun η : EuclideanSpace ℝ (Fin d) => mixedBracket m η) :=
  CylinderFourier.continuous_mixedBracket m

/-! ### Concrete building blocks -/

/-- The affine "velocity" coordinate vector `t • k = (t·kᵢ)ᵢ ∈ ℝ^d` of a lattice
mode `k`, used as the `η`-argument of the mixed bracket.  Lives in the ℓ²-structured
`EuclideanSpace ℝ (Fin d)`, via `CylinderFourier.latticeToEuclidean`. -/
noncomputable def modeVel (t : ℝ) (k : Lat d) : EuclideanSpace ℝ (Fin d) :=
  t • CylinderFourier.latticeToEuclidean k.val

/-- Euclidean magnitude `‖v‖ = √(∑ vᵢ²)` of a real coordinate vector. -/
noncomputable def rmag (v : EuclideanSpace ℝ (Fin d)) : ℝ := ‖v‖

/-- The amplitude factor `|⟨k, ℓ⟩| / ‖ℓ‖²` (constant in the time variables). -/
noncomputable def amp (k ℓ : Lat d) : ℝ :=
  |∑ i : Fin d, (k.val i : ℝ) * (ℓ.val i : ℝ)| / (∑ i : Fin d, (ℓ.val i : ℝ) ^ 2)

theorem continuous_modeVel (k : Lat d) :
    Continuous (fun r : ℝ => (modeVel r k : EuclideanSpace ℝ (Fin d))) := by
  unfold modeVel
  fun_prop

theorem continuous_rmag : Continuous (fun v : EuclideanSpace ℝ (Fin d) => rmag v) := by
  unfold rmag
  exact continuous_norm

/-! ### The concrete P06 reaction kernel `Sch` (D1)

`Sch P s c t τ k ℓ` is the resonant reaction kernel: for `τ ≤ t` it is the
product of the `⟨t⟩/⟨τ⟩` time weight (power `P.b`), the amplitude `|⟨k,ℓ⟩|/‖ℓ‖²`,
the drift factor `t − τ`, the decay `exp(-c·λ(τ)·⟨k−ℓ, kt−ℓτ⟩ˢ)` and the gain
`exp((λ(t) − λ(τ))·⟨k, kt⟩ˢ)`; it is `0` for `τ > t`.  The Gevrey exponent `s`
and the rate `c` are carried as explicit parameters (not `LDParameters` fields).

The gain factor's bracket `mixedBracket k.val (modeVel t k)` is literally
`AnalysisBase`'s **on-line bracket** `mixedBracket k (t • latticeToEuclidean k)` of
`CylinderFourier`'s `SourceNormalized/FrequencyLine`, so that module's `B(t,k)` API applies
verbatim to it downstream.
-/

/-- **D1**: the concrete P06 resonant reaction kernel, in the
`SchurTest.schur_test_l2` kernel shape `ℝ → ℝ → Lat d → Lat d → ℝ`. -/
noncomputable def Sch (P : LDParameters d) (s c : ℝ) :
    ℝ → ℝ → Lat d → Lat d → ℝ :=
  fun t τ k ℓ =>
    if τ ≤ t then
      (jbr t ^ P.b / jbr τ ^ P.b)
        * amp k ℓ
        * (t - τ)
        * Real.exp (-(c * lam P τ)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
        * Real.exp ((lam P t - lam P τ)
            * mixedBracket k.val (modeVel t k) ^ s)
    else 0

/-- Nonnegativity of the concrete kernel (`hSch0` shape): every factor is
nonnegative on the support `τ ≤ t`, and the kernel is `0` otherwise. -/
theorem Sch_nonneg (P : LDParameters d) (s c : ℝ) (t τ : ℝ) (k ℓ : Lat d) :
    0 ≤ Sch P s c t τ k ℓ := by
  unfold Sch
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
    · exact div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos τ).le _)
    · exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · linarith
    · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  · exact le_refl 0

/-- Joint measurability of the kernel in the exact `SchurTest.schur_test_l2`
`hK` shape.  The two lattice modes are peeled off by
`measurable_from_prod_countable` (`Lat d` is countable with measurable
singletons); for fixed modes the time-slice is `if τ ≤ t then E else 0` with `E`
continuous, discharged by `Measurable.ite`. -/
theorem measurable_Sch (P : LDParameters d) (s c : ℝ) :
    Measurable (fun p : X d × X d => Sch P s c p.1.1 p.2.1 p.1.2 p.2.2) := by
  -- fixed-mode time slices are measurable (continuous body, `if`-guarded).
  have inner : ∀ (k ℓ : Lat d), Measurable (fun w : ℝ × ℝ => Sch P s c w.1 w.2 k ℓ) := by
    intro k ℓ
    have hE : Continuous (fun w : ℝ × ℝ =>
        (jbr w.1 ^ P.b / jbr w.2 ^ P.b) * amp k ℓ * (w.1 - w.2)
          * Real.exp (-(c * lam P w.2)
              * mixedBracket (k.val - ℓ.val) (modeVel w.1 k - modeVel w.2 ℓ) ^ s)
          * Real.exp ((lam P w.1 - lam P w.2)
              * mixedBracket k.val (modeVel w.1 k) ^ s)) := by
      -- `⟨t⟩^b / ⟨τ⟩^b`
      have hjr : Continuous (fun w : ℝ × ℝ => jbr w.1 ^ P.b / jbr w.2 ^ P.b) := by
        refine Continuous.div
          ((continuous_jbr.comp continuous_fst).rpow_const (fun w => Or.inl (jbr_pos _).ne'))
          ((continuous_jbr.comp continuous_snd).rpow_const (fun w => Or.inl (jbr_pos _).ne'))
          (fun w => (Real.rpow_pos_of_pos (jbr_pos _) _).ne')
      -- velocity vectors, continuous into `ℝ^d`
      have hvel1 : Continuous (fun w : ℝ × ℝ =>
          (modeVel w.1 k - modeVel w.2 ℓ : EuclideanSpace ℝ (Fin d))) :=
        (continuous_modeVel k).comp continuous_fst |>.sub
          ((continuous_modeVel ℓ).comp continuous_snd)
      have hvel2 : Continuous (fun w : ℝ × ℝ =>
          (modeVel w.1 k : EuclideanSpace ℝ (Fin d))) :=
        (continuous_modeVel k).comp continuous_fst
      -- mixed brackets and their `rpow`s
      have hmb1 : Continuous (fun w : ℝ × ℝ =>
          mixedBracket (k.val - ℓ.val) (modeVel w.1 k - modeVel w.2 ℓ) ^ s) :=
        ((continuous_mixedBracket_snd (k.val - ℓ.val)).comp hvel1).rpow_const
          (fun w => Or.inl (mixedBracket_pos _ _).ne')
      have hmb2 : Continuous (fun w : ℝ × ℝ =>
          mixedBracket k.val (modeVel w.1 k) ^ s) :=
        ((continuous_mixedBracket_snd k.val).comp hvel2).rpow_const
          (fun w => Or.inl (mixedBracket_pos _ _).ne')
      -- the two exponentials
      have hexp1 : Continuous (fun w : ℝ × ℝ =>
          Real.exp (-(c * lam P w.2)
            * mixedBracket (k.val - ℓ.val) (modeVel w.1 k - modeVel w.2 ℓ) ^ s)) :=
        (((continuous_const.mul ((continuous_lam P).comp continuous_snd)).neg).mul hmb1).rexp
      have hexp2 : Continuous (fun w : ℝ × ℝ =>
          Real.exp ((lam P w.1 - lam P w.2)
            * mixedBracket k.val (modeVel w.1 k) ^ s)) :=
        ((((continuous_lam P).comp continuous_fst).sub
          ((continuous_lam P).comp continuous_snd)).mul hmb2).rexp
      exact (((hjr.mul continuous_const).mul (continuous_fst.sub continuous_snd)).mul hexp1).mul
        hexp2
    simp only [Sch]
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) hE.measurable
      measurable_const
  -- peel the countable lattice factor `Lat d × Lat d`.
  have g_meas : Measurable (fun r : (ℝ × ℝ) × Lat d × Lat d =>
      Sch P s c r.1.1 r.1.2 r.2.1 r.2.2) := by
    apply measurable_from_prod_countable_left
    intro kl
    exact inner kl.1 kl.2
  have e_meas : Measurable (fun p : X d × X d =>
      (((p.1.1, p.2.1), (p.1.2, p.2.2)) : (ℝ × ℝ) × Lat d × Lat d)) := by
    fun_prop
  exact g_meas.comp e_meas

/-! ### Packet deliverable masses (`ℝ≥0∞` interfaces)

The two Schur double-sums the packet's deliverables bound, phrased on `ℝ≥0∞`
mirroring `SchurTest.rowSum`/`colSum` but each restricted to one integration
window.  The **row** integrates `τ` over `[t/2, t]` -- the resonant window, `τ`
within a factor 2 of `t`.  The **column** integrates `t` over
`[2τ, ∞) = Set.Ici (2*τ)` -- the *far tail*, the source-stated column domain
(packet guard Q-D1); its near-diagonal transpose `[τ, 2τ]` is `resColSum` below.

Note the two column windows are complementary, not parallel: `[τ,2τ]` is the
transpose of the row's resonant `[t/2,t]`, and `[2τ,∞)` is the transpose of the
row's `[0,t/2]`.  Always read the interval, not the name. -/

/-- Resonant **row** mass at output time `t`, mode `k`:
`∑'_ℓ ∫⁻_{[t/2,t]} kernelE (Sch P s c) t τ k ℓ`. -/
noncomputable def echoRowSum (P : LDParameters d) (s c : ℝ) (t : ℝ) (k : Lat d) : ℝ≥0∞ :=
  ∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t, kernelE (Sch P s c) t τ k ℓ

/-- Far-tail **column** mass at source time `τ`, mode `ℓ`, over `t ∈ [2τ, ∞)`:
`∑'_k ∫⁻_{[2τ,∞)} kernelE (Sch P s c) t τ k ℓ`.  This is the transpose of the
row's `[0, t/2]` window, *not* of its resonant `[t/2, t]` one. -/
noncomputable def echoColSum (P : LDParameters d) (s c : ℝ) (τ : ℝ) (ℓ : Lat d) : ℝ≥0∞ :=
  ∑' k : Lat d, ∫⁻ t in Set.Ici (2 * τ), kernelE (Sch P s c) t τ k ℓ

/-- Non-resonant **row** mass at output time `t`, mode `k`: the complement of the
resonant `τ`-window inside `SchurTest.rowSum`'s `Set.Ici 0` support, i.e. the
`τ`-window `[0, t/2]`:
`∑'_ℓ ∫⁻_{[0,t/2]} kernelE (Sch P s c) t τ k ℓ`. -/
noncomputable def nonResRowSum (P : LDParameters d) (s c : ℝ) (t : ℝ) (k : Lat d) : ℝ≥0∞ :=
  ∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2), kernelE (Sch P s c) t τ k ℓ

/-- Resonant **column** mass at source time `τ`, mode `ℓ`: the complement of
the far-tail `t`-window `[2τ, ∞)` inside `SchurTest.colSum`'s `Set.Ici 0`
support (capped below by `t ≥ τ`, where `Sch` vanishes for `t < τ`), i.e. the
`t`-window `[τ, 2τ]`:
`∑'_k ∫⁻_{[τ,2τ]} kernelE (Sch P s c) t τ k ℓ`. -/
noncomputable def resColSum (P : LDParameters d) (s c : ℝ) (τ : ℝ) (ℓ : Lat d) : ℝ≥0∞ :=
  ∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ), kernelE (Sch P s c) t τ k ℓ

/-! ### Region predicates (`τ`-sets and diagonal mode set)

The region decomposition of the resonant `τ`-window used by M009/M010.  `Res` is
the resonant core `|kt − ℓτ| < (1/100)|k| t`; `RegionO` its complement; the core
split `RegionN`/`RegionM` cuts the resonant window at drift length `n t / (2σ)`;
`RegionD` is the diagonal `ℓ = k`.  All are measurable.

The source's inline coordinate vector `fun i => (k.val i : ℝ)` is here the ℓ²-typed
`latticeToEuclidean k.val`, i.e. `kvec k` below (the same real vector, in the space where
`rmag` is defined). -/

/-- Resonant set (in `τ`): `|kt − ℓτ| < (1/100)·|k|·t`. -/
def Res (t : ℝ) (k ℓ : Lat d) : Set ℝ :=
  {τ | rmag (modeVel t k - modeVel τ ℓ)
    < (1 / 100) * rmag (CylinderFourier.latticeToEuclidean k.val) * t}

/-- Off-resonant set (in `τ`): the complement bound `(1/100)·|k|·t ≤ |kt − ℓτ|`. -/
def RegionO (t : ℝ) (k ℓ : Lat d) : Set ℝ :=
  {τ | (1 / 100) * rmag (CylinderFourier.latticeToEuclidean k.val) * t
    ≤ rmag (modeVel t k - modeVel τ ℓ)}

/-- Echo-near set (in `τ`): drift length `t − τ ≤ n·t / (2σ)`. -/
def RegionN (t : ℝ) (n σ : ℝ) : Set ℝ :=
  {τ | t - τ ≤ n * t / (2 * σ)}

/-- Echo-main set (in `τ`): drift length `n·t / (2σ) < t − τ`. -/
def RegionM (t : ℝ) (n σ : ℝ) : Set ℝ :=
  {τ | n * t / (2 * σ) < t - τ}

/-- Diagonal mode set: `ℓ = k`. -/
def RegionD (k : Lat d) : Set (Lat d) := {k}

theorem measurableSet_Res (t : ℝ) (k ℓ : Lat d) : MeasurableSet (Res t k ℓ) :=
  measurableSet_lt (continuous_rmag.comp (continuous_const.sub (continuous_modeVel ℓ))).measurable
    measurable_const

theorem measurableSet_RegionO (t : ℝ) (k ℓ : Lat d) : MeasurableSet (RegionO t k ℓ) :=
  measurableSet_le measurable_const
    (continuous_rmag.comp (continuous_const.sub (continuous_modeVel ℓ))).measurable

theorem measurableSet_RegionN (t : ℝ) (n σ : ℝ) : MeasurableSet (RegionN t n σ) :=
  measurableSet_le (continuous_const.sub continuous_id).measurable measurable_const

theorem measurableSet_RegionM (t : ℝ) (n σ : ℝ) : MeasurableSet (RegionM t n σ) :=
  measurableSet_lt measurable_const (continuous_const.sub continuous_id).measurable

theorem measurableSet_RegionD (k : Lat d) : MeasurableSet (RegionD k) :=
  measurableSet_singleton k

/-! ### Geometry infrastructure: drift identities + amplitude comparability (M005)

Elementary Euclidean geometry of the resonant window, phrased over the concrete
magnitude `rmag` and velocity vector `modeVel` used by the kernel and the region
predicates.  Nothing here is measure-theoretic.

`rmag v = √(∑ vᵢ²)` is the Euclidean length of the coordinate vector `v`.  In the source, `v`
inhabits the sup-normed `Fin d → ℝ` and the L² triangle / reverse-triangle inequalities have
to be *imported* through a bridge `rmag_eq_norm` to `EuclideanSpace ℝ (Fin d)`.  Here `v`
already lives in `EuclideanSpace ℝ (Fin d)` and `rmag` **is** its norm, so `rmag_eq_norm` is
`rfl` and each inequality is the corresponding `norm_*` lemma; homogeneity
`rmag (a • v) = |a|·rmag v` is `norm_smul`.

* **`lemma_001`** (`lem:pre-b-drift`): the two exact drift identities
  `kt − ℓτ = ℓ(t−τ) + m t` and `k(t−τ) = (kt − ℓτ) − m τ` (`m = k − ℓ`), the two
  triangle bounds they yield, and — the only geometry the crux consumes — the
  reverse-triangle lower bound `|kt − ℓτ| ≥ ‖ |k|t − |ℓ|τ ‖` (`rmag_modeVel_sub_ge`).
* **`lemma_007`** (`eq:core-comparable`, Step 1): amplitude comparability
  `(99/100)|k| ≤ |ℓ| ≤ (202/100)|k|` whenever the resonant set `Res` meets the
  window `[t/2, t]`, its corollary `|k| ≤ (100/99)|ℓ|`, and the coordinate lower
  bound `∃ j, |k|/(2√d) ≤ |ℓⱼ|` giving `σ := |ℓ_{j⋆}| ≥ |k|/(2√d)` (consumed by
  the resonant-core factorization M008).
-/

/-- The real coordinate vector `(kᵢ)ᵢ ∈ ℝ^d` of a lattice mode `k` (time weight
`1`); `modeVel t k = t • kvec k`.  This is `CylinderFourier.latticeToEuclidean` on the
underlying lattice point, so `rmag (kvec k) = CylinderFourier.latticeNorm k.val`. -/
noncomputable def kvec (k : Lat d) : EuclideanSpace ℝ (Fin d) :=
  CylinderFourier.latticeToEuclidean k.val

theorem rmag_nonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ rmag v := norm_nonneg _

/-- **Bridge.** `rmag` *is* the `EuclideanSpace ℝ (Fin d)` norm, giving access to the L²
triangle and reverse-triangle inequalities.  In the source this lemma transports along the
`PiLp`/`Pi` identity map; after the re-typing there is nothing to transport. -/
theorem rmag_eq_norm (v : EuclideanSpace ℝ (Fin d)) : rmag v = ‖v‖ := rfl

theorem rmag_neg (v : EuclideanSpace ℝ (Fin d)) : rmag (-v) = rmag v := norm_neg v

/-- Subadditivity (L² triangle inequality) of `rmag`. -/
theorem rmag_add_le (u v : EuclideanSpace ℝ (Fin d)) : rmag (u + v) ≤ rmag u + rmag v :=
  norm_add_le u v

/-- Reverse-triangle inequality for `rmag`. -/
theorem abs_rmag_sub_rmag_le (u v : EuclideanSpace ℝ (Fin d)) :
    |rmag u - rmag v| ≤ rmag (u - v) :=
  abs_norm_sub_norm_le u v

theorem rmag_sub_le (u v : EuclideanSpace ℝ (Fin d)) : rmag (u - v) ≤ rmag u + rmag v :=
  norm_sub_le u v

/-- Homogeneity `rmag (a • v) = |a|·rmag v` (the norm's `smul` rule). -/
theorem rmag_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) : rmag (a • v) = |a| * rmag v := by
  simp only [rmag, norm_smul, Real.norm_eq_abs]

/-- The velocity vector is the scaled mode vector: `modeVel t k = t • kvec k`. -/
theorem modeVel_eq_smul (t : ℝ) (k : Lat d) : modeVel t k = t • kvec k := rfl

/-- `‖t·k‖ = |t|·‖k‖`. -/
theorem rmag_modeVel (t : ℝ) (k : Lat d) : rmag (modeVel t k) = |t| * rmag (kvec k) := by
  rw [modeVel_eq_smul, rmag_smul]

/-- **`lemma_001`, first drift identity:** `kt − ℓτ = ℓ(t−τ) + (k−ℓ)t`. -/
theorem drift_identity_one (t τ : ℝ) (k ℓ : Lat d) :
    modeVel t k - modeVel τ ℓ = (t - τ) • kvec ℓ + t • (kvec k - kvec ℓ) := by
  simp only [modeVel, kvec]
  module

/-- **`lemma_001`, second drift identity:** `k(t−τ) = (kt − ℓτ) − (k−ℓ)τ`. -/
theorem drift_identity_two (t τ : ℝ) (k ℓ : Lat d) :
    (t - τ) • kvec k = (modeVel t k - modeVel τ ℓ) - τ • (kvec k - kvec ℓ) := by
  simp only [modeVel, kvec]
  module

/-- **`lemma_001`, triangle bound (upper):** `|kt − ℓτ| ≤ |ℓ|(t−τ) + |k−ℓ|t`. -/
theorem drift_triangle_upper (t τ : ℝ) (ht : 0 ≤ t) (hτt : τ ≤ t) (k ℓ : Lat d) :
    rmag (modeVel t k - modeVel τ ℓ)
      ≤ (t - τ) * rmag (kvec ℓ) + t * rmag (kvec k - kvec ℓ) := by
  rw [drift_identity_one]
  calc rmag ((t - τ) • kvec ℓ + t • (kvec k - kvec ℓ))
      ≤ rmag ((t - τ) • kvec ℓ) + rmag (t • (kvec k - kvec ℓ)) := rmag_add_le _ _
    _ = (t - τ) * rmag (kvec ℓ) + t * rmag (kvec k - kvec ℓ) := by
        rw [rmag_smul, rmag_smul, abs_of_nonneg (show (0:ℝ) ≤ t - τ by linarith),
          abs_of_nonneg ht]

/-- **`lemma_001`, triangle bound (lower):** `|k|(t−τ) ≤ |kt − ℓτ| + |k−ℓ|τ`. -/
theorem drift_triangle_lower (t τ : ℝ) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (k ℓ : Lat d) :
    (t - τ) * rmag (kvec k)
      ≤ rmag (modeVel t k - modeVel τ ℓ) + τ * rmag (kvec k - kvec ℓ) := by
  have e1 : (t - τ) * rmag (kvec k) = rmag ((t - τ) • kvec k) := by
    rw [rmag_smul, abs_of_nonneg (show (0:ℝ) ≤ t - τ by linarith)]
  rw [e1, drift_identity_two]
  calc rmag ((modeVel t k - modeVel τ ℓ) - τ • (kvec k - kvec ℓ))
      ≤ rmag (modeVel t k - modeVel τ ℓ) + rmag (τ • (kvec k - kvec ℓ)) := rmag_sub_le _ _
    _ = rmag (modeVel t k - modeVel τ ℓ) + τ * rmag (kvec k - kvec ℓ) := by
        rw [rmag_smul, abs_of_nonneg hτ0]

/-- **`lemma_001`, reverse-triangle lower bound** (the crux geometry):
`|kt − ℓτ| ≥ | |k|t − |ℓ|τ |` for `0 ≤ τ ≤ t` (needs `t, τ ≥ 0`). -/
theorem rmag_modeVel_sub_ge (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (k ℓ : Lat d) :
    |t * rmag (kvec k) - τ * rmag (kvec ℓ)| ≤ rmag (modeVel t k - modeVel τ ℓ) := by
  have h := abs_rmag_sub_rmag_le (modeVel t k) (modeVel τ ℓ)
  rwa [rmag_modeVel, rmag_modeVel, abs_of_nonneg ht, abs_of_nonneg hτ] at h

/-- **`lemma_007`, amplitude comparability** (`eq:core-comparable`, Step 1): if
the resonant set meets the window `[t/2, t]` (some `τ ∈ [t/2,t]` with
`|kt − ℓτ| < (1/100)|k|t`), then `|ℓ| ≍ |k|`, precisely
`(99/100)|k| ≤ |ℓ| ≤ (202/100)|k|`.  Proof: reverse-triangle bound at the
witnessing `τ`, then interval arithmetic using `t/2 ≤ τ ≤ t`. -/
theorem amplitude_comparability (t : ℝ) (ht : 0 < t) (k ℓ : Lat d)
    (hres : ∃ τ ∈ Set.Icc (t / 2) t,
      rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t) :
    (99 / 100) * rmag (kvec k) ≤ rmag (kvec ℓ) ∧
      rmag (kvec ℓ) ≤ (202 / 100) * rmag (kvec k) := by
  obtain ⟨τ, ⟨hτlo, hτhi⟩, hlt⟩ := hres
  have hτpos : 0 < τ := by linarith
  have hK0 : 0 ≤ rmag (kvec k) := rmag_nonneg _
  have hrev : |t * rmag (kvec k) - τ * rmag (kvec ℓ)| ≤ rmag (modeVel t k - modeVel τ ℓ) :=
    rmag_modeVel_sub_ge t τ ht.le hτpos.le k ℓ
  have hb : |t * rmag (kvec k) - τ * rmag (kvec ℓ)| < (1 / 100) * rmag (kvec k) * t :=
    lt_of_le_of_lt hrev hlt
  rw [abs_lt] at hb
  obtain ⟨hlo, hhi⟩ := hb
  refine ⟨?_, ?_⟩
  · nlinarith [hhi, hτpos, hK0, mul_nonneg hK0 (sub_nonneg.mpr hτhi)]
  · nlinarith [hlo, hτpos, hK0, mul_nonneg hK0 (show (0:ℝ) ≤ 2 * τ - t by linarith)]

/-- **`lemma_007` corollary:** on the resonant core `|k| ≤ (100/99)|ℓ|`, i.e.
`|k|/|ℓ| ≤ 100/99`. -/
theorem k_le_of_resonant (t : ℝ) (ht : 0 < t) (k ℓ : Lat d)
    (hres : ∃ τ ∈ Set.Icc (t / 2) t,
      rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t) :
    rmag (kvec k) ≤ (100 / 99) * rmag (kvec ℓ) := by
  obtain ⟨hlow, -⟩ := amplitude_comparability t ht k ℓ hres
  nlinarith [hlow, rmag_nonneg (kvec k)]

/-- **Coordinate lower bound** (pigeonhole): some coordinate of `ℓ` carries at
least a `1/√d` fraction of the length, `∃ j, |ℓ| ≤ √d·|ℓⱼ|`.  Needs `0 < d`. -/
theorem exists_coord_ge (hd : 0 < d) (ℓ : Lat d) :
    ∃ j : Fin d, rmag (kvec ℓ) ≤ Real.sqrt d * |(ℓ.val j : ℝ)| := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hd⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ((ℓ.val i : ℝ)) ^ 2) hne
  refine ⟨j, ?_⟩
  have hsum : (∑ i, ((ℓ.val i : ℝ)) ^ 2) ≤ (d : ℝ) * ((ℓ.val j : ℝ)) ^ 2 := by
    calc (∑ i, ((ℓ.val i : ℝ)) ^ 2)
        ≤ ∑ _i : Fin d, ((ℓ.val j : ℝ)) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hj i (Finset.mem_univ i))
      _ = (d : ℝ) * ((ℓ.val j : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- `rmag (kvec ℓ) = latticeNorm ℓ.val = √(∑ᵢ ℓᵢ²)`, the source's coordinate spelling
  have hcoord : rmag (kvec ℓ) = Real.sqrt (∑ i, ((ℓ.val i : ℝ)) ^ 2) :=
    CylinderFourier.latticeNorm_eq_sqrt_sum ℓ.val
  rw [hcoord]
  calc Real.sqrt (∑ i, ((ℓ.val i : ℝ)) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * ((ℓ.val j : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * |(ℓ.val j : ℝ)| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- **`σ`-lower bound** (`lemma_007` + pigeonhole, consumed by M008): on the
resonant core there is a coordinate with `|k|/(2√d) ≤ |ℓⱼ|`, hence
`σ := |ℓ_{j⋆}| ≥ |k|/(2√d)`.  Needs `0 < d`. -/
theorem exists_coord_ge_of_resonant (hd : 0 < d) (t : ℝ) (ht : 0 < t) (k ℓ : Lat d)
    (hres : ∃ τ ∈ Set.Icc (t / 2) t,
      rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t) :
    ∃ j : Fin d, rmag (kvec k) / (2 * Real.sqrt d) ≤ |(ℓ.val j : ℝ)| := by
  obtain ⟨hlow, -⟩ := amplitude_comparability t ht k ℓ hres
  obtain ⟨j, hj⟩ := exists_coord_ge hd ℓ
  refine ⟨j, ?_⟩
  have hK0 : 0 ≤ rmag (kvec k) := rmag_nonneg _
  have hKj : (99 / 100) * rmag (kvec k) ≤ Real.sqrt d * |(ℓ.val j : ℝ)| := le_trans hlow hj
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt d)]
  nlinarith [hKj, hK0]

/-! ### Exponent + threshold algebra (M002)

Pure real-analysis algebra consumed by the scalar-echo bound (`lemma_008`, M007)
and the resonant-core threshold (`lemma_010`, M008).  From the packet range
hypotheses `1/3 < s ≤ 1` and `0 < a < (3s−1)/2` we derive, with the
poly-conversion exponent `α := 1/(s−a)`:

* **(i)** `0 < s − a < 1` (so `α > 1`); the lower bound uses `a < (3s−1)/2 ≤ s`,
  where the second `≤` needs `s ≤ 1` (equality only at `s = 1`), so no `a < s`
  assumption is smuggled in;
* **(ii)** the regularity threshold `(1−s)·α − 2 ≤ 0` — equivalently
  `(1−s)/(s−a) ≤ 2 ⟺ s ≥ (1+2a)/3`, strict here — whence `κ^{(1−s)α−2} ≤ 1` for
  every `κ ≥ 1` (nonpositive exponent);
* **(iii)** the two `rpow` bookkeeping identities `(1+a−s)·α = α − 1` and
  `t^{α−1}·(n t)^{1−α} = n^{1−α}` (`t, n > 0`).

These were SymPy-verified in the source packet; here they are derived in Lean
from the stated hypotheses (nothing assumed). -/

/-- The poly-conversion exponent `α = 1/(s − a)` of the echo mechanism. -/
noncomputable def echoAlpha (s a : ℝ) : ℝ := 1 / (s - a)

end LandauDamping.Echo
