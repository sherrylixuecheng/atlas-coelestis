-- YangMillsTarget snapshot of `decouple/StrongSpec.lean` (working repository); text identical to the source except this line and the import lines.
import ChallengeSpec
import YangMillsTarget.Ingredients

/-! # A strengthened public statement: every phase is a reconstructed Wightman theory

`YangMills.JointExistence` (ChallengeSpec.lean) reconstructs a Wightman theory only from the selected phase
(`Hierarchy.Reconstructed`: `axioms`, `analytic`, `root`, `boundary`). The other phases are constrained only by
smoothness, symmetry, continuity in the character and the OPE, so a phase that is not a quantum field theory (for
example `2N - S`, Decouple.lean `surgery`) is allowed, and the lattice need not determine the selected theory.

`StrongExistence` adds one clause: for EVERY character `i`, the correlations of phase `i` are the Euclidean
restriction of a Wightman theory on the same field labels (`T.labels`, read through the same `T.toLabel`), with
the same three links the selected phase has (analytic continuation into the ordered tube, its value at imaginary
times, its boundary values equal to the theory's vacuum expectations). Each phase may have its own Hilbert space.

Written against the public types only (YangMillsTarget.Wightman, YangMillsTarget.WilsonLattice, YangMillsTarget.Ingredients, ChallengeSpec) and Mathlib, so it can be read
without the YM library. Everything else is `JointExistence` unchanged. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology ContDiff

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Phase `i` of `T` is the Euclidean restriction of a Wightman theory on `T`'s field labels. -/
def PhaseReconstructed (i : T.Character) : Prop :=
  ∃ (H : HilbertSpace) (theory : WightmanTheory H T.labels)
    (continuation : {n : ℕ} → (Fin n → T.Tag) → (Fin n → ℂ) → (Fin n → Space) → ℂ),
    theory.Axioms ∧
    (∀ {n : ℕ} (v : Fin n → T.Tag) (space : OPESpacePoints n),
      DifferentiableOn ℂ (fun z => continuation v z space) (orderedTube n)) ∧
    (∀ {n : ℕ} (v : Fin n → T.Tag) (x : Points n), StrictMono (fun k => time (x k)) →
      continuation v (imaginaryTimes x) (spatialPoints x) = T.correlation (some i) v x) ∧
    (∀ {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → TestFunction,
      Tendsto (fun r => ∫ x : Points n, continuation v (complexShift r height x) (spatialPoints x) *
          tensorTest tests x) (𝓝[>] 0)
        (𝓝 (theory.fields.vacuumExpectation (fun k => T.toLabel (v k).1 (v k).2) tests)))

end Hierarchy

/-- `JointExistence` with every phase reconstructed, not only the selected one. -/
def StrongExistence : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∀ i : T.Character, T.PhaseReconstructed i

/-- The strengthened statement implies the original one. -/
theorem StrongExistence.joint (h : StrongExistence) : JointExistence := by
  intro g hg
  obtain ⟨C, reg, all⟩ := h g hg
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, _⟩ := all p hp
  exact ⟨q, hq, T, props⟩

/-! ## Rung 2: the coupling runs with the one-loop Yang–Mills coefficient

`WilsonRegularity.running` accepts any positive slope of `β / log(1/a)`. Asymptotic freedom fixes it. With the
Wilson energy `Σ (1 - Re tr U_P / (n+1))` of YangMillsTarget/WilsonLattice.lean, one loop gives `β ≈ (11 C_A / (24 π²)) log(1/a)`,
where `C_A` is the adjoint Casimir for the trace form `⟨X, Y⟩ = -Re tr(XY) / (n+1)` (for SU(N): `C_A = 2N²`, so the
slope is `11 N² / (12 π²)`, the standard `β = 2N/g²` with `1/g² ≈ (11 N / (24 π²)) log(1/a)`). -/

/-- The coupling runs with the one-loop slope `11 C_A / (24 π²)`, `C_A` computed in some orthonormal frame. -/
def OneLoopRunning {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∃ F : g.OrthonormalFrame, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in Filter.atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - 11 * F.casimir / (24 * Real.pi ^ 2)| < ε

/-- Rung 2: rung 1 with the one-loop running coupling. -/
def StrongExistence2 : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∀ i : T.Character, T.PhaseReconstructed i

theorem StrongExistence2.strong (h : StrongExistence2) : StrongExistence := by
  intro g hg
  obtain ⟨C, reg, _, all⟩ := h g hg
  exact ⟨C, reg, all⟩

/-! ## Rung 3: the trace field is the lattice action density

The trace test (`Hierarchy.TraceTest`) is about the field `T.centeredTrace`, but nothing says which lattice
quantity it comes from: the insertions may even ignore the gauge field (Decouple.lean `constant_regular`).
Classically the stress trace of Yang–Mills is proportional to the action density, so rung 3 asks that some token
projecting to `⟨4, T.centeredTrace⟩` be the plaquette action density at its site, renormalized by a nonzero scale
`Z N` and an offset `c N p`. Two versions:

* **3b (in the limit)**: replacing that token's insertion by `Z N * actionDensity + c N p` leaves every continuum
  limit unchanged. The construction may use any lattice discretization (an RG-improved readout, say) as long as it
  converges to the same field.
* **3a (exactly)**: the token's insertion IS `Z N * actionDensity + c N p` at every spacing and volume.

3a implies 3b (`StrongExistence3a.of3b` below). Both include rung 2. -/

/-- The plaquette action density at a site: the summand of `wilsonEnergy` for the six planes at `x`. -/
def actionDensity {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l) : ℝ :=
  ∑ d : Directions, (1 - ((plaquette U x d.val.1 d.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))

namespace WilsonFamily
variable {g : GaugeGroup}
open Classical in
/-- `C` with the insertion of one token replaced. -/
def withInsertion (C : WilsonFamily g) (τ : C.Token)
    (f : (N p : ℕ) → Site (C.period p * C.denominator N) → Configuration g (C.period p * C.denominator N) → ℂ) :
    WilsonFamily g :=
  { C with insertion := fun N p v x U => if v = τ then f N p x U else C.insertion N p v x U }
end WilsonFamily

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The renormalized action density as an insertion. -/
def renormalizedDensity (Z : ℕ → ℂ) (c : ℕ → ℕ → ℂ) :
    (N p : ℕ) → Site (C.period p * C.denominator N) → Configuration g (C.period p * C.denominator N) → ℂ :=
  fun N p x U => Z N * (actionDensity U x : ℂ) + c N p

/-- 3a: some token of the trace field has exactly the renormalized action density as its insertion. -/
def TraceIsActionDensity : Prop :=
  ∃ τ : C.Token, T.project τ = ⟨4, T.centeredTrace⟩ ∧ ∃ (Z : ℕ → ℂ) (c : ℕ → ℕ → ℂ), (∀ N, Z N ≠ 0) ∧
    ∀ N p x U, C.insertion N p τ x U = renormalizedDensity (C := C) Z c N p x U

/-- 3b: replacing some trace token's insertion by the renormalized action density keeps the continuum limits. -/
def TraceLimitIsActionDensity (order : ℕ → ℕ) : Prop :=
  ∃ τ : C.Token, T.project τ = ⟨4, T.centeredTrace⟩ ∧ ∃ (Z : ℕ → ℂ) (c : ℕ → ℕ → ℂ), (∀ N, Z N ≠ 0) ∧
    (C.withInsertion τ (renormalizedDensity (C := C) Z c)).Converges order
      (fun v => T.correlation none (T.project ∘ v))

end Hierarchy

/-- Rung 3b: rung 2, and the trace field's continuum limit is that of the renormalized action density. -/
def StrongExistence3b : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceLimitIsActionDensity (p ∘ q)

/-- Rung 3a: rung 2, and the trace field's insertion is exactly the renormalized action density. -/
def StrongExistence3a : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceIsActionDensity

theorem StrongExistence3b.two (h : StrongExistence3b) : StrongExistence2 := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, phases, _⟩ := all p hp
  exact ⟨q, hq, T, props, phases⟩

/-- If a token's insertion already is the replacement, replacing it keeps every continuum limit. -/
theorem WilsonFamily.converges_withInsertion_self {g : GaugeGroup} (C : WilsonFamily g) (τ : C.Token)
    (f : (N p : ℕ) → Site (C.period p * C.denominator N) → Configuration g (C.period p * C.denominator N) → ℂ)
    (h : ∀ N p x U, C.insertion N p τ x U = f N p x U) (order : ℕ → ℕ)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) (hc : C.Converges order u) :
    (C.withInsertion τ f).Converges order u := by
  classical
  intro n v t
  obtain ⟨h1, row, h2, h3⟩ := hc n v t
  refine ⟨h1, row, fun p hp => ?_, h3⟩
  have e : ∀ N, (C.withInsertion τ f).smear N p v t = C.smear N p v t := by
    intro N
    simp only [WilsonFamily.smear, WilsonFamily.finiteMoment, WilsonFamily.withInsertion]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hv
    · rw [hv, h]
    · rfl
  simp only [e]
  exact h2 p hp

theorem StrongExistence3a.of3b (h : StrongExistence3a) : StrongExistence3b := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, phases, τ, hτ, Z, c, hZ, hins⟩ := all p hp
  exact ⟨q, hq, T, props, phases, τ, hτ, Z, c, hZ,
    WilsonFamily.converges_withInsertion_self C τ _ hins _ _ props.wilson⟩

/-! ## Rung 4: the selected theory is not Gaussian in its trace field

A generalized free field (Gaussian, with a continuous mass spectrum) passes the trace test (Decouple.lean,
finding 3), and every Gaussian field has vanishing connected correlations beyond the second. Rung 4 asks for a
nonzero connected (cumulant) four-point Euclidean function of the trace field in the selected phase, at some four
distinct points. The full fourth cumulant is used, so no assumption on the one-point function is needed.

What this does and does not exclude: it excludes a trace field that is itself Gaussian (the trace = a generalized
free field). It does NOT exclude a trace that is a Wick polynomial of generalized free fields (e.g. `:φ²:`), whose
cumulants are nonzero; excluding the whole class generated by free fields needs a stronger statement (for example,
no representation of the trace's correlations by ring diagrams of Gaussian two-point functions), not written yet.
Rung 4 builds on 3b, the version of rung 3 the construction can plausibly meet. -/

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The selected-phase Euclidean correlation of the trace field at the listed points. -/
def traceAt {n : ℕ} (y : Fin n → Spacetime) : ℂ :=
  T.correlation (some T.selected) (fun _ : Fin n => ⟨4, T.centeredTrace⟩) (WithLp.toLp 2 y)

/-- The fourth cumulant (connected four-point function) of the trace field at `y 0, …, y 3`. -/
def traceCumulant4 (y : Fin 4 → Spacetime) : ℂ :=
  let s1 := fun i => T.traceAt ![y i]
  let s2 := fun i j => T.traceAt ![y i, y j]
  let s3 := fun i j k => T.traceAt ![y i, y j, y k]
  T.traceAt ![y 0, y 1, y 2, y 3]
    - (s1 0 * s3 1 2 3 + s1 1 * s3 0 2 3 + s1 2 * s3 0 1 3 + s1 3 * s3 0 1 2)
    - (s2 0 1 * s2 2 3 + s2 0 2 * s2 1 3 + s2 0 3 * s2 1 2)
    + 2 * (s1 0 * s1 1 * s2 2 3 + s1 0 * s1 2 * s2 1 3 + s1 0 * s1 3 * s2 1 2
          + s1 1 * s1 2 * s2 0 3 + s1 1 * s1 3 * s2 0 2 + s1 2 * s1 3 * s2 0 1)
    - 6 * (s1 0 * s1 1 * s1 2 * s1 3)

/-- The trace field is not Gaussian in the selected phase. -/
def TraceInteracting : Prop :=
  ∃ y : Fin 4 → Spacetime, Function.Injective y ∧ T.traceCumulant4 y ≠ 0

end Hierarchy

/-- Rung 4: rung 3b, and the trace field has a nonzero connected four-point function. -/
def StrongExistence4 : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceLimitIsActionDensity (p ∘ q) ∧ T.TraceInteracting

theorem StrongExistence4.three (h : StrongExistence4) : StrongExistence3b := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, phases, tr, _⟩ := all p hp
  exact ⟨q, hq, T, props, phases, tr⟩

/-! ## Rung 3c: the trace field is the trace of a Ward-identity stress tensor

An alternative to rung 3 (3a, 3b), suggested by how the audited construction defines its trace: there, the trace
is `∑ i, J i i` (centred) for a stress tensor `J` characterized by Ward identities, not by a lattice formula.
Rung 3c says, in public terms, that the selected phase has a symmetric tensor field `Tᵢⱼ` (grade 4) obeying the
translation Ward identity, normalized up to a sign `σ = ±1`:

  `Σᵢ ∫ ∂ᵢχ(y) ⟨Tᵢⱼ(y) B(x₀) q(xs)⟩ dy = σ · ∂/∂x₀ʲ ⟨B(x₀) q(xs)⟩`

for every smooth compactly supported cutoff `χ` equal to `1` near `x₀` and `0` near every `xs k` (integrating
`∂ᵢ⟨Tᵢⱼ(y) …⟩ = -Σ_k δ(y - x_k) ∂ⱼ^{x_k} ⟨…⟩` against `χ`). This fixes `T`'s normalization: the field that generates
translations. The integrand vanishes near every insertion point, where `∂χ = 0`, and the correlations are smooth
elsewhere, so there is no junk value in the integral. And `T.centeredTrace` is `Σᵢ Tᵢᵢ` minus its vacuum value,
as correlations: `⟨Θ(x₀) q⟩ = Σᵢ ⟨Tᵢᵢ(x₀) q⟩ - Σᵢ ⟨Tᵢᵢ(x₀)⟩ ⟨q⟩`.

The rotation Ward identity is not included: stating it needs the spin of each field, which the public types do
not carry. Rung 3c sits beside 3a/3b on top of rung 2. -/

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The selected-phase correlation of a word read at a list of points. -/
def sel {n : ℕ} (a : Fin n → T.Tag) (x : Fin n → Spacetime) : ℂ :=
  T.correlation (some T.selected) a (WithLp.toLp 2 x)

/-- `Tᵢⱼ` obeys the translation Ward identity in the selected phase, with sign `σ`. -/
def WardTranslation (Tij : Axis → Axis → T.Field 4) (σ : ℝ) : Prop :=
  ∀ (n : ℕ) (B : T.Tag) (q : Fin n → T.Tag) (x₀ : Spacetime) (xs : Fin n → Spacetime) (j : Axis)
    (χ : Spacetime → ℝ),
    Function.Injective (Fin.cons x₀ xs : Fin (n+1) → Spacetime) → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ y in 𝓝 x₀, χ y = 1) → (∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0) →
    ∑ i, ∫ y, ((fderiv ℝ χ y (EuclideanSpace.single i 1) : ℝ) : ℂ) *
        T.sel (Fin.cons ⟨4, Tij i j⟩ (Fin.cons B q)) (Fin.cons y (Fin.cons x₀ xs))
      = (σ : ℂ) * fderiv ℝ (fun z => T.sel (Fin.cons B q) (Fin.cons z xs)) x₀ (EuclideanSpace.single j 1)

/-- The Ward identity's cutoffs exist for any point `x₀` away from finitely many others (a smooth bump), so its
hypothesis is never vacuous. -/
theorem window_exists {n : ℕ} (x₀ : Spacetime) (xs : Fin n → Spacetime) (h : ∀ k, xs k ≠ x₀) :
    ∃ χ : Spacetime → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ᶠ y in 𝓝 x₀, χ y = 1) ∧
      ∀ k, ∀ᶠ y in 𝓝 (xs k), χ y = 0 := by
  have hd : ∀ k, 0 < dist x₀ (xs k) := fun k => dist_pos.mpr (h k).symm
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, δ < dist x₀ (xs k) :=
    Filter.eventually_all.2 fun k => (eventually_lt_nhds (hd k)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ0 : (0:ℝ) < δ := hδ0
  let f : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun k => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds x₀ (show (0:ℝ) < δ / 4 by positivity)] with y hy
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  · filter_upwards [Metric.ball_mem_nhds (xs k) (show (0:ℝ) < δ / 2 by positivity)] with y hy
    apply f.zero_of_le_dist
    have h1 := hδ k
    have h2 : dist y (xs k) < δ / 2 := hy
    have h3 := dist_triangle x₀ y (xs k)
    have h4 : dist x₀ y = dist y x₀ := dist_comm _ _
    change δ / 2 ≤ dist y x₀
    linarith

/-- 3c: the trace field is the centred trace of a symmetric Ward-identity stress tensor. -/
def TraceIsWardTrace : Prop :=
  ∃ (Tij : Axis → Axis → T.Field 4) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ i j, Tij i j = Tij j i) ∧
    T.WardTranslation Tij σ ∧
    ∀ (n : ℕ) (q : Fin n → T.Tag) (x₀ : Spacetime) (xs : Fin n → Spacetime),
      Function.Injective (Fin.cons x₀ xs : Fin (n+1) → Spacetime) →
      T.sel (Fin.cons ⟨4, T.centeredTrace⟩ q) (Fin.cons x₀ xs) =
        ∑ i, T.sel (Fin.cons ⟨4, Tij i i⟩ q) (Fin.cons x₀ xs) -
          (∑ i, T.sel (fun _ : Fin 1 => (⟨4, Tij i i⟩ : T.Tag)) (fun _ => x₀)) * T.sel q xs

end Hierarchy

/-- Rung 3c: rung 2, and the trace field is the trace of a Ward-identity stress tensor. -/
def StrongExistence3c : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceIsWardTrace

theorem StrongExistence3c.two (h : StrongExistence3c) : StrongExistence2 := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, phases, _⟩ := all p hp
  exact ⟨q, hq, T, props, phases⟩

/-! ## Rung 3d: correlations are multilinear in the fields, and the trace is Hermitian

Two clauses the public statement leaves out, on top of rung 3c.

* `Multilinear`: in every phase and at every configuration, the correlation is a multilinear function of the
  fields in each choice of grades. Without it a tag such as `⟨0, 2 • unit⟩` may have a correlation unrelated to
  that of `⟨0, unit⟩`, which is what a lattice-blind counterexample uses.
  (Not included: that the correlation depends on a tag only through its label `toLabel`, across grades.)
* `TraceHermitian`: the trace field's label is its own adjoint in the selected theory, so its Euclidean
  two-point function is reflection-positive. -/

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

def Multilinear : Prop :=
  ∀ (s : Option T.Character) (n : ℕ) (d : Fin n → ℕ) (x : Points n),
    ∃ M : MultilinearMap (RingHom.id ℂ) (fun i => T.Field (d i)) ℂ,
      ∀ f : (i : Fin n) → T.Field (d i), T.correlation s (fun i => ⟨d i, f i⟩) x = M f

def TraceHermitian : Prop :=
  T.theory.adjointLabel (T.toLabel 4 T.centeredTrace) = T.toLabel 4 T.centeredTrace

end Hierarchy

/-- Rung 3d: rung 3c, multilinear correlations and a Hermitian trace. -/
def StrongExistence3d : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceIsWardTrace ∧ T.Multilinear ∧ T.TraceHermitian

theorem StrongExistence3d.threeC (h : StrongExistence3d) : StrongExistence3c := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, phases, ward, _⟩ := all p hp
  exact ⟨q, hq, T, props, phases, ward⟩

/-! ## Rung 3e: in every phase the trace has nonnegative variance on the time axis

`TraceVariance`: in every phase, the trace's one-point function is real, its two-point function at two points
of the time axis is real, and the second is at least the square of the first. This is reflection positivity
applied to the trace (`⟨ΘΩ, e^{-rH} ΘΩ⟩ ≥ |⟨Ω, ΘΩ⟩|²` for a Hermitian field). With it, lattice-blind (factorized)
averaged correlations are impossible (`NoConstant.lean`). -/

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

def TraceVariance : Prop :=
  ∀ (i : T.Character) (x0 : Points 1) (r : ℝ), 0 < r → ∃ s v : ℝ,
    T.correlation (some i) (fun _ : Fin 1 => (⟨4, T.centeredTrace⟩ : T.Tag)) x0 = s ∧
    T.correlation (some i) (fun _ : Fin 2 => (⟨4, T.centeredTrace⟩ : T.Tag)) (timePair r) = v ∧
    s ^ 2 ≤ v

end Hierarchy

/-- Rung 3e: rung 3d, and the trace has nonnegative variance in every phase. -/
def StrongExistence3e : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceIsWardTrace ∧ T.Multilinear ∧ T.TraceHermitian ∧ T.TraceVariance

theorem StrongExistence3e.threeD (h : StrongExistence3e) : StrongExistence3d := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, phases, ward, ml, herm, _⟩ := all p hp
  exact ⟨q, hq, T, props, phases, ward, ml, herm⟩

end YangMills
