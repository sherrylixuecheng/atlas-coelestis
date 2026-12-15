-- YangMillsTarget snapshot of `decouple/StrongSpec2.lean` (working repository); text identical to the source except this line and the import lines.
import StrongSpec

/-! # Rungs 4+ to 11 of the ladder (continuing StrongSpec.lean)

Each rung keeps every clause of the rung below and adds one; the implications are proved at the end.

* 4+  the trace is not a Wick polynomial of Gaussian (generalized free) fields;
* 5   the coupling runs with the two-loop coefficient as well (`51/121` of the one-loop slope times `log log`);
* 6   every field, not only the trace, has the continuum limit of a polynomial in traces of small Wilson loops;
* 7   universality: any two constructions meeting rung 6 give the same trace correlations up to a length scale;
* 8   no subsequences: one hierarchy serves every volume order, with no refinement;
* 9   a single phase: the infinite-volume state is pure;
* 10  area law (confinement) for rectangular Wilson loops, perimeter and corners cancelled (Creutz ratios),
      for groups whose centre acts nontrivially in the defining representation;
* 11  a positive mass gap in the selected theory.

Rungs 10 and 11 are physics beyond anything the audited repository claims (its README puts the mass gap outside
its scope); they are here to mark where its result sits. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators Classical

/-! ## Rung 4+: not a Wick polynomial of Gaussian fields -/

/-- The `n`-point correlation of the Wick polynomial `P`. -/
def wickCorrelation {k : ℕ} (W : Fin k → Fin k → Spacetime → ℂ) (P : WickPolynomial k) {n : ℕ}
    (y : Fin n → Spacetime) : ℂ :=
  ∑ j : Fin n → Fin P.J, (∏ i, P.coeff (j i)) * wickMonomials k W (fun i => P.mono (j i)) y

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- No finite family of Gaussian fields (any two-point functions) and Wick polynomial reproduce the trace
field's correlations at all distinct points. -/
def TraceNotWickOfFree : Prop :=
  ¬ ∃ (k : ℕ) (W : Fin k → Fin k → Spacetime → ℂ) (P : WickPolynomial k),
    ∀ (n : ℕ) (y : Fin n → Spacetime), Injective y → T.traceAt y = wickCorrelation W P y
end Hierarchy

/-- Rung 4+: rung 4, and the trace is not a Wick polynomial of Gaussian fields. -/
def StrongExistence4plus : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceLimitIsActionDensity (p ∘ q) ∧ T.TraceInteracting ∧ T.TraceNotWickOfFree

/-! ## Rung 5: two-loop running

With `L = log (1/a)`, `1/g² = 2 b₀ L + (b₁/b₀) log L + O(1)`, and the first two coefficients are the same in every
mass-independent scheme, the lattice included. So `β = s L + (51/121) s log L + O(1)`, where `s` is the one-loop
slope of rung 2 and `51/121 = b₁ / (2 b₀²)` (`b₀ = 11 C_A / (48π²)`, `b₁ = 34 C_A² / (3 (16π²)²)`). -/

/-- Rung 5: rung 4+, with two-loop running. -/
def StrongExistence5 : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ OneLoopRunning C ∧ TwoLoopRunning C ∧ ∀ p : ℕ → ℕ, StrictMono p →
    ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧
      T.TraceLimitIsActionDensity (p ∘ q) ∧ T.TraceInteracting ∧ T.TraceNotWickOfFree

/-! ## Rung 6: every field is a Wilson-loop polynomial in the limit -/

namespace WilsonFamily
variable {g : GaugeGroup}
/-- `C` with every insertion replaced by a loop polynomial with spacing- and volume-dependent coefficients. -/
def withLoops (C : WilsonFamily g) (P : C.Token → LoopPolynomial)
    (coeff : (N p : ℕ) → (v : C.Token) → Fin (P v).terms → ℂ) : WilsonFamily g :=
  { C with insertion := fun N p v x U => (P v).eval (coeff N p v) U x }
end WilsonFamily

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
/-- Replacing every insertion by a Wilson-loop polynomial keeps every continuum limit. -/
def AllFieldsAreLoops (order : ℕ → ℕ) : Prop :=
  ∃ (P : C.Token → LoopPolynomial) (coeff : (N p : ℕ) → (v : C.Token) → Fin (P v).terms → ℂ),
    (C.withLoops P coeff).Converges order (fun v => T.correlation none (T.project ∘ v))
end Hierarchy

/-- The lattice clauses of rungs 1 to 5. -/
def Lattice5 {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  WilsonRegularity C ∧ OneLoopRunning C ∧ TwoLoopRunning C

/-- The hierarchy clauses of rungs 1 to 6, for one volume order. -/
def Good6 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ) : Prop :=
  T.Properties order ∧ (∀ i : T.Character, T.PhaseReconstructed i) ∧ T.TraceLimitIsActionDensity order ∧
    T.TraceInteracting ∧ T.TraceNotWickOfFree ∧ T.AllFieldsAreLoops order

/-- Rung 6: rung 5, and every field is a Wilson-loop polynomial in the limit. -/
def StrongExistence6 : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  Lattice5 C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C, Good6 T (p ∘ q)

/-! ## Rung 7: universality -/

/-- Any two constructions meeting rungs 1–6 give the same trace correlations, up to a length scale `ℓ` (the
dimension-4 trace then scales by `ℓ⁴` per point). This is independence of the regularization: of the family,
its couplings, the insertions and the volume order. -/
def Universal (g : GaugeGroup) : Prop :=
  ∀ (C C' : WilsonFamily g) (T : Hierarchy C) (T' : Hierarchy C') (o o' : ℕ → ℕ),
    Lattice5 C → Lattice5 C' → Good6 T o → Good6 T' o' →
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ (n : ℕ) (y : Fin n → Spacetime), Injective y →
      T'.traceAt y = (ℓ : ℂ) ^ (4 * n) * T.traceAt (fun i => ℓ • y i)

/-- Rung 7: rung 6, and universality. -/
def StrongExistence7 : Prop := StrongExistence6 ∧ ∀ g : GaugeGroup, g.IsSimple → Universal g

/-! ## Rung 8: no subsequences -/

/-- Rung 8: one hierarchy serves every volume order, with no refinement. -/
def StrongExistence8 : Prop :=
  (∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, Lattice5 C ∧
    ∃ T : Hierarchy C, ∀ p : ℕ → ℕ, StrictMono p → Good6 T p) ∧
  ∀ g : GaugeGroup, g.IsSimple → Universal g

/-! ## Rung 9: a single phase -/

/-- Rung 9: rung 8 with a single phase (the infinite-volume state is pure). -/
def StrongExistence9 : Prop :=
  (∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, Lattice5 C ∧
    ∃ T : Hierarchy C, Subsingleton T.Character ∧ ∀ p : ℕ → ℕ, StrictMono p → Good6 T p) ∧
  ∀ g : GaugeGroup, g.IsSimple → Universal g

/-! ## Rung 10: area law -/

/-- The `R × S` rectangle in the plane of axes `i`, `j`, traversed from its corner. -/
def rectangle (i j : Axis) (R S : ℕ) : List (Axis × Bool) :=
  List.replicate R (i, true) ++ List.replicate S (j, true) ++ List.replicate R (i, false) ++
    List.replicate S (j, false)

/-- The Wilson-loop expectation of a lattice loop based at the origin, at spacing `N` and volume `p`. -/
def WilsonFamily.loopExpectation {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) (γ : List (Axis × Bool)) : ℂ :=
  ∫ U, (holonomy U 0 γ).val.val.trace ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar

/-- Area law through Creutz ratios, which cancel the perimeter and corner terms exactly: for physical sizes
`R > R' ≥ R₀` and `S > S' ≥ R₀` (rounded to the lattice), eventually in the spacing and the volume,
`|W(R,S) W(R',S')| ≤ exp(-σ ΔR ΔS) |W(R,S') W(R',S)|`, with `W(R,S)` positive. Stated without division. -/
def AreaLaw {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R R' S S' : ℝ, R₀ ≤ R' → R' < R → R₀ ≤ S' → S' < S →
    ∀ᶠ N : ℕ in atTop, ∀ᶠ p : ℕ in atTop,
      let a := C.mesh N
      let n := fun r : ℝ => ⌊r / a⌋₊
      let w := fun r s : ℝ => C.loopExpectation N p (rectangle 0 3 (n r) (n s))
      0 < (w R S).re ∧
      ‖w R S * w R' S'‖ ≤ Real.exp (-σ * (((n R - n R' : ℕ) : ℝ) * a) * (((n S - n S' : ℕ) : ℝ) * a)) *
        ‖w R S' * w R' S‖

/-- The centre acts nontrivially in the defining representation: some group element is a scalar matrix other
than the identity. Without this the fundamental Wilson loop is expected to obey a perimeter law (the string
breaks: G₂, F₄, E₈, SO(3), adjoint images), so the area law is only asked under it
-/
def GaugeGroup.CentreActs (g : GaugeGroup) : Prop :=
  ∃ ω : ℂ, ω ≠ 1 ∧ ∃ u : g.image, (u.1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) = ω • 1

/-- Rung 10: rung 9, and the area law. -/
def StrongExistence10 : Prop :=
  (∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, Lattice5 C ∧ (g.CentreActs → AreaLaw C) ∧
    ∃ T : Hierarchy C, Subsingleton T.Character ∧ ∀ p : ℕ → ℕ, StrictMono p → Good6 T p) ∧
  ∀ g : GaugeGroup, g.IsSimple → Universal g

/-! ## Rung 11: mass gap -/

/-- The selected theory has no energy-momentum spectrum in `0 < p² < m²` (besides the vacuum at `0`). -/
def Hierarchy.MassGap {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  ∃ m : ℝ, 0 < m ∧ T.theory.energyMomentum.projection {q | q ≠ 0 ∧ minkowskiSquare q < m ^ 2} = 0

/-- Rung 11: rung 10, and a positive mass gap. -/
def StrongExistence11 : Prop :=
  (∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, Lattice5 C ∧ (g.CentreActs → AreaLaw C) ∧
    ∃ T : Hierarchy C, Subsingleton T.Character ∧ T.MassGap ∧ ∀ p : ℕ → ℕ, StrictMono p → Good6 T p) ∧
  ∀ g : GaugeGroup, g.IsSimple → Universal g

/-! ## The implications down the ladder -/

theorem StrongExistence4plus.four (h : StrongExistence4plus) : StrongExistence4 := by
  intro g hg
  obtain ⟨C, reg, run, all⟩ := h g hg
  refine ⟨C, reg, run, fun p hp => ?_⟩
  obtain ⟨q, hq, T, a, b, c, d, _⟩ := all p hp
  exact ⟨q, hq, T, a, b, c, d⟩

theorem StrongExistence5.fourplus (h : StrongExistence5) : StrongExistence4plus := by
  intro g hg
  obtain ⟨C, reg, run, _, all⟩ := h g hg
  exact ⟨C, reg, run, all⟩

theorem StrongExistence6.five (h : StrongExistence6) : StrongExistence5 := by
  intro g hg
  obtain ⟨C, ⟨reg, run, run2⟩, all⟩ := h g hg
  refine ⟨C, reg, run, run2, fun p hp => ?_⟩
  obtain ⟨q, hq, T, a, b, c, d, e, _⟩ := all p hp
  exact ⟨q, hq, T, a, b, c, d, e⟩

theorem StrongExistence7.six (h : StrongExistence7) : StrongExistence6 := h.1

theorem StrongExistence8.seven (h : StrongExistence8) : StrongExistence7 := by
  refine ⟨fun g hg => ?_, h.2⟩
  obtain ⟨C, lat, T, all⟩ := h.1 g hg
  exact ⟨C, lat, fun p hp => ⟨id, strictMono_id, T, all (p ∘ id) hp⟩⟩

theorem StrongExistence9.eight (h : StrongExistence9) : StrongExistence8 := by
  refine ⟨fun g hg => ?_, h.2⟩
  obtain ⟨C, lat, T, _, all⟩ := h.1 g hg
  exact ⟨C, lat, T, all⟩

theorem StrongExistence10.nine (h : StrongExistence10) : StrongExistence9 := by
  refine ⟨fun g hg => ?_, h.2⟩
  obtain ⟨C, lat, _, T, one, all⟩ := h.1 g hg
  exact ⟨C, lat, T, one, all⟩

theorem StrongExistence11.ten (h : StrongExistence11) : StrongExistence10 := by
  refine ⟨fun g hg => ?_, h.2⟩
  obtain ⟨C, lat, area, T, one, _, all⟩ := h.1 g hg
  exact ⟨C, lat, area, T, one, all⟩

/-- The whole ladder: the top rung implies the audited statement. -/
theorem StrongExistence11.joint (h : StrongExistence11) : JointExistence :=
  h.ten.nine.eight.seven.six.five.fourplus.four.three.two.strong.joint

end YangMills
