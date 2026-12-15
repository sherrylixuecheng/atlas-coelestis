-- YangMillsTarget snapshot of `lattice/AreaLaw.lean` (working repository); text identical to the source except this line and the import lines.
import StrongCoupling
import Counting

/-! # The strong-coupling area law, from a count of lattice animals

`areaLawFor_of_animals`: for a gauge group whose centre acts nontrivially, `AreaLawFor g` follows from
`∀ l, AnimalBound (plaqGraph l) K`, a pure counting statement about the finite graph `plaqGraph l`
(vertices: sites of the periodic lattice with an optional pair of directions, that is plaquettes and
bare sites; two distinct vertices are adjacent when their sites differ by `0` or `±1` in every
coordinate). `plaqGraph_neighborSet_ncard_le`: every vertex has at most `1377` neighbours.

Route (all for `β ≥ 0`, where the activities `ρ_p` are nonnegative):

1. `⟨W⟩ = Σ_Q ∫ ρ^Q W / Σ_Q ∫ ρ^Q` (`expectation_eq_polymer`).
2. `core L Q`: the plaquettes of `Q` joined to the loop by a chain of plaquettes of `Q` sharing links.
   `∫ ρ^Q W = ∫ ρ^(core Q) W · ∫ ρ^(Q \ core Q)` (`loopTerm_factor`, independence under the product
   measure).
3. `|⟨W⟩| ≤ Σ_{Q₁ good} |∫ ρ^Q₁ W|` (`ratio_bound`): the sum over the rest is a partial polymer sum.
4. `∫ ρ^Q W = 0` when `|Q| < R S` (`loopTerm_eq_zero_of_card_lt`): centre twists on half hyperplanes
   and a pigeonhole.
5. A good set of `m` plaquettes, with the sites of the loop, is a connected set of `plaqGraph`
   through the base point (`layered_connected`); count with `AnimalBound`, sum the geometric series. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical

/-! ## 1. Links of plaquettes and of paths -/

/-- The four links of a plaquette. -/
def plaqLinks {l : ℕ+} (p : Plaq l) : Finset (Link l) :=
  {(p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2)}

/-- The links traversed by the lattice path `γ` starting at `x`. -/
def pathLinks {l : ℕ+} : Site l → List (Axis × Bool) → Finset (Link l)
  | _, [] => ∅
  | x, (i, true) :: rest => insert (x, i) (pathLinks (x + Pi.single i 1) rest)
  | x, (i, false) :: rest => insert (x - Pi.single i 1, i) (pathLinks (x - Pi.single i 1) rest)

/-- The sites visited by the lattice path `γ` starting at `x`. -/
def pathSites {l : ℕ+} : Site l → List (Axis × Bool) → Finset (Site l)
  | x, [] => {x}
  | x, (i, true) :: rest => insert x (pathSites (x + Pi.single i 1) rest)
  | x, (i, false) :: rest => insert x (pathSites (x - Pi.single i 1) rest)

theorem pathSites_start {l : ℕ+} (x : Site l) (γ : List (Axis × Bool)) : x ∈ pathSites x γ := by
  cases γ with
  | nil => simp [pathSites]
  | cons s rest =>
    obtain ⟨i, b⟩ := s
    cases b <;> simp [pathSites]

theorem pathLinks_base {l : ℕ+} : ∀ (γ : List (Axis × Bool)) (x : Site l),
    ∀ e ∈ pathLinks x γ, e.1 ∈ pathSites x γ := by
  intro γ
  induction γ with
  | nil => intro x e he; simp [pathLinks] at he
  | cons s rest ih =>
    intro x e he
    obtain ⟨i, b⟩ := s
    cases b with
    | true =>
      simp only [pathLinks, Finset.mem_insert] at he
      simp only [pathSites, Finset.mem_insert]
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (ih _ e he)
    | false =>
      simp only [pathLinks, Finset.mem_insert] at he
      simp only [pathSites, Finset.mem_insert]
      rcases he with rfl | he
      · exact Or.inr (pathSites_start _ _)
      · exact Or.inr (ih _ e he)

theorem pathSites_card_le {l : ℕ+} : ∀ (γ : List (Axis × Bool)) (x : Site l),
    (pathSites x γ).card ≤ γ.length + 1 := by
  intro γ
  induction γ with
  | nil => intro x; simp [pathSites]
  | cons s rest ih =>
    intro x
    obtain ⟨i, b⟩ := s
    cases b with
    | true =>
      simp only [pathSites, List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
    | false =>
      simp only [pathSites, List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- The activity of a plaquette depends only on its four links. -/
theorem activity_congr {g : GaugeGroup} {l : ℕ+} (β : ℝ) (p : Plaq l) {U V : Configuration g l}
    (h : ∀ e ∈ plaqLinks p, U e = V e) : activity β U p = activity β V p := by
  have h1 := h (p.1, p.2.val.1) (by simp [plaqLinks])
  have h2 := h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) (by simp [plaqLinks])
  have h3 := h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) (by simp [plaqLinks])
  have h4 := h (p.1, p.2.val.2) (by simp [plaqLinks])
  unfold activity plaqTrace plaquette
  rw [h1, h2, h3, h4]

/-- A holonomy depends only on the links of its path. -/
theorem holonomy_congr {g : GaugeGroup} {l : ℕ+} {U V : Configuration g l} :
    ∀ (γ : List (Axis × Bool)) (x : Site l),
      (∀ e ∈ pathLinks x γ, U e = V e) → holonomy U x γ = holonomy V x γ := by
  intro γ
  induction γ with
  | nil => intro x _; rfl
  | cons s rest ih =>
    intro x h
    obtain ⟨i, b⟩ := s
    cases b with
    | true =>
      change U (x, i) * holonomy U (x + Pi.single i 1) rest =
        V (x, i) * holonomy V (x + Pi.single i 1) rest
      rw [h (x, i) (by simp [pathLinks]), ih _ (fun e he => h e (by simp [pathLinks, he]))]
    | false =>
      change (U (x - Pi.single i 1, i))⁻¹ * holonomy U (x - Pi.single i 1) rest =
        (V (x - Pi.single i 1, i))⁻¹ * holonomy V (x - Pi.single i 1) rest
      rw [h (x - Pi.single i 1, i) (by simp [pathLinks]),
        ih _ (fun e he => h e (by simp [pathLinks, he]))]

theorem holonomy_continuous (g : GaugeGroup) (l : ℕ+) : ∀ (γ : List (Axis × Bool)) (x : Site l),
    Continuous fun U : Configuration g l => holonomy U x γ := by
  intro γ
  induction γ with
  | nil => intro x; exact continuous_const
  | cons s rest ih =>
    intro x
    obtain ⟨i, b⟩ := s
    cases b with
    | true =>
      change Continuous fun U : Configuration g l => U (x, i) * holonomy U (x + Pi.single i 1) rest
      exact (continuous_apply _).mul (ih _)
    | false =>
      change Continuous fun U : Configuration g l =>
        (U (x - Pi.single i 1, i))⁻¹ * holonomy U (x - Pi.single i 1) rest
      exact ((continuous_apply _).inv).mul (ih _)

theorem loopTrace_continuous (g : GaugeGroup) (l : ℕ+) (x : Site l) (γ : List (Axis × Bool)) :
    Continuous fun U : Configuration g l => (holonomy U x γ).1.1.trace :=
  (continuous_subtype_val.comp (continuous_subtype_val.comp (holonomy_continuous g l γ x))).matrix_trace

theorem loopTrace_integrable (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (γ : List (Axis × Bool)) :
    Integrable (fun U : Configuration g l => (holonomy U x γ).1.1.trace) (prior g l haar) :=
  Integrable.of_bound (loopTrace_continuous g l x γ).measurable.aestronglyMeasurable
    ((g.n + 1 : ℕ) : ℝ) (Eventually.of_forall fun _ => trace_norm_le g _)

/-! ## 2. The part of a plaquette set attached to the loop, and the factorization -/

/-- Two plaquettes share a link. -/
def Share {l : ℕ+} (p q : Plaq l) : Prop := ∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks q

/-- The plaquette `p` contains a link of `L`. -/
def Touches {l : ℕ+} (L : Finset (Link l)) (p : Plaq l) : Prop := ∃ e, e ∈ plaqLinks p ∧ e ∈ L

/-- One step of a chain of plaquettes of `Q`. -/
def stepIn {l : ℕ+} (Q : Finset (Plaq l)) (p q : Plaq l) : Prop := p ∈ Q ∧ q ∈ Q ∧ Share p q

/-- `p` is joined to `L` by a chain of plaquettes of `Q`, consecutive ones sharing a link. -/
def Attached {l : ℕ+} (L : Finset (Link l)) (Q : Finset (Plaq l)) (p : Plaq l) : Prop :=
  ∃ p₀, p₀ ∈ Q ∧ Touches L p₀ ∧ Relation.ReflTransGen (stepIn Q) p₀ p

/-- The plaquettes of `Q` attached to `L`. -/
def core {l : ℕ+} (L : Finset (Link l)) (Q : Finset (Plaq l)) : Finset (Plaq l) :=
  Q.filter (Attached L Q)

/-- Every plaquette of `Q` is attached to `L` within `Q`. -/
def Good {l : ℕ+} (L : Finset (Link l)) (Q : Finset (Plaq l)) : Prop := ∀ p ∈ Q, Attached L Q p

theorem core_subset {l : ℕ+} (L : Finset (Link l)) (Q : Finset (Plaq l)) : core L Q ⊆ Q :=
  Finset.filter_subset _ _

theorem attached_step {l : ℕ+} {L : Finset (Link l)} {Q : Finset (Plaq l)} {p q : Plaq l}
    (hp : Attached L Q p) (hpQ : p ∈ Q) (hq : q ∈ Q) (h : Share p q) : Attached L Q q := by
  obtain ⟨p₀, h0, ht, hc⟩ := hp
  exact ⟨p₀, h0, ht, hc.tail ⟨hpQ, hq, h⟩⟩

theorem core_good {l : ℕ+} (L : Finset (Link l)) (Q : Finset (Plaq l)) : Good L (core L Q) := by
  intro p hp
  obtain ⟨hpQ, p₀, h0, ht, hc⟩ := Finset.mem_filter.mp hp
  have h0c : p₀ ∈ core L Q := Finset.mem_filter.mpr ⟨h0, p₀, h0, ht, Relation.ReflTransGen.refl⟩
  have key : ∀ q, Relation.ReflTransGen (stepIn Q) p₀ q →
      Relation.ReflTransGen (stepIn (core L Q)) p₀ q ∧ q ∈ core L Q := by
    intro q hq
    induction hq with
    | refl => exact ⟨Relation.ReflTransGen.refl, h0c⟩
    | tail _ hbc ih =>
      have hc' := Finset.mem_filter.mpr
        ⟨hbc.2.1, attached_step (Finset.mem_filter.mp ih.2).2 hbc.1 hbc.2.1 hbc.2.2⟩
      exact ⟨ih.1.tail ⟨ih.2, hc', hbc.2.2⟩, hc'⟩
  exact ⟨p₀, h0c, ht, (key p hc).1⟩

/-- The term of the plaquette set `Q` in the expansion of the Wilson loop `γ` based at `x`. -/
def loopTerm (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) (x : Site l)
    (γ : List (Axis × Bool)) (Q : Finset (Plaq l)) : ℂ :=
  ∫ U, ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * (holonomy U x γ).1.1.trace ∂prior g l haar

/-- Factorization over plaquette sets with disjoint supports. -/
theorem loopTerm_union (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (γ : List (Axis × Bool)) (Q₁ Q₂ : Finset (Plaq l))
    (hd : Disjoint Q₁ Q₂) (h1 : ∀ p ∈ Q₁, ∀ q ∈ Q₂, ¬ Share p q)
    (h2 : ∀ q ∈ Q₂, ¬ Touches (pathLinks x γ) q) :
    loopTerm g l β haar x γ (Q₁ ∪ Q₂) =
      loopTerm g l β haar x γ Q₁ * ((polymerWeight g l β haar Q₂ : ℝ) : ℂ) := by
  let SA : Set (Link l) := {e | (∃ p ∈ Q₁, e ∈ plaqLinks p) ∨ e ∈ pathLinks x γ}
  let SB : Set (Link l) := {e | ∃ q ∈ Q₂, e ∈ plaqLinks q}
  have hA : DependsOn (fun U : Configuration g l =>
      ((∏ p ∈ Q₁, activity β U p : ℝ) : ℂ) * (holonomy U x γ).1.1.trace) SA := by
    intro U V h
    have e1 : ∏ p ∈ Q₁, activity β U p = ∏ p ∈ Q₁, activity β V p :=
      Finset.prod_congr rfl fun p hp => activity_congr β p fun e he => h e (Or.inl ⟨p, hp, he⟩)
    have e2 : holonomy U x γ = holonomy V x γ := holonomy_congr γ x fun e he => h e (Or.inr he)
    simp only [e1, e2]
  have hB : DependsOn (fun U : Configuration g l => ((∏ p ∈ Q₂, activity β U p : ℝ) : ℂ)) SB := by
    intro U V h
    have e1 : ∏ p ∈ Q₂, activity β U p = ∏ p ∈ Q₂, activity β V p :=
      Finset.prod_congr rfl fun p hp => activity_congr β p fun e he => h e ⟨p, hp, he⟩
    simp only [e1]
  have hdis : Disjoint SA SB := by
    rw [Set.disjoint_left]
    rintro e (⟨p, hp, hep⟩ | he) ⟨q, hq, heq⟩
    · exact h1 p hp q hq ⟨e, hep, heq⟩
    · exact h2 q hq ⟨e, heq, he⟩
  have h := integral_mul_of_dependsOn_disjoint g l haar _ _ SA SB hA hB hdis
  unfold loopTerm polymerWeight
  have e3 : ((∫ U, ∏ p ∈ Q₂, activity β U p ∂prior g l haar : ℝ) : ℂ) =
      ∫ U, ((∏ p ∈ Q₂, activity β U p : ℝ) : ℂ) ∂prior g l haar := integral_ofReal.symm
  rw [e3, ← h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [Finset.prod_union hd]
  push_cast
  ring

/-- **Factorization**: the term of `Q` is the term of its attached part times the polymer weight of
the rest. -/
theorem loopTerm_factor (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (γ : List (Axis × Bool)) (Q : Finset (Plaq l)) :
    loopTerm g l β haar x γ Q =
      loopTerm g l β haar x γ (core (pathLinks x γ) Q) *
        ((polymerWeight g l β haar (Q \ core (pathLinks x γ) Q) : ℝ) : ℂ) := by
  have hsub := core_subset (pathLinks x γ) Q
  have hQ : core (pathLinks x γ) Q ∪ (Q \ core (pathLinks x γ) Q) = Q :=
    Finset.union_sdiff_of_subset hsub
  have h := loopTerm_union g l β haar x γ (core (pathLinks x γ) Q) (Q \ core (pathLinks x γ) Q)
    Finset.disjoint_sdiff ?_ ?_
  · rwa [hQ] at h
  · intro p hp q hq hs
    obtain ⟨hqQ, hqc⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hpQ, hpa⟩ := Finset.mem_filter.mp hp
    exact hqc (Finset.mem_filter.mpr ⟨hqQ, attached_step hpa hpQ hqQ hs⟩)
  · intro q hq ht
    obtain ⟨hqQ, hqc⟩ := Finset.mem_sdiff.mp hq
    exact hqc (Finset.mem_filter.mpr ⟨hqQ, q, hqQ, ht, Relation.ReflTransGen.refl⟩)

theorem loopTerm_norm_le (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (γ : List (Axis × Bool)) (Q : Finset (Plaq l)) :
    ‖loopTerm g l β haar x γ Q‖ ≤ ((g.n + 1 : ℕ) : ℝ) * (Real.exp (2 * β) - 1) ^ Q.card := by
  have h := norm_integral_le_of_norm_le_const (μ := prior g l haar)
    (f := fun U : Configuration g l =>
      ((∏ p ∈ Q, activity β U p : ℝ) : ℂ) * (holonomy U x γ).1.1.trace)
    (C := ((g.n + 1 : ℕ) : ℝ) * (Real.exp (2 * β) - 1) ^ Q.card)
    (Eventually.of_forall fun U => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (activity_prod_nonneg hβ U Q),
        mul_comm]
      exact mul_le_mul (trace_norm_le g _) (activity_prod_le hβ U Q) (activity_prod_nonneg hβ U Q)
        (by positivity))
  simpa [loopTerm] using h

/-! ## 3. The ratio bound -/

/-- **The ratio bound.** For `β ≥ 0` the expectation of a Wilson loop is bounded by the sum, over the
plaquette sets all of whose plaquettes are attached to the loop, of the norms of their terms. -/
theorem ratio_bound (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (γ : List (Axis × Bool)) :
    ‖∫ U, (holonomy U x γ).1.1.trace ∂wilsonLaw g l β haar‖ ≤
      ∑ Q ∈ Finset.univ.filter (Good (pathLinks x γ)), ‖loopTerm g l β haar x γ Q‖ := by
  set L := pathLinks x γ with hL
  set Z := ∑ Q : Finset (Plaq l), polymerWeight g l β haar Q with hZdef
  have hZ : 0 < Z := polymer_sum_pos g l hβ haar
  have hw : ∀ Q : Finset (Plaq l), 0 ≤ polymerWeight g l β haar Q :=
    fun Q => polymerWeight_nonneg g l hβ haar Q
  rw [expectation_eq_polymer g l hβ haar _ (loopTrace_integrable g l haar x γ), norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, div_le_iff₀ hZ]
  change ‖∑ Q : Finset (Plaq l), loopTerm g l β haar x γ Q‖ ≤ _
  have hterm : ∀ Q : Finset (Plaq l), ‖loopTerm g l β haar x γ Q‖ =
      ‖loopTerm g l β haar x γ (core L Q)‖ * polymerWeight g l β haar (Q \ core L Q) := by
    intro Q
    rw [loopTerm_factor g l β haar x γ Q, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw _)]
  have hfib : ∀ Q₁ ∈ Finset.univ.filter (Good L),
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => core L Q = Q₁),
        ‖loopTerm g l β haar x γ (core L Q)‖ * polymerWeight g l β haar (Q \ core L Q) ≤
      ‖loopTerm g l β haar x γ Q₁‖ * Z := by
    intro Q₁ _
    have e1 : ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => core L Q = Q₁),
        ‖loopTerm g l β haar x γ (core L Q)‖ * polymerWeight g l β haar (Q \ core L Q) =
        ‖loopTerm g l β haar x γ Q₁‖ *
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => core L Q = Q₁),
            polymerWeight g l β haar (Q \ Q₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [(Finset.mem_filter.mp hQ).2]
    have hinj : Set.InjOn (fun Q : Finset (Plaq l) => Q \ Q₁)
        (Finset.univ.filter (fun Q : Finset (Plaq l) => core L Q = Q₁) : Finset _) := by
      intro Q hQ Q' hQ' h
      have a1 : Q₁ ⊆ Q := by
        have := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ)).2
        rw [← this]; exact core_subset L Q
      have a2 : Q₁ ⊆ Q' := by
        have := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ')).2
        rw [← this]; exact core_subset L Q'
      simp only at h
      rw [← Finset.union_sdiff_of_subset a1, ← Finset.union_sdiff_of_subset a2, h]
    have e2 : ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => core L Q = Q₁),
        polymerWeight g l β haar (Q \ Q₁) ≤ Z := by
      rw [← Finset.sum_image (f := fun Q' => polymerWeight g l β haar Q') hinj]
      exact polymer_partial_sum_le g l hβ haar _
    rw [e1]
    exact mul_le_mul_of_nonneg_left e2 (norm_nonneg _)
  calc ‖∑ Q : Finset (Plaq l), loopTerm g l β haar x γ Q‖
      ≤ ∑ Q : Finset (Plaq l), ‖loopTerm g l β haar x γ Q‖ := norm_sum_le _ _
    _ = ∑ Q : Finset (Plaq l),
          ‖loopTerm g l β haar x γ (core L Q)‖ * polymerWeight g l β haar (Q \ core L Q) :=
        Finset.sum_congr rfl fun Q _ => hterm Q
    _ = ∑ Q₁ ∈ Finset.univ.filter (Good L),
          ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => core L Q = Q₁),
            ‖loopTerm g l β haar x γ (core L Q)‖ * polymerWeight g l β haar (Q \ core L Q) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun Q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, core_good L Q⟩) _).symm
    _ ≤ ∑ Q₁ ∈ Finset.univ.filter (Good L), ‖loopTerm g l β haar x γ Q₁‖ * Z :=
        Finset.sum_le_sum hfib
    _ = (∑ Q₁ ∈ Finset.univ.filter (Good L), ‖loopTerm g l β haar x γ Q₁‖) * Z :=
        (Finset.sum_mul _ _ _).symm

/-! ## 4. The topological input: a term with fewer than `R S` plaquettes vanishes -/

theorem natCast_inj_of_lt {l : ℕ+} {a b : ℕ} (ha : a < l.val) (hb : b < l.val)
    (h : (a : ZMod l.val) = (b : ZMod l.val)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact Nat.ModEq.eq_of_lt_of_lt h ha hb

/-- The centre twist: the links in direction `i` with `i`-coordinate `x i + a` and `j`-coordinate in
`x j + (b, b']`. -/
def slab {l : ℕ+} (i j : Axis) (x : Site l) (a b b' : ℕ) : Link l → Prop :=
  fun e => e.2 = i ∧ e.1 i - x i = (a : ZMod l.val) ∧
    ∃ c : ℕ, b < c ∧ c ≤ b' ∧ e.1 j - x j = (c : ZMod l.val)

/-- The plaquette lies in the plane of the axes `i`, `j`. -/
def InPlane (i j : Axis) (d : Directions) : Prop :=
  (d.val.1 = i ∧ d.val.2 = j) ∨ (d.val.1 = j ∧ d.val.2 = i)

/-- The position of a plaquette in the plane of the axes `i`, `j`, relative to `x`. -/
def key {l : ℕ+} (i j : Axis) (x : Site l) (p : Plaq l) : ZMod l.val × ZMod l.val :=
  (p.1 i - x i, p.1 j - x j)

theorem slab_shift {l : ℕ+} (b b' : ℕ) (t : ZMod l.val) (hb : t ≠ (b : ZMod l.val))
    (hb' : t ≠ (b' : ZMod l.val)) :
    (∃ c : ℕ, b < c ∧ c ≤ b' ∧ t = (c : ZMod l.val)) ↔
      (∃ c : ℕ, b < c ∧ c ≤ b' ∧ t + 1 = (c : ZMod l.val)) := by
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    rcases Nat.lt_or_ge c b' with h | h
    · exact ⟨c + 1, by omega, by omega, by rw [h3]; push_cast; rfl⟩
    · exact absurd (by rw [h3, le_antisymm h2 h]) hb'
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    have h4 : t = (c : ZMod l.val) := by
      push_cast at h3
      exact add_right_cancel h3
    rcases Nat.lt_or_ge b c with h | h
    · exact ⟨c, h, by omega, h4⟩
    · have hbc : b = c := by omega
      exact absurd (by rw [h4, hbc]) hb

theorem slab_dir {l : ℕ+} {i j : Axis} {x : Site l} {a b b' : ℕ} {y : Site l} {k : Axis}
    (h : slab i j x a b b' (y, k)) : k = i := h.1

/-- Moving a link in a direction other than `i`, `j` does not change membership. -/
theorem slab_shift_other {l : ℕ+} (i j : Axis) (x : Site l) (a b b' : ℕ) (y : Site l) (k d : Axis)
    (hdi : d ≠ i) (hdj : d ≠ j) :
    slab i j x a b b' (y + Pi.single d 1, k) ↔ slab i j x a b b' (y, k) := by
  unfold slab
  have e1 : (y + Pi.single d 1 : Site l) i = y i := by simp [hdi.symm]
  have e2 : (y + Pi.single d 1 : Site l) j = y j := by simp [hdj.symm]
  simp only [e1, e2]

/-- Moving a link of direction `i` one step in direction `j` changes membership only at the two edges
of the slab. -/
theorem slab_shift_j {l : ℕ+} (i j : Axis) (hij : i ≠ j) (x : Site l) (a b b' : ℕ) (y : Site l) (k : Axis)
    (h : y i - x i = (a : ZMod l.val) → y j - x j ≠ (b : ZMod l.val) ∧ y j - x j ≠ (b' : ZMod l.val)) :
    slab i j x a b b' (y, k) ↔ slab i j x a b b' (y + Pi.single j 1, k) := by
  unfold slab
  have e1 : (y + Pi.single j 1 : Site l) i = y i := by simp [hij]
  have e2 : (y + Pi.single j 1 : Site l) j - x j = (y j - x j) + 1 := by
    simp only [Pi.add_apply, Pi.single_eq_same]; ring
  simp only [e1, e2]
  by_cases ha : y i - x i = (a : ZMod l.val)
  · have := slab_shift b b' (y j - x j) (h ha).1 (h ha).2
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, this.mp h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, this.mpr h3⟩
  · constructor
    · rintro ⟨_, h2, _⟩; exact absurd h2 ha
    · rintro ⟨_, h2, _⟩; exact absurd h2 ha

/-- The slab is closed on every plaquette set that avoids its two edges. -/
theorem slab_closedOn {l : ℕ+} (i j : Axis) (hij : i ≠ j) (x : Site l) (a b b' : ℕ)
    (Q : Finset (Plaq l))
    (hQ : ∀ p ∈ Q, InPlane i j p.2 →
      key i j x p ≠ ((a : ZMod l.val), (b : ZMod l.val)) ∧
        key i j x p ≠ ((a : ZMod l.val), (b' : ZMod l.val))) :
    ClosedOn (slab i j x a b b') Q := by
  intro p hp
  have hlt : p.2.val.1 ≠ p.2.val.2 := ne_of_lt p.2.property
  have hk : InPlane i j p.2 → p.1 i - x i = (a : ZMod l.val) →
      p.1 j - x j ≠ (b : ZMod l.val) ∧ p.1 j - x j ≠ (b' : ZMod l.val) := by
    intro hin ha
    have h := hQ p hp hin
    exact ⟨fun hb => h.1 (Prod.ext ha hb), fun hb => h.2 (Prod.ext ha hb)⟩
  constructor
  · by_cases h1 : p.2.val.1 = i
    · have h2i : p.2.val.2 ≠ i := fun h => hlt (h1.trans h.symm)
      by_cases h2 : p.2.val.2 = j
      · rw [h2]
        exact slab_shift_j i j hij x a b b' p.1 _ (hk (Or.inl ⟨h1, h2⟩))
      · exact (slab_shift_other i j x a b b' p.1 _ _ h2i h2).symm
    · exact ⟨fun h => absurd (slab_dir h) h1, fun h => absurd (slab_dir h) h1⟩
  · by_cases h2 : p.2.val.2 = i
    · have h1i : p.2.val.1 ≠ i := fun h => hlt (h.trans h2.symm)
      by_cases h1 : p.2.val.1 = j
      · rw [h1]
        exact (slab_shift_j i j hij x a b b' p.1 _ (hk (Or.inr ⟨h1, h2⟩))).symm
      · exact slab_shift_other i j x a b b' p.1 _ _ h1i h1
    · exact ⟨fun h => absurd (slab_dir h) h2, fun h => absurd (slab_dir h) h2⟩

theorem crossing_replicate_false_sum {l : ℕ+} (D : Link l → Prop) (i : Axis) : ∀ (R : ℕ) (x : Site l),
    crossing D x (List.replicate R (i, false)) =
      -∑ k ∈ Finset.range R, (if D (x - (k + 1) • Pi.single i 1, i) then (1 : ℤ) else 0) := by
  intro R
  induction R with
  | zero => intro x; simp [crossing]
  | succ R ih =>
    intro x
    rw [List.replicate_succ]
    simp only [crossing]
    rw [ih, Finset.sum_range_succ']
    have e : ∀ k : ℕ, (x - Pi.single i 1 - (k + 1) • Pi.single i 1 : Site l) =
        x - (k + 1 + 1) • Pi.single i 1 := by
      intro k
      conv_rhs => rw [succ_nsmul]
      abel
    simp only [e, zero_add, one_smul]
    ring

/-- The rectangle crosses the slab exactly once, backwards, on its far side. -/
theorem crossing_slab_rectangle {l : ℕ+} (i j : Axis) (hij : i ≠ j) (x : Site l) (R S a b b' : ℕ)
    (hRl : R ≤ l.val) (ha : a < R) (hb : b < S) (hb1 : S ≤ b') (hb2 : b' < l.val) :
    crossing (slab i j x a b b') x (rectangle i j R S) = -1 := by
  have hsum : ∑ k ∈ Finset.range R,
      (if slab i j x a b b'
        (x + R • Pi.single i 1 + S • Pi.single j 1 - (k + 1) • Pi.single i 1, i) then (1 : ℤ) else 0) = 1 := by
    have hcoord : ∀ k : ℕ, k < R →
        (x + R • Pi.single i 1 + S • Pi.single j 1 - (k + 1) • Pi.single i 1 : Site l) i - x i =
          ((R - (k + 1) : ℕ) : ZMod l.val) := by
      intro k hk
      simp only [Pi.add_apply, Pi.sub_apply, nsmul_single_apply, if_true, if_neg hij]
      rw [Nat.cast_sub (by omega)]
      ring
    have hcoordj : ∀ k : ℕ,
        (x + R • Pi.single i 1 + S • Pi.single j 1 - (k + 1) • Pi.single i 1 : Site l) j - x j =
          (S : ZMod l.val) := by
      intro k
      simp only [Pi.add_apply, Pi.sub_apply, nsmul_single_apply, if_true, if_neg hij.symm]
      ring
    rw [Finset.sum_eq_single (R - 1 - a)]
    · rw [if_pos]
      refine ⟨rfl, ?_, S, hb, hb1, hcoordj _⟩
      rw [hcoord _ (by omega)]
      congr 1
      omega
    · intro k hk hne
      rw [if_neg]
      rintro ⟨_, h2, _⟩
      rw [hcoord k (Finset.mem_range.mp hk)] at h2
      have := natCast_inj_of_lt (by have := Finset.mem_range.mp hk; omega) (by omega) h2
      have := Finset.mem_range.mp hk
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  unfold rectangle
  rw [crossing_append, crossing_append, crossing_append, endpoint_append, endpoint_append,
    endpoint_replicate_true, endpoint_replicate_true, endpoint_replicate_false,
    crossing_replicate_true _ i R x ?_,
    crossing_replicate_true _ j S _ (fun k _ h => hij h.1.symm),
    crossing_replicate_false_sum _ i R, hsum,
    crossing_replicate_false _ j S _ (fun k _ h => hij h.1.symm)]
  · simp
  · rintro k _ ⟨_, _, c, hc1, hc2, hc3⟩
    simp only [Pi.add_apply, nsmul_single_apply, if_neg hij.symm, add_zero, sub_self] at hc3
    exact natCast_ne_zero_of_lt (by omega) (by omega) hc3.symm

/-- Pigeonhole: a plaquette set meeting, for every row `a < R`, inside column `b < S` and outside
column `S ≤ b' < l`, one of the two planes `(a, b)`, `(a, b')`, has at least `R S` plaquettes. -/
theorem card_ge_of_meets {l : ℕ+} (i j : Axis) (x : Site l) (R S : ℕ) (hR : R ≤ l.val)
    (hS : 2 * S ≤ l.val) (Q : Finset (Plaq l))
    (h : ∀ a < R, ∀ b < S, ∀ b', S ≤ b' → b' < l.val → ∃ p ∈ Q, InPlane i j p.2 ∧
      (key i j x p = ((a : ZMod l.val), (b : ZMod l.val)) ∨
        key i j x p = ((a : ZMod l.val), (b' : ZMod l.val)))) :
    R * S ≤ Q.card := by
  set I := (Q.filter fun p => InPlane i j p.2).image (key i j x) with hI
  have hIQ : I.card ≤ Q.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have h' : ∀ a < R, ∀ b < S, ∀ b', S ≤ b' → b' < l.val →
      ((a : ZMod l.val), (b : ZMod l.val)) ∈ I ∨ ((a : ZMod l.val), (b' : ZMod l.val)) ∈ I := by
    intro a ha b hb b' h1 h2
    obtain ⟨p, hp, hin, hk | hk⟩ := h a ha b hb b' h1 h2
    · exact Or.inl (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hin⟩, hk⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hin⟩, hk⟩)
  let φ : ℕ × ℕ → ZMod l.val × ZMod l.val := fun ab =>
    if (∀ b < S, ((ab.1 : ZMod l.val), (b : ZMod l.val)) ∈ I) then
      ((ab.1 : ZMod l.val), (ab.2 : ZMod l.val))
    else ((ab.1 : ZMod l.val), ((S + ab.2 : ℕ) : ZMod l.val))
  have hfst : ∀ ab : ℕ × ℕ, (φ ab).1 = (ab.1 : ZMod l.val) := by
    intro ab
    change (if _ then _ else _ : ZMod l.val × ZMod l.val).1 = _
    split_ifs <;> rfl
  have hcard : (Finset.range R ×ˢ Finset.range S).card ≤ I.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
      have ha := Finset.mem_range.mp ha
      have hb := Finset.mem_range.mp hb
      change (if _ then _ else _ : ZMod l.val × ZMod l.val) ∈ _
      split_ifs with hall
      · exact hall b hb
      · push Not at hall
        obtain ⟨b₀, hb₀, hn⟩ := hall
        rcases h' a ha b₀ hb₀ (S + b) (by omega) (by omega) with h1 | h1
        · exact absurd h1 hn
        · exact h1
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
      obtain ⟨ha', hb'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab')
      have ha := Finset.mem_range.mp ha
      have hb := Finset.mem_range.mp hb
      have ha' := Finset.mem_range.mp ha'
      have hb' := Finset.mem_range.mp hb'
      have h1 : (a : ZMod l.val) = (a' : ZMod l.val) := by
        have := congrArg Prod.fst heq
        rwa [hfst, hfst] at this
      have haa : a = a' := natCast_inj_of_lt (by omega) (by omega) h1
      subst haa
      have h2 := congrArg Prod.snd heq
      change (if _ then _ else _ : ZMod l.val × ZMod l.val).2 =
        (if _ then _ else _ : ZMod l.val × ZMod l.val).2 at h2
      by_cases hall : ∀ b < S, ((a : ZMod l.val), (b : ZMod l.val)) ∈ I
      · rw [if_pos hall, if_pos hall] at h2
        have hbb : b = b' := natCast_inj_of_lt (by omega) (by omega) h2
        rw [hbb]
      · rw [if_neg hall, if_neg hall] at h2
        have := natCast_inj_of_lt (by omega) (by omega) h2
        have hbb : b = b' := by omega
        rw [hbb]
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  exact hcard.trans hIQ

/-- **The topological input.** Under `CentreActs`, the term of a set of fewer than `R S` plaquettes in
the expansion of the `R × S` rectangle vanishes. -/
theorem loopTerm_eq_zero_of_card_lt (g : GaugeGroup) (hg : g.CentreActs) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (i j : Axis) (hij : i ≠ j) (x : Site l) (R S : ℕ) (hR : 2 * R ≤ l.val) (hS : 2 * S ≤ l.val)
    (Q : Finset (Plaq l)) (hQ : Q.card < R * S) :
    loopTerm g l β haar x (rectangle i j R S) Q = 0 := by
  obtain ⟨ω, hω, z, hz⟩ := hg
  by_contra hne
  refine absurd (card_ge_of_meets i j x R S (by omega) hS Q ?_) (not_le.mpr hQ)
  intro a ha b hb b' hb1 hb2
  by_contra hno
  push Not at hno
  refine hne (polymer_term_eq_zero g l β haar (slab i j x a b b') Q
    (slab_closedOn i j hij x a b b' Q fun p hp hin => ?_) (z := z) (ω := ω) hz x _ ?_)
  · exact hno p hp hin
  · rw [crossing_slab_rectangle i j hij x R S a b b' (by omega) ha hb hb1 hb2, zpow_neg, zpow_one]
    exact fun h => hω (inv_eq_one.mp h)

/-! ## 5. The graph, and the count of attached plaquette sets -/

/-- The vertices of the counting graph: a site with an optional pair of directions, that is a
plaquette (`some d`) or a bare site (`none`). -/
abbrev PVertex (l : ℕ+) := Site l × Option Directions

/-- Two sites differ by `0` or `±1` in every coordinate. -/
def Near {l : ℕ+} (y z : Site l) : Prop :=
  ∀ a : Axis, z a - y a = 0 ∨ z a - y a = 1 ∨ z a - y a = -1

theorem Near.symm {l : ℕ+} {y z : Site l} (h : Near y z) : Near z y := by
  intro a
  rcases h a with h | h | h
  · left; rw [← neg_sub, h, neg_zero]
  · right; right; rw [← neg_sub, h]
  · right; left; rw [← neg_sub, h, neg_neg]

/-- **The counting graph.** Vertices: plaquettes and bare sites of the periodic lattice of side `l`;
two distinct vertices are adjacent when their sites differ by `0` or `±1` in every coordinate. -/
def plaqGraph (l : ℕ+) : SimpleGraph (PVertex l) where
  Adj v w := v ≠ w ∧ Near v.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem plaqGraph_adj {l : ℕ+} {v w : PVertex l} :
    (plaqGraph l).Adj v w ↔ v ≠ w ∧ Near v.1 w.1 := Iff.rfl

/-- **Degree bound**: every vertex of `plaqGraph l` has at most `3 ^ 4 · 17 = 1377` neighbours. -/
theorem plaqGraph_neighborSet_ncard_le (l : ℕ+) (v : PVertex l) :
    ((plaqGraph l).neighborSet v).ncard ≤ 1377 := by
  let τ : Fin 3 → ZMod l.val := ![0, 1, -1]
  let f : (Axis → Fin 3) × Option Directions → PVertex l :=
    fun s => (fun a => v.1 a + τ (s.1 a), s.2)
  have hsub : (plaqGraph l).neighborSet v ⊆ ↑(Finset.univ.image f) := by
    intro w hw
    have hn : Near v.1 w.1 := (plaqGraph_adj.mp (((plaqGraph l).mem_neighborSet v w).mp hw)).2
    have hex : ∀ a : Axis, ∃ s : Fin 3, w.1 a = v.1 a + τ s := by
      intro a
      rcases hn a with h | h | h
      · exact ⟨0, by change w.1 a = v.1 a + 0; linear_combination h⟩
      · exact ⟨1, by change w.1 a = v.1 a + 1; linear_combination h⟩
      · exact ⟨2, by change w.1 a = v.1 a + -1; linear_combination h⟩
    choose s hs using hex
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨(s, w.2), Prod.ext (funext fun a => (hs a).symm) rfl⟩
  have hc : Fintype.card ((Axis → Fin 3) × Option Directions) ≤ 1377 := by
    have h6 : Fintype.card Directions ≤ 16 := by
      have := Fintype.card_subtype_le (fun p : Axis × Axis => p.1 < p.2)
      simpa using this
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_fin]
    omega
  calc ((plaqGraph l).neighborSet v).ncard
      ≤ (↑(Finset.univ.image f) : Set (PVertex l)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image f).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset ((Axis → Fin 3) × Option Directions)).card := Finset.card_image_le
    _ = Fintype.card ((Axis → Fin 3) × Option Directions) := Finset.card_univ
    _ ≤ 1377 := hc

/-- A plaquette as a vertex. -/
def plaqV {l : ℕ+} (p : Plaq l) : PVertex l := (p.1, some p.2)

/-- A site as a vertex. -/
def siteV {l : ℕ+} (y : Site l) : PVertex l := (y, none)

theorem plaqV_injective {l : ℕ+} : Injective (plaqV (l := l)) := by
  intro p q h
  simp only [plaqV, Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 h.2

theorem siteV_injective {l : ℕ+} : Injective (siteV (l := l)) := by
  intro p q h
  simp only [siteV, Prod.mk.injEq, and_true] at h
  exact h

theorem plaqV_ne_siteV {l : ℕ+} (p : Plaq l) (y : Site l) : plaqV p ≠ siteV y := by
  intro h
  simp [plaqV, siteV] at h

/-- The vertex set of a plaquette set together with a set of marker sites. -/
def layered {l : ℕ+} (M : Finset (Site l)) (Q : Finset (Plaq l)) : Finset (PVertex l) :=
  Q.image plaqV ∪ M.image siteV

theorem plaqV_mem_layered {l : ℕ+} {M : Finset (Site l)} {Q : Finset (Plaq l)} {p : Plaq l} :
    plaqV p ∈ layered M Q ↔ p ∈ Q := by
  unfold layered
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨q, hq, h⟩ | ⟨y, _, h⟩)
    · rwa [← plaqV_injective h]
    · exact absurd h.symm (plaqV_ne_siteV _ _)
  · exact fun h => Or.inl ⟨p, h, rfl⟩

theorem siteV_mem_layered {l : ℕ+} {M : Finset (Site l)} {Q : Finset (Plaq l)} {y : Site l}
    (h : y ∈ M) : siteV y ∈ layered M Q :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem layered_card {l : ℕ+} (M : Finset (Site l)) (Q : Finset (Plaq l)) :
    (layered M Q).card = Q.card + M.card := by
  unfold layered
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ plaqV_injective,
    Finset.card_image_of_injective _ siteV_injective]
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2
  exact plaqV_ne_siteV _ _ h.symm

theorem near_add_single {l : ℕ+} (x : Site l) (i : Axis) : Near x (x + Pi.single i 1) := by
  intro a
  by_cases h : a = i
  · subst h; right; left; simp
  · left; simp [h]

theorem near_sub_single {l : ℕ+} (x : Site l) (i : Axis) : Near x (x - Pi.single i 1) := by
  intro a
  by_cases h : a = i
  · subst h; right; right; simp
  · left; simp [h]

theorem plaqLinks_base {l : ℕ+} {p : Plaq l} {e : Link l} (he : e ∈ plaqLinks p) :
    ∃ δ : Site l, e.1 = p.1 + δ ∧ ∀ a, δ a = 0 ∨ δ a = 1 := by
  have hs : ∀ d a : Axis, (Pi.single d (1 : ZMod l.val) : Site l) a = 0 ∨
      (Pi.single d (1 : ZMod l.val) : Site l) a = 1 := by
    intro d a
    by_cases h : a = d
    · subst h; right; simp
    · left; simp [h]
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, fun a => Or.inl rfl⟩
  · exact ⟨_, rfl, hs _⟩
  · exact ⟨_, rfl, hs _⟩
  · exact ⟨0, by simp, fun a => Or.inl rfl⟩

theorem near_of_touch {l : ℕ+} {p : Plaq l} {e : Link l} (he : e ∈ plaqLinks p) : Near e.1 p.1 := by
  obtain ⟨δ, h, hδ⟩ := plaqLinks_base he
  intro a
  have e1 : p.1 a - e.1 a = -δ a := by rw [h]; simp
  rcases hδ a with h0 | h1
  · left; rw [e1, h0, neg_zero]
  · right; right; rw [e1, h1]

theorem near_of_share {l : ℕ+} {p q : Plaq l} (h : Share p q) : Near p.1 q.1 := by
  obtain ⟨e, hp, hq⟩ := h
  obtain ⟨δ, h1, hδ⟩ := plaqLinks_base hp
  obtain ⟨δ', h2, hδ'⟩ := plaqLinks_base hq
  intro a
  have e1 : q.1 a - p.1 a = δ a - δ' a := by
    have := congrFun (h1.symm.trans h2) a
    simp only [Pi.add_apply] at this
    linear_combination (-1 : ZMod l.val) * this
  rcases hδ a with h0 | h0 <;> rcases hδ' a with h0' | h0' <;> rw [e1, h0, h0'] <;> simp

/-- A vertex set is connected when every vertex is reached from a base vertex by a chain inside it. -/
theorem connected_of_reach {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) (hv : v ∈ S)
    (h : ∀ w ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) v w) :
    (G.induce S).Connected := by
  have key : ∀ w, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) v w →
      ∀ hw : w ∈ S, (G.induce S).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro w hvw
    induction hvw with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hw
      refine (ih hbc.1).trans (SimpleGraph.Adj.reachable ?_)
      exact hbc.2.2
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun a b => (key a.1 (h a.1 a.2) a.2).symm.trans (key b.1 (h b.1 b.2) b.2), ⟨⟨v, hv⟩⟩⟩

/-- Every site of a path is reached from its start by steps between near sites of the path. -/
theorem path_reach {l : ℕ+} : ∀ (γ : List (Axis × Bool)) (x : Site l), ∀ y ∈ pathSites x γ,
    Relation.ReflTransGen (fun a b => a ∈ pathSites x γ ∧ b ∈ pathSites x γ ∧ Near a b) x y := by
  intro γ
  induction γ with
  | nil =>
    intro x y hy
    simp only [pathSites, Finset.mem_singleton] at hy
    rw [hy]
  | cons s rest ih =>
    intro x y hy
    obtain ⟨i, b⟩ := s
    cases b with
    | true =>
      simp only [pathSites, Finset.mem_insert] at hy ⊢
      rcases hy with rfl | hy
      · exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.head
          ⟨Or.inl rfl, Or.inr (pathSites_start _ _), near_add_single x i⟩ ?_
        exact Relation.ReflTransGen.mono (fun a b h => ⟨Or.inr h.1, Or.inr h.2.1, h.2.2⟩) _ _
          (ih _ y hy)
    | false =>
      simp only [pathSites, Finset.mem_insert] at hy ⊢
      rcases hy with rfl | hy
      · exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.head
          ⟨Or.inl rfl, Or.inr (pathSites_start _ _), near_sub_single x i⟩ ?_
        exact Relation.ReflTransGen.mono (fun a b h => ⟨Or.inr h.1, Or.inr h.2.1, h.2.2⟩) _ _
          (ih _ y hy)

/-- A plaquette set all of whose plaquettes are attached to the path, together with the sites of the
path, is a connected vertex set of the counting graph. -/
theorem layered_connected {l : ℕ+} (x : Site l) (γ : List (Axis × Bool)) (Q : Finset (Plaq l))
    (hQ : Good (pathLinks x γ) Q) :
    ((plaqGraph l).induce (layered (pathSites x γ) Q : Set (PVertex l))).Connected := by
  have site_reach : ∀ y ∈ pathSites x γ,
      Relation.ReflTransGen (fun a b : PVertex l =>
        a ∈ (layered (pathSites x γ) Q : Set (PVertex l)) ∧
        b ∈ (layered (pathSites x γ) Q : Set (PVertex l)) ∧ (plaqGraph l).Adj a b)
        (siteV x) (siteV y) := by
    intro y hy
    refine Relation.ReflTransGen.lift' siteV ?_ _ _ (path_reach γ x y hy)
    intro a b hab
    by_cases hne : a = b
    · subst hne; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Finset.mem_coe.mpr (siteV_mem_layered hab.1),
        Finset.mem_coe.mpr (siteV_mem_layered hab.2.1),
        plaqGraph_adj.mpr ⟨fun h => hne (siteV_injective h), hab.2.2⟩⟩
  refine connected_of_reach _ _ (siteV x)
    (Finset.mem_coe.mpr (siteV_mem_layered (pathSites_start x γ))) ?_
  intro w hw
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with h | h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p₀, hp₀, ⟨e, he, heL⟩, hch⟩ := hQ p hp
    have A := site_reach e.1 (pathLinks_base γ x e heL)
    refine A.trans (Relation.ReflTransGen.head
      ⟨Finset.mem_coe.mpr (siteV_mem_layered (pathLinks_base γ x e heL)),
        Finset.mem_coe.mpr (plaqV_mem_layered.mpr hp₀),
        plaqGraph_adj.mpr ⟨fun h => plaqV_ne_siteV _ _ h.symm, near_of_touch he⟩⟩ ?_)
    refine Relation.ReflTransGen.lift' plaqV ?_ _ _ hch
    intro a b hab
    by_cases hne : a = b
    · subst hne; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Finset.mem_coe.mpr (plaqV_mem_layered.mpr hab.1),
        Finset.mem_coe.mpr (plaqV_mem_layered.mpr hab.2.1),
        plaqGraph_adj.mpr ⟨fun h => hne (plaqV_injective h), near_of_share hab.2.2⟩⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact site_reach y hy

/-- **The count.** The number of sets of `m` plaquettes all attached to the path `γ` is at most the
number of connected vertex sets of size `m + #sites of γ` through the base point. -/
theorem good_card_le {l : ℕ+} (K : ℝ) (hK : AnimalBound (plaqGraph l) K) (x : Site l)
    (γ : List (Axis × Bool)) (m : ℕ) :
    (((Finset.univ.filter fun Q : Finset (Plaq l) =>
      Good (pathLinks x γ) Q ∧ Q.card = m).card : ℕ) : ℝ) ≤ K ^ (m + (pathSites x γ).card) := by
  refine le_trans (Nat.cast_le.mpr
    (Finset.card_le_card_of_injOn (layered (pathSites x γ)) ?_ ?_)) (hK (siteV x) _)
  · intro Q hQ
    obtain ⟨_, hgood, hcard⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hQ)
    refine Finset.mem_coe.mpr ?_
    simp only [animals, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨siteV_mem_layered (pathSites_start x γ),
      by rw [layered_card, hcard], layered_connected x γ Q hgood⟩
  · intro Q _ Q' _ h
    ext p
    rw [← plaqV_mem_layered (M := pathSites x γ), ← plaqV_mem_layered (M := pathSites x γ) (Q := Q')]
    rw [h]

/-! ## 6. The area law -/

theorem rectangle_length (i j : Axis) (R S : ℕ) : (rectangle i j R S).length = 2 * R + 2 * S := by
  simp [rectangle]
  omega

/-- The bound for a nondegenerate rectangle, with explicit constants. -/
theorem rectangle_bound (g : GaugeGroup) (hg : g.CentreActs) (K : ℝ) (hK1 : 1 ≤ K)
    (hK : ∀ l : ℕ+, AnimalBound (plaqGraph l) K)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (l : ℕ+) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 2) (hq : 4 * K ^ 5 * β ≤ 1 / 2)
    (i j : Axis) (hij : i ≠ j) (x : Site l) (R S : ℕ) (hR1 : 1 ≤ R) (hS1 : 1 ≤ S)
    (hR : 2 * R ≤ l.val) (hS : 2 * S ≤ l.val) :
    ‖∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l β haar‖ ≤
      2 * K * ((g.n + 1 : ℕ) : ℝ) * (4 * K ^ 5 * β) ^ (R * S) := by
  have hK0 : (0 : ℝ) ≤ K := by linarith
  set t := Real.exp (2 * β) - 1 with ht
  have ht0 : 0 ≤ t := by
    have := Real.add_one_le_exp (2 * β)
    linarith
  have ht4 : t ≤ 4 * β := by
    have h := Real.abs_exp_sub_one_le (x := 2 * β) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)] at h
    linarith
  set q₀ := K ^ 5 * t with hq₀
  have hq0 : 0 ≤ q₀ := by positivity
  have hq1 : q₀ ≤ 4 * K ^ 5 * β := by
    have := mul_le_mul_of_nonneg_left ht4 (pow_nonneg hK0 5)
    linarith
  have hq2 : q₀ ≤ 1 / 2 := hq1.trans hq
  set n1 := ((g.n + 1 : ℕ) : ℝ) with hn1
  have hn0 : 0 ≤ n1 := by positivity
  set γ := rectangle i j R S with hγ
  have hμ : (pathSites x γ).card ≤ 2 * R + 2 * S + 1 := by
    have := pathSites_card_le γ x
    rwa [hγ, rectangle_length] at this
  have hRS : R + S ≤ 2 * (R * S) := by
    obtain ⟨R', rfl⟩ := Nat.exists_eq_add_of_le hR1
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hS1
    nlinarith
  set N := Fintype.card (Plaq l) with hN
  set 𝒢 := Finset.univ.filter (Good (pathLinks x γ)) with h𝒢
  set 𝒢' := 𝒢.filter (fun Q : Finset (Plaq l) => R * S ≤ Q.card) with h𝒢'
  have hE : ∀ m ∈ Finset.Ico (R * S) (N + 1),
      ∑ Q ∈ 𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m), n1 * t ^ Q.card ≤
        n1 * K * q₀ ^ m := by
    intro m hm
    have hm1 : R * S ≤ m := (Finset.mem_Ico.mp hm).1
    have e1 : ∑ Q ∈ 𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m), n1 * t ^ Q.card =
        ((𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m)).card : ℝ) * (n1 * t ^ m) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [(Finset.mem_filter.mp hQ).2]
    have hsub : 𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m) ⊆
        Finset.univ.filter (fun Q : Finset (Plaq l) => Good (pathLinks x γ) Q ∧ Q.card = m) := by
      intro Q hQ
      simp only [h𝒢', h𝒢, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact ⟨hQ.1.1, hQ.2⟩
    have e2 : ((𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m)).card : ℝ) ≤
        K ^ (m + (4 * m + 1)) :=
      calc ((𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m)).card : ℝ)
          ≤ ((Finset.univ.filter (fun Q : Finset (Plaq l) =>
              Good (pathLinks x γ) Q ∧ Q.card = m)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ K ^ (m + (pathSites x γ).card) := good_card_le K (hK l) x γ m
        _ ≤ K ^ (m + (4 * m + 1)) := pow_le_pow_right₀ hK1 (by omega)
    have e3 : K ^ (m + (4 * m + 1)) = K * (K ^ 5) ^ m := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    rw [e1]
    calc ((𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m)).card : ℝ) * (n1 * t ^ m)
        ≤ K ^ (m + (4 * m + 1)) * (n1 * t ^ m) :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = n1 * K * q₀ ^ m := by rw [e3, hq₀, mul_pow]; ring
  have hgeom : ∑ m ∈ Finset.Ico (R * S) (N + 1), q₀ ^ m ≤ 2 * q₀ ^ (R * S) := by
    refine (geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hq0 (R * S)]
  calc ‖∫ U, (holonomy U x γ).1.1.trace ∂wilsonLaw g l β haar‖
      ≤ ∑ Q ∈ 𝒢, ‖loopTerm g l β haar x γ Q‖ := ratio_bound g l hβ haar x γ
    _ = ∑ Q ∈ 𝒢', ‖loopTerm g l β haar x γ Q‖ := by
        refine (Finset.sum_filter_of_ne fun Q _ hne => ?_).symm
        by_contra hlt
        exact hne (by
          rw [loopTerm_eq_zero_of_card_lt g hg l β haar i j hij x R S hR hS Q (not_le.mp hlt),
            norm_zero])
    _ ≤ ∑ Q ∈ 𝒢', n1 * t ^ Q.card :=
        Finset.sum_le_sum fun Q _ => loopTerm_norm_le g l hβ haar x γ Q
    _ = ∑ m ∈ Finset.Ico (R * S) (N + 1),
          ∑ Q ∈ 𝒢'.filter (fun Q : Finset (Plaq l) => Q.card = m), n1 * t ^ Q.card :=
        (Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_Ico.mpr
          ⟨(Finset.mem_filter.mp hQ).2, Nat.lt_succ_of_le (by
            rw [hN, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _))⟩) _).symm
    _ ≤ ∑ m ∈ Finset.Ico (R * S) (N + 1), n1 * K * q₀ ^ m := Finset.sum_le_sum hE
    _ = n1 * K * ∑ m ∈ Finset.Ico (R * S) (N + 1), q₀ ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ n1 * K * (2 * q₀ ^ (R * S)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ n1 * K * (2 * (4 * K ^ 5 * β) ^ (R * S)) := by
        have := pow_le_pow_left₀ hq0 hq1 (R * S)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * K * n1 * (4 * K ^ 5 * β) ^ (R * S) := by ring

/-- The bound with explicit constants, uniform in the group: for `K₁ ≥ 1` bounding the animals of
`plaqGraph`, `0 ≤ β ≤ min (1/2) (1 / (8 K₁⁵))`, `2R ≤ l`, `2S ≤ l`:
`|⟨tr hol⟩| ≤ 2 K₁ (n + 1) (4 K₁⁵ β)^(R S)`. -/
theorem area_bound_of_animals (K₁ : ℝ) (hK1 : 1 ≤ K₁)
    (hK : ∀ l : ℕ+, AnimalBound (plaqGraph l) K₁) (g : GaugeGroup) (hg : g.CentreActs)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (l : ℕ+) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ min (1 / 2) (1 / (8 * K₁ ^ 5)))
    (i j : Axis) (hij : i ≠ j) (x : Site l) (R S : ℕ) (hR : 2 * R ≤ l.val) (hS : 2 * S ≤ l.val) :
    ‖∫ U, (holonomy U x (rectangle i j R S)).1.1.trace ∂wilsonLaw g l β haar‖ ≤
      2 * K₁ * ((g.n + 1 : ℕ) : ℝ) * (4 * K₁ ^ 5 * β) ^ (R * S) := by
  have hpos : 0 < K₁ := by linarith
  have hn1 : (1 : ℝ) ≤ ((g.n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le g.n)
  by_cases hRS : R * S = 0
  · rw [hRS, pow_zero, mul_one]
    refine (loop_expectation_norm_le g l β haar x _).trans ?_
    nlinarith
  · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr fun h => hRS (by rw [h, zero_mul])
    have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr fun h => hRS (by rw [h, mul_zero])
    have hβ1 : β ≤ 1 / 2 := h1.trans (min_le_left _ _)
    have hq : 4 * K₁ ^ 5 * β ≤ 1 / 2 := by
      have h2 := h1.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    exact rectangle_bound g hg K₁ hK1 hK haar l β h0 hβ1 hq i j hij x R S hR1 hS1 hR hS

theorem animalBound_max {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℝ) (hK : AnimalBound G K) :
    AnimalBound G (max |K| 1) := fun v n =>
  (hK v n).trans ((le_abs_self _).trans (by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n))

/-- **The uniform strong-coupling area law, from the count of lattice animals**: the constants
`β₀ = min (1/2) (1 / (8 K₁⁵))`, `c = 4 K₁⁵`, `2 K₁` (`K₁ = max |K| 1`) do not depend on the group. -/
theorem uniformAreaLaw_of_animals (K : ℝ) (hK : ∀ l : ℕ+, AnimalBound (plaqGraph l) K) :
    UniformAreaLaw := by
  have hK1 : (1 : ℝ) ≤ max |K| 1 := le_max_right _ _
  have hpos : (0 : ℝ) < max |K| 1 := by linarith
  refine ⟨min (1 / 2) (1 / (8 * (max |K| 1) ^ 5)), 4 * (max |K| 1) ^ 5, 2 * max |K| 1,
    lt_min (by norm_num) (by positivity), by positivity, by positivity, ?_⟩
  intro g hg haar _ _ l β h0 h1 i j hij x R S hR hS
  exact area_bound_of_animals _ hK1 (fun l => animalBound_max _ K (hK l)) g hg haar l β h0 h1
    i j hij x R S hR hS

/-- **The strong-coupling area law, from the count of lattice animals.** If the number of connected
vertex sets of size `n` through a vertex of `plaqGraph l` is at most `K ^ n`, uniformly in `l`, then
every gauge group whose centre acts nontrivially obeys the area law at small `β ≥ 0`. -/
theorem areaLawFor_of_animals (g : GaugeGroup) (hg : g.CentreActs) (K : ℝ)
    (hK : ∀ l : ℕ+, AnimalBound (plaqGraph l) K) : AreaLawFor g :=
  (uniformAreaLaw_of_animals K hK).areaLaw g hg

end YangMills.Strong
