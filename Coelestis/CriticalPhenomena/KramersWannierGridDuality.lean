import CoelestisShared.CriticalPhenomena.KramersWannierGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Coelestis.CriticalPhenomena.KramersWannier
import Coelestis.CriticalPhenomena.IsingJointLimit

/-!
# Kramers–Wannier duality on the finite square grid (CP-04)

**Model.** For a finite multigraph with vertex set `V` and edge labels `E`, each edge `e`
joining `src e` and `tgt e` (loops and parallel edges allowed), the zero-field Ising
partition function at dimensionless coupling `K = βJ` is
`Z(K) = Σ_σ exp(K Σ_e s(σ_{src e}) s(σ_{tgt e}))`, where a spin is `σ_v ∈ ZMod 2` and
`s(x) = (−1)^x` (`kwSpin`). An edge set `A` is *even* when every vertex meets an even number
of its edges (`IsEvenEdgeSet`).

**Version.** The primal graph is the free-boundary square grid with `(m+1) × (n+1)` vertices
`Fin (m+1) × Fin (n+1)`, `m (n+1)` horizontal and `(m+1) n` vertical nearest-neighbour edges
(`sqGridSrc`, `sqGridTgt`). Its `m n` unit squares together with one outer face (`none`) form the
vertex set of the planar dual multigraph: each grid edge `e` becomes a dual edge joining the two
faces on its sides (`sqGridFaceA`, `sqGridFaceB`); boundary edges join a unit square to the outer
face. The dual model `Z*(L)` is the Ising model on this dual multigraph (all face spins free,
including the outer one).

**What is derived.**
1. High-temperature expansion on any finite multigraph,
   `Z(K) = 2^{|V|} cosh(K)^{|E|} Σ_{A even} tanh(K)^{|A|}`, from
   `e^{K s} = cosh K (1 + s tanh K)` and the vanishing of spin sums over odd vertices.
2. Low-temperature form `Z(L) = e^{L|E|} Σ_σ e^{−2L |D(σ)|}`, `D(σ)` the set of edges whose
   ends disagree. On the grid, `τ ↦ D(τ)` maps face configurations with the outer spin fixed to `0`
   bijectively onto the even edge sets of the primal grid (`sqGrid_disagreeEdges_bijOn`): domain
   walls are even (each vertex is surrounded by four faces), the outer-face normalization fixes
   the configuration (column reconstruction), and every even set is a domain-wall set
   (parity of cuts along columns). Hence `Z*(L) = 2 e^{L|E|} Σ_{A even} e^{−2L|A|}`.
3. Exact finite duality: if `tanh K = e^{−2L}` then
   `2 e^{L|E|} Z(K) = 2^{|V|} cosh(K)^{|E|} Z*(L)`; for `K > 0` the closed-form dual coupling
   `L = K*` of `Coelestis.CriticalPhenomena.KramersWannier` satisfies this.
4. Thermodynamic limit: comparing free with periodic boundary conditions (at most `2(N+1)|K|`
   in `log Z`) and using the proved joint limit of the periodic pressure
   (`ising_joint_thermodynamic_limit`, CP-05 drafts), the per-site free energy
   `f(K) = lim log Z_{N×N}(K)/(N+1)²` exists for every real `K` (`sqGridFreeEnergy`). It obeys
   `log 2 ≤ f(K) ≤ log 2 + 2K` for `K ≥ 0`, is convex in `K` (Hölder), and the dual models have
   the same limit.
5. Duality of the free energy: the dual model of the `(N+1)²`-face grid differs from the Ising
   model on the `(N+1) × (N+1)`-vertex grid by at most `e^{±4(N+1)L}` and a factor `2`, hence
   `f(K) = f(K*) + log sinh 2K` for `K > 0`. Any function with this property is `C^k` at `K` iff
   at `K*` (any `k`, including analyticity), so if `f` fails to be `C^k` at exactly one positive
   coupling `K_c`, then `K_c = K_c*`, i.e. `sinh 2K_c = 1`, `K_c = ½ log(1 + √2)`. The versions
   with an assumed limit (`hLim`) are kept alongside the unconditional ones.

6. With the Onsager integral or the finite-width transfer spectrum as input, the pressure
   fails to be `C²` exactly at the self-dual point. Away from this point the dispersion is
   smooth on the compact momentum interval. At the point, the excess over the smooth log
   term has a local minimum. A quadratic upper bound there would contradict a logarithmic
   lower bound from the low-momentum modes.

**Scope.** The classical Kramers–Wannier argument uses `hSing` for arbitrary `k`. The separate
Onsager argument for `k = 2` still requires the finite-width spectral identity. Fields,
anisotropic couplings and other lattices are outside the scope.

Catalogue id: CP-04. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Finset Filter Topology

namespace Coelestis.CriticalPhenomena

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem spin_zero : kwSpin 0 = 1 := by simp [kwSpin]

private theorem spin_one : kwSpin 1 = -1 := by simp [kwSpin]

private theorem spin_add (a b : ZMod 2) : kwSpin (a + b) = kwSpin a * kwSpin b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [spin_zero, spin_one, zmod2_one_add_one]

private theorem exp_mul_spin (K : ℝ) (x : ZMod 2) :
    Real.exp (K * kwSpin x) = Real.cosh K * (1 + kwSpin x * Real.tanh K) := by
  have hc := (Real.cosh_pos K).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases zmod2_cases x with rfl | rfl
  · rw [spin_zero, mul_one, one_mul, ← Real.cosh_add_sinh]; field_simp
  · rw [spin_one, mul_neg_one, ← Real.cosh_sub_sinh]; field_simp; ring

private theorem sum_spin_pow (d : ℕ) : ∑ x : ZMod 2, kwSpin x ^ d = if Even d then 2 else 0 := by
  have hUniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hUniv, sum_pair (by decide), spin_zero, spin_one, one_pow]
  split_ifs with hd
  · rw [hd.neg_one_pow]; norm_num
  · rw [Nat.not_even_iff_odd] at hd
    rw [hd.neg_one_pow]; norm_num

private theorem spin_mul_spin_eq (a b : ZMod 2) :
    kwSpin a * kwSpin b = 1 - 2 * (if a ≠ b then 1 else 0) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    norm_num [spin_zero, spin_one]

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]

private theorem mem_disagreeEdges (src tgt : E → V) (σ : V → ZMod 2) (e : E) :
    e ∈ disagreeEdges src tgt σ ↔ σ (src e) ≠ σ (tgt e) := by
  simp [disagreeEdges]

private theorem prod_spin_src (A : Finset E) (g : E → V) (σ : V → ZMod 2) :
    ∏ e ∈ A, kwSpin (σ (g e)) = ∏ v, kwSpin (σ v) ^ (A.filter fun e => g e = v).card := by
  rw [← prod_fiberwise' A g (fun v => kwSpin (σ v))]
  refine prod_congr rfl fun v _ => ?_
  exact prod_const _

private theorem sum_prod_spin (src tgt : E → V) (A : Finset E) :
    ∑ σ : V → ZMod 2, ∏ e ∈ A, kwSpin (σ (src e)) * kwSpin (σ (tgt e)) =
      if IsEvenEdgeSet src tgt A then 2 ^ Fintype.card V else 0 := by
  have hProd : ∀ σ : V → ZMod 2, ∏ e ∈ A, kwSpin (σ (src e)) * kwSpin (σ (tgt e)) =
      ∏ v, kwSpin (σ v) ^ edgeDegree src tgt A v := by
    intro σ
    rw [prod_mul_distrib, prod_spin_src, prod_spin_src, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    rw [edgeDegree, pow_add]
  simp_rw [hProd]
  rw [← Fintype.prod_sum (fun v (x : ZMod 2) => kwSpin x ^ edgeDegree src tgt A v)]
  simp_rw [sum_spin_pow]
  by_cases hEven : IsEvenEdgeSet src tgt A
  · rw [if_pos hEven]
    rw [prod_congr rfl fun v _ => if_pos (hEven v)]
    simp
  · rw [if_neg hEven]
    unfold IsEvenEdgeSet at hEven
    push_neg at hEven
    obtain ⟨v, hv⟩ := hEven
    exact prod_eq_zero (mem_univ v) (if_neg (Nat.not_even_iff_odd.mpr hv))

/-- **High-temperature expansion** on any finite multigraph. -/
theorem multigraphIsingPartition_highTemperature (src tgt : E → V) (K : ℝ) :
    multigraphIsingPartition src tgt K =
      2 ^ Fintype.card V * Real.cosh K ^ Fintype.card E *
        ∑ A ∈ evenEdgeSets src tgt, Real.tanh K ^ A.card := by
  have hTerm : ∀ σ : V → ZMod 2,
      Real.exp (K * ∑ e, kwSpin (σ (src e)) * kwSpin (σ (tgt e))) =
        Real.cosh K ^ Fintype.card E *
          ∑ A ∈ (univ : Finset E).powerset,
            Real.tanh K ^ A.card * ∏ e ∈ A, kwSpin (σ (src e)) * kwSpin (σ (tgt e)) := by
    intro σ
    rw [mul_sum, Real.exp_sum]
    simp_rw [← spin_add, exp_mul_spin]
    rw [prod_mul_distrib, prod_const, card_univ, prod_one_add]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, prod_const, mul_comm]
  unfold multigraphIsingPartition
  simp_rw [hTerm]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, sum_prod_spin]
  rw [evenEdgeSets, sum_filter, mul_comm (2 ^ Fintype.card V : ℝ), mul_assoc, mul_sum]
  rw [mul_sum, mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

/-- **Low-temperature (domain-wall) form** of the Ising partition function. -/
theorem multigraphIsingPartition_lowTemperature (src tgt : E → V) (L : ℝ) :
    multigraphIsingPartition src tgt L =
      Real.exp (L * Fintype.card E) *
        ∑ σ : V → ZMod 2, Real.exp (-2 * L) ^ (disagreeEdges src tgt σ).card := by
  unfold multigraphIsingPartition
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hSum : ∑ e, kwSpin (σ (src e)) * kwSpin (σ (tgt e)) =
      (Fintype.card E : ℝ) - 2 * ((disagreeEdges src tgt σ).card : ℝ) := by
    simp_rw [spin_mul_spin_eq]
    rw [sum_sub_distrib, ← mul_sum, disagreeEdges, card_filter]
    simp
  rw [hSum, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

/-- Flipping every kwSpin leaves the disagreement set unchanged, so the sum over all
configurations is twice the sum with one kwSpin pinned to `0`. -/
private theorem sum_disagree_pin (src tgt : E → V) (o : V) (g : Finset E → ℝ) :
    ∑ σ : V → ZMod 2, g (disagreeEdges src tgt σ) =
      2 * ∑ σ ∈ univ.filter (fun σ : V → ZMod 2 => σ o = 0), g (disagreeEdges src tgt σ) := by
  rw [← sum_filter_add_sum_filter_not univ (fun σ : V → ZMod 2 => σ o = 0), two_mul]
  congr 1
  symm
  have hTwo : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
  have hFlip : ∀ σ : V → ZMod 2, disagreeEdges src tgt (σ + 1) = disagreeEdges src tgt σ := by
    intro σ; ext e; simp [disagreeEdges]
  refine sum_nbij' (fun σ => σ + 1) (fun σ => σ + 1) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp only [Pi.add_apply, Pi.one_apply, hσ]; decide
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp only [Pi.add_apply, Pi.one_apply]
    rcases zmod2_cases (σ o) with h | h
    · exact absurd h hσ
    · rw [h]; exact zmod2_one_add_one
  · intro σ _; funext v; simp [hTwo]
  · intro σ _; funext v; simp [hTwo]
  · intro σ _; rw [hFlip]


/-- **Low-temperature expansion of a dual model.** -/
theorem multigraphIsingPartition_dual_of_bijection (src tgt : E → V) (fa fb : E → F) (o : F)
    (hEven : ∀ τ : F → ZMod 2, IsEvenEdgeSet src tgt (disagreeEdges fa fb τ))
    (hInj : ∀ τ τ' : F → ZMod 2, τ o = 0 → τ' o = 0 →
      disagreeEdges fa fb τ = disagreeEdges fa fb τ' → τ = τ')
    (hSurj : ∀ A, IsEvenEdgeSet src tgt A →
      ∃ τ : F → ZMod 2, τ o = 0 ∧ disagreeEdges fa fb τ = A)
    (L : ℝ) :
    multigraphIsingPartition fa fb L =
      2 * Real.exp (L * Fintype.card E) *
        ∑ A ∈ evenEdgeSets src tgt, Real.exp (-2 * L) ^ A.card := by
  rw [multigraphIsingPartition_lowTemperature,
    sum_disagree_pin fa fb o (fun A => Real.exp (-2 * L) ^ A.card)]
  rw [mul_comm 2 (Real.exp _), mul_assoc]
  congr 2
  refine sum_bij (fun τ _ => disagreeEdges fa fb τ) ?_ ?_ ?_ ?_
  · intro τ _
    simp only [evenEdgeSets, mem_filter, mem_powerset, subset_univ, true_and]
    exact hEven τ
  · intro τ hτ τ' hτ' hEq
    simp only [mem_filter, mem_univ, true_and] at hτ hτ'
    exact hInj τ τ' hτ hτ' hEq
  · intro A hA
    simp only [evenEdgeSets, mem_filter, mem_powerset, subset_univ, true_and] at hA
    obtain ⟨τ, hτ, rfl⟩ := hSurj A hA
    exact ⟨τ, by simp [hτ], rfl⟩
  · intro τ _; rfl

/-- **Kramers–Wannier duality** for a graph and a dual graph whose disagreement sets
are exactly the even subgraphs. -/
theorem multigraphIsingPartition_duality_of_bijection (src tgt : E → V) (fa fb : E → F) (o : F)
    (hEven : ∀ τ : F → ZMod 2, IsEvenEdgeSet src tgt (disagreeEdges fa fb τ))
    (hInj : ∀ τ τ' : F → ZMod 2, τ o = 0 → τ' o = 0 →
      disagreeEdges fa fb τ = disagreeEdges fa fb τ' → τ = τ')
    (hSurj : ∀ A, IsEvenEdgeSet src tgt A →
      ∃ τ : F → ZMod 2, τ o = 0 ∧ disagreeEdges fa fb τ = A)
    {K L : ℝ} (hDual : Real.tanh K = Real.exp (-2 * L)) :
    2 * Real.exp (L * Fintype.card E) * multigraphIsingPartition src tgt K =
      2 ^ Fintype.card V * Real.cosh K ^ Fintype.card E * multigraphIsingPartition fa fb L := by
  rw [multigraphIsingPartition_highTemperature,
    multigraphIsingPartition_dual_of_bijection src tgt fa fb o hEven hInj hSurj, hDual]
  ring

/-! ### The square grid -/

section Grid

variable (m n : ℕ)

/-- Indicator of the horizontal edge from `(x - 1, y)` to `(x, y)` (zero off the grid). -/
private def hX (A : Finset (SqGridEdge m n)) : ℕ → ℕ → ZMod 2
  | 0, _ => 0
  | x + 1, y => if h : x < m ∧ y < n + 1 then
      (if (Sum.inl (⟨x, h.1⟩, ⟨y, h.2⟩) : SqGridEdge m n) ∈ A then 1 else 0) else 0

/-- Indicator of the vertical edge from `(x, y - 1)` to `(x, y)` (zero off the grid). -/
private def vY (A : Finset (SqGridEdge m n)) : ℕ → ℕ → ZMod 2
  | _, 0 => 0
  | x, y + 1 => if h : x < m + 1 ∧ y < n then
      (if (Sum.inr (⟨x, h.1⟩, ⟨y, h.2⟩) : SqGridEdge m n) ∈ A then 1 else 0) else 0

/-- Column reconstruction of face spins from an edge set. -/
private def recon (A : Finset (SqGridEdge m n)) : SqGridFace m n → ZMod 2
  | none => 0
  | some p => ∑ y ∈ range ((p.2 : ℕ) + 1), hX m n A ((p.1 : ℕ) + 1) y

variable {m n}

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private theorem zmod2_two : (2 : ZMod 2) = 0 := by decide

private theorem ite_ne_eq_add (a b : ZMod 2) : (if a ≠ b then (1 : ZMod 2) else 0) = a + b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

private theorem ne_add_ite_iff (a : ZMod 2) (p : Prop) [Decidable p] :
    a ≠ a + (if p then 1 else 0) ↔ p := by
  by_cases hp : p
  · simp only [hp, if_true, true_iff]
    rcases zmod2_cases a with rfl | rfl <;> decide
  · simp [hp]

private theorem faceAt_eq_none {x y : ℕ} (h : ¬(0 < x ∧ x ≤ m ∧ 0 < y ∧ y ≤ n)) :
    sqFaceAt m n x y = none := by
  rcases x with _ | x
  · rfl
  rcases y with _ | y
  · rfl
  rw [sqFaceAt, dif_neg (by omega)]

private theorem faceAt_succ_succ (p : Fin m × Fin n) :
    sqFaceAt m n ((p.1 : ℕ) + 1) ((p.2 : ℕ) + 1) = some p := by
  rw [sqFaceAt, dif_pos ⟨p.1.isLt, p.2.isLt⟩]

private theorem hX_inl (A : Finset (SqGridEdge m n)) (p : Fin m × Fin (n + 1)) :
    hX m n A ((p.1 : ℕ) + 1) p.2 = if (Sum.inl p : SqGridEdge m n) ∈ A then 1 else 0 := by
  rw [hX, dif_pos ⟨p.1.isLt, p.2.isLt⟩]

private theorem vY_inr (A : Finset (SqGridEdge m n)) (p : Fin (m + 1) × Fin n) :
    vY m n A p.1 ((p.2 : ℕ) + 1) = if (Sum.inr p : SqGridEdge m n) ∈ A then 1 else 0 := by
  rw [vY, dif_pos ⟨p.1.isLt, p.2.isLt⟩]

private theorem hX_eq_zero {A : Finset (SqGridEdge m n)} {x y : ℕ} (h : ¬(0 < x ∧ x ≤ m ∧ y ≤ n)) :
    hX m n A x y = 0 := by
  rcases x with _ | x
  · rfl
  rw [hX, dif_neg (by omega)]

private theorem vY_eq_zero {A : Finset (SqGridEdge m n)} {x y : ℕ} (h : ¬(x ≤ m ∧ 0 < y ∧ y ≤ n)) :
    vY m n A x y = 0 := by
  rcases y with _ | y
  · rfl
  rw [vY, dif_neg (by omega)]

private theorem card_filter_zmod {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (p : α → Prop)
    [DecidablePred p] :
    ((A.filter p).card : ZMod 2) = ∑ e, if e ∈ A ∧ p e then 1 else 0 := by
  rw [card_filter, Nat.cast_sum,
    ← Finset.sum_subset (subset_univ A) (fun e _ he => by simp [he])]
  refine sum_congr rfl fun e he => ?_
  by_cases hp : p e <;> simp [he, hp]

/-- Sum of indicators of a single grid position. -/
private theorem sum_single_pos {k l : ℕ} (P : Fin k × Fin l → Prop) [DecidablePred P] (x y : ℕ) :
    (∑ q : Fin k × Fin l, if P q ∧ (q.1 : ℕ) = x ∧ (q.2 : ℕ) = y then (1 : ZMod 2) else 0) =
      if h : x < k ∧ y < l then (if P (⟨x, h.1⟩, ⟨y, h.2⟩) then 1 else 0) else 0 := by
  by_cases h : x < k ∧ y < l
  · rw [dif_pos h, Finset.sum_eq_single ((⟨x, h.1⟩, ⟨y, h.2⟩) : Fin k × Fin l)]
    · simp only [and_self, and_true]
    · intro q _ hq
      rw [if_neg]
      rintro ⟨_, h1, h2⟩
      apply hq
      ext <;> simp [h1, h2]
    · simp
  · rw [dif_neg h]
    refine sum_eq_zero fun q _ => if_neg ?_
    rintro ⟨_, h1, h2⟩
    exact h ⟨h1 ▸ q.1.isLt, h2 ▸ q.2.isLt⟩

private theorem src_count (A : Finset (SqGridEdge m n)) (a : Fin (m + 1)) (b : Fin (n + 1)) :
    ((A.filter fun e => sqGridSrc m n e = (a, b)).card : ZMod 2) =
      hX m n A ((a : ℕ) + 1) b + vY m n A a ((b : ℕ) + 1) := by
  rw [card_filter_zmod, Fintype.sum_sum_type]
  congr 1
  · have := sum_single_pos (fun q : Fin m × Fin (n + 1) => (Sum.inl q : SqGridEdge m n) ∈ A) a b
    simp only [hX]
    rw [← this]
    refine sum_congr rfl fun q _ => ?_
    simp only [sqGridSrc, Prod.mk.injEq, Fin.ext_iff, Fin.coe_castSucc]
  · have := sum_single_pos (fun q : Fin (m + 1) × Fin n => (Sum.inr q : SqGridEdge m n) ∈ A) a b
    simp only [vY]
    rw [← this]
    refine sum_congr rfl fun q _ => ?_
    simp only [sqGridSrc, Prod.mk.injEq, Fin.ext_iff, Fin.coe_castSucc]

private theorem tgt_count (A : Finset (SqGridEdge m n)) (a : Fin (m + 1)) (b : Fin (n + 1)) :
    ((A.filter fun e => sqGridTgt m n e = (a, b)).card : ZMod 2) =
      hX m n A a b + vY m n A a b := by
  rw [card_filter_zmod, Fintype.sum_sum_type]
  congr 1
  · rcases a with ⟨_ | a, ha⟩
    · refine sum_eq_zero fun q _ => if_neg ?_
      rintro ⟨_, htgt⟩
      simp [sqGridTgt, Prod.mk.injEq, Fin.ext_iff] at htgt
    · have := sum_single_pos (fun q : Fin m × Fin (n + 1) => (Sum.inl q : SqGridEdge m n) ∈ A) a b
      simp only [hX]
      rw [← this]
      refine sum_congr rfl fun q _ => ?_
      simp only [sqGridTgt, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Nat.add_right_cancel_iff]
  · rcases b with ⟨_ | b, hb⟩
    · refine sum_eq_zero fun q _ => if_neg ?_
      rintro ⟨_, htgt⟩
      simp [sqGridTgt, Prod.mk.injEq, Fin.ext_iff] at htgt
    · have := sum_single_pos (fun q : Fin (m + 1) × Fin n => (Sum.inr q : SqGridEdge m n) ∈ A) a b
      simp only [vY]
      rw [← this]
      refine sum_congr rfl fun q _ => ?_
      simp only [sqGridTgt, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Nat.add_right_cancel_iff]

/-- Local form of the edgeDegree on the grid, modulo 2. -/
private theorem degree_grid (A : Finset (SqGridEdge m n)) (a : Fin (m + 1)) (b : Fin (n + 1)) :
    (edgeDegree (sqGridSrc m n) (sqGridTgt m n) A (a, b) : ZMod 2) =
      hX m n A a b + hX m n A ((a : ℕ) + 1) b + vY m n A a b + vY m n A a ((b : ℕ) + 1) := by
  rw [edgeDegree, Nat.cast_add, src_count, tgt_count]
  ring


private theorem hX_disagree (τ : SqGridFace m n → ZMod 2) (x y : ℕ) :
    hX m n (disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ) x y =
      τ (sqFaceAt m n x y) + τ (sqFaceAt m n x (y + 1)) := by
  rcases x with _ | x
  · rw [faceAt_eq_none (by omega), faceAt_eq_none (by omega), zmod2_add_self]; rfl
  by_cases h : x < m ∧ y < n + 1
  · rw [hX, dif_pos h]
    simp only [mem_disagreeEdges, sqGridFaceA, sqGridFaceB, Fin.val_mk]
    exact ite_ne_eq_add _ _
  · rw [hX, dif_neg h, faceAt_eq_none (by omega), faceAt_eq_none (by omega), zmod2_add_self]

private theorem vY_disagree (τ : SqGridFace m n → ZMod 2) (x y : ℕ) :
    vY m n (disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ) x y =
      τ (sqFaceAt m n x y) + τ (sqFaceAt m n (x + 1) y) := by
  rcases y with _ | y
  · rw [faceAt_eq_none (by omega), faceAt_eq_none (by omega), zmod2_add_self]; rfl
  by_cases h : x < m + 1 ∧ y < n
  · rw [vY, dif_pos h]
    simp only [mem_disagreeEdges, sqGridFaceA, sqGridFaceB, Fin.val_mk]
    exact ite_ne_eq_add _ _
  · rw [vY, dif_neg h, faceAt_eq_none (by omega), faceAt_eq_none (by omega), zmod2_add_self]

/-- Every domain-wall set of face spins is an even subgraph of the grid. -/
private theorem grid_disagree_even (τ : SqGridFace m n → ZMod 2) :
    IsEvenEdgeSet (sqGridSrc m n) (sqGridTgt m n)
      (disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ) := by
  rintro ⟨a, b⟩
  rw [← ZMod.natCast_eq_zero_iff_even, degree_grid, hX_disagree, hX_disagree, vY_disagree,
    vY_disagree]
  linear_combination (τ (sqFaceAt m n a b) + τ (sqFaceAt m n a ((b : ℕ) + 1)) +
    τ (sqFaceAt m n ((a : ℕ) + 1) b) + τ (sqFaceAt m n ((a : ℕ) + 1) ((b : ℕ) + 1))) * zmod2_two

private theorem sum_range_tele (g : ℕ → ZMod 2) (N : ℕ) :
    ∑ y ∈ range N, (g y + g (y + 1)) = g 0 + g N := by
  induction N with
  | zero => simp [zmod2_add_self]
  | succ N ih =>
    rw [sum_range_succ, ih]
    linear_combination g N * zmod2_two

private theorem recon_disagree (τ : SqGridFace m n → ZMod 2) (hτ : τ none = 0) :
    recon m n (disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ) = τ := by
  funext f
  rcases f with _ | p
  · simp [recon, hτ]
  · simp only [recon]
    simp_rw [hX_disagree]
    rw [sum_range_tele (fun y => τ (sqFaceAt m n ((p.1 : ℕ) + 1) y)) ((p.2 : ℕ) + 1)]
    rw [faceAt_eq_none (x := (p.1 : ℕ) + 1) (y := 0) (by omega), hτ, zero_add, faceAt_succ_succ]

private theorem grid_disagree_injective (τ τ' : SqGridFace m n → ZMod 2) (hτ : τ none = 0)
    (hτ' : τ' none = 0)
    (hEq : disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ =
      disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ') :
    τ = τ' := by
  rw [← recon_disagree τ hτ, ← recon_disagree τ' hτ', hEq]

section Surjective

variable {A : Finset (SqGridEdge m n)} (hA : IsEvenEdgeSet (sqGridSrc m n) (sqGridTgt m n) A)
include hA

private theorem grid_vertex_parity {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    hX m n A a b + hX m n A (a + 1) b + vY m n A a b + vY m n A a (b + 1) = 0 := by
  have h := hA (⟨a, by omega⟩, ⟨b, by omega⟩)
  rw [← ZMod.natCast_eq_zero_iff_even, degree_grid] at h
  simpa using h

private theorem grid_cut_parity {a : ℕ} (ha : a ≤ m) : ∀ y, y ≤ n + 1 →
    ∑ y' ∈ range y, hX m n A a y' + ∑ y' ∈ range y, hX m n A (a + 1) y' + vY m n A a y = 0 := by
  intro y
  induction y with
  | zero => intro _; simp [vY]
  | succ y ih =>
    intro hy
    rw [sum_range_succ, sum_range_succ]
    have d := grid_vertex_parity hA ha (by omega : y ≤ n)
    have i := ih (by omega)
    linear_combination i + d - vY m n A a y * zmod2_two

private theorem grid_column_parity : ∀ a, a ≤ m + 1 → ∑ y' ∈ range (n + 1), hX m n A a y' = 0 := by
  intro a
  induction a with
  | zero => intro _; simp [hX]
  | succ a ih =>
    intro ha
    have c := grid_cut_parity hA (a := a) (by omega) (n + 1) le_rfl
    have hv : vY m n A a (n + 1) = 0 := vY_eq_zero (by omega)
    have i := ih (by omega)
    linear_combination c - i - hv

private theorem recon_faceAt {x y : ℕ} (hx : x ≤ m + 1) (hy : y ≤ n + 1) :
    recon m n A (sqFaceAt m n x y) = ∑ y' ∈ range y, hX m n A x y' := by
  by_cases h : 0 < x ∧ x ≤ m ∧ 0 < y ∧ y ≤ n
  · obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rw [sqFaceAt, dif_pos (by omega)]
    rfl
  · rw [faceAt_eq_none h]
    show (0 : ZMod 2) = _
    rcases (by omega : x = 0 ∨ x = m + 1 ∨ y = 0 ∨ y = n + 1) with rfl | rfl | rfl | rfl
    · exact (sum_eq_zero fun _ _ => rfl).symm
    · exact (sum_eq_zero fun _ _ => hX_eq_zero (by omega)).symm
    · simp
    · exact (grid_column_parity hA x hx).symm

private theorem disagree_recon : disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) (recon m n A) = A := by
  ext e
  rcases e with p | p
  · simp only [mem_disagreeEdges, sqGridFaceA, sqGridFaceB]
    have h1 := p.1.isLt; have h2 := p.2.isLt
    rw [recon_faceAt hA (x := (p.1 : ℕ) + 1) (y := p.2) (by omega) (by omega),
      recon_faceAt hA (x := (p.1 : ℕ) + 1) (y := (p.2 : ℕ) + 1) (by omega) (by omega),
      sum_range_succ, hX_inl]
    exact ne_add_ite_iff _ _
  · simp only [mem_disagreeEdges, sqGridFaceA, sqGridFaceB]
    have h1 := p.1.isLt; have h2 := p.2.isLt
    rw [recon_faceAt hA (x := (p.1 : ℕ)) (y := (p.2 : ℕ) + 1) (by omega) (by omega),
      recon_faceAt hA (x := (p.1 : ℕ) + 1) (y := (p.2 : ℕ) + 1) (by omega) (by omega)]
    have c := grid_cut_parity hA (a := p.1) (by omega) ((p.2 : ℕ) + 1) (by omega)
    rw [vY_inr] at c
    have hc : ∑ y' ∈ range ((p.2 : ℕ) + 1), hX m n A ((p.1 : ℕ) + 1) y' =
        ∑ y' ∈ range ((p.2 : ℕ) + 1), hX m n A p.1 y' +
          (if (Sum.inr p : SqGridEdge m n) ∈ A then 1 else 0) := by
      linear_combination c - (∑ y' ∈ range ((p.2 : ℕ) + 1), hX m n A p.1 y' +
          (if (Sum.inr p : SqGridEdge m n) ∈ A then 1 else 0)) * zmod2_two
    rw [hc]
    exact ne_add_ite_iff _ _

end Surjective

private theorem grid_disagree_surjective (A : Finset (SqGridEdge m n))
    (hA : IsEvenEdgeSet (sqGridSrc m n) (sqGridTgt m n) A) :
    ∃ τ : SqGridFace m n → ZMod 2, τ none = 0 ∧ disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n) τ = A :=
  ⟨recon m n A, rfl, disagree_recon hA⟩


private theorem card_gridV : Fintype.card (SqGridVertex m n) = (m + 1) * (n + 1) := by simp

private theorem card_gridE : Fintype.card (SqGridEdge m n) = m * (n + 1) + (m + 1) * n := by simp

end Grid

/-- **High-temperature expansion on the grid.** -/
theorem sqGrid_highTemperature (m n : ℕ) (K : ℝ) :
    multigraphIsingPartition (sqGridSrc m n) (sqGridTgt m n) K =
      2 ^ ((m + 1) * (n + 1)) * Real.cosh K ^ (m * (n + 1) + (m + 1) * n) *
        ∑ A ∈ evenEdgeSets (sqGridSrc m n) (sqGridTgt m n), Real.tanh K ^ A.card := by
  rw [multigraphIsingPartition_highTemperature, card_gridV, card_gridE]

/-- **Domain walls are the even subgraphs.** With the outer face spin fixed to `0`, the
domain-wall map is a bijection from face configurations onto the even edge sets of the grid. -/
theorem sqGrid_disagreeEdges_bijOn (m n : ℕ) :
    Set.BijOn (disagreeEdges (sqGridFaceA m n) (sqGridFaceB m n)) {τ | τ none = 0}
      {A | IsEvenEdgeSet (sqGridSrc m n) (sqGridTgt m n) A} :=
  ⟨fun τ _ => grid_disagree_even τ,
    fun τ hτ τ' hτ' hEq => grid_disagree_injective τ τ' hτ hτ' hEq,
    fun A hA => grid_disagree_surjective A hA⟩

/-- **Low-temperature expansion of the dual model** as a sum over even subgraphs of the grid. -/
theorem sqGrid_dual_lowTemperature (m n : ℕ) (L : ℝ) :
    multigraphIsingPartition (sqGridFaceA m n) (sqGridFaceB m n) L =
      2 * Real.exp (L * (m * (n + 1) + (m + 1) * n : ℕ)) *
        ∑ A ∈ evenEdgeSets (sqGridSrc m n) (sqGridTgt m n), Real.exp (-2 * L) ^ A.card := by
  rw [multigraphIsingPartition_dual_of_bijection (sqGridSrc m n) (sqGridTgt m n) (sqGridFaceA m n)
    (sqGridFaceB m n)
    none grid_disagree_even grid_disagree_injective grid_disagree_surjective, card_gridE]

/-- **Exact Kramers–Wannier duality on the finite grid.** -/
theorem sqGrid_kramersWannier (m n : ℕ) {K L : ℝ} (hDual : Real.tanh K = Real.exp (-2 * L)) :
    2 * Real.exp (L * (m * (n + 1) + (m + 1) * n : ℕ)) *
        multigraphIsingPartition (sqGridSrc m n) (sqGridTgt m n) K =
      2 ^ ((m + 1) * (n + 1)) * Real.cosh K ^ (m * (n + 1) + (m + 1) * n) *
        multigraphIsingPartition (sqGridFaceA m n) (sqGridFaceB m n) L := by
  have h := multigraphIsingPartition_duality_of_bijection (sqGridSrc m n) (sqGridTgt m n) (sqGridFaceA m n)
    (sqGridFaceB m n) none grid_disagree_even grid_disagree_injective grid_disagree_surjective hDual
  rwa [card_gridV, card_gridE] at h

/-- The closed-form dual coupling satisfies `tanh K = e^{−2K*}` for `K > 0`. -/
theorem tanh_eq_exp_neg_two_mul_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.tanh K = Real.exp (-2 * dualCoupling K) := by
  have h := tanh_dualCoupling (dualCoupling_pos hK)
  rwa [dualCoupling_dualCoupling hK] at h

private theorem contDiffAt_dualCoupling {k : WithTop ℕ∞} {K : ℝ} (hK : 0 < K) :
    ContDiffAt ℝ k dualCoupling K := by
  have hx : Real.exp (-2 * K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx0 := Real.exp_pos (-2 * K)
  have hden : 1 - Real.exp (-2 * K) ≠ 0 := by linarith
  have hq : (1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K)) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  have hExp : ContDiffAt ℝ k (fun K : ℝ => Real.exp (-2 * K)) K :=
    Real.contDiff_exp.contDiffAt.comp K (contDiffAt_const.mul contDiffAt_id)
  have hDiv : ContDiffAt ℝ k
      (fun K : ℝ => (1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K))) K :=
    (contDiffAt_const.add hExp).div (contDiffAt_const.sub hExp) hden
  exact contDiffAt_const.mul (hDiv.log hq)

private theorem contDiffAt_log_sinh_two_mul {k : WithTop ℕ∞} {K : ℝ} (hK : 0 < K) :
    ContDiffAt ℝ k (fun K : ℝ => Real.log (Real.sinh (2 * K))) K := by
  have hs : Real.sinh (2 * K) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  exact (Real.contDiff_sinh.contDiffAt.comp K (contDiffAt_const.mul contDiffAt_id)).log hs

/-- If a function obeys the Kramers–Wannier relation `f K = f K* + log sinh 2K` on `(0, ∞)`,
then it is `C^k` at `K` exactly when it is `C^k` at `K*` (any `k`, including analyticity `ω`). -/
theorem contDiffAt_iff_contDiffAt_dualCoupling (f : ℝ → ℝ) {k : WithTop ℕ∞}
    (hRel : ∀ K, 0 < K → f K = f (dualCoupling K) + Real.log (Real.sinh (2 * K)))
    {K : ℝ} (hK : 0 < K) :
    ContDiffAt ℝ k f K ↔ ContDiffAt ℝ k f (dualCoupling K) := by
  have key : ∀ K, 0 < K → ContDiffAt ℝ k f (dualCoupling K) → ContDiffAt ℝ k f K := by
    intro K hK hDiff
    have hg : ContDiffAt ℝ k (fun K => f (dualCoupling K) + Real.log (Real.sinh (2 * K))) K :=
      (hDiff.comp K (contDiffAt_dualCoupling hK)).add (contDiffAt_log_sinh_two_mul hK)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hK] with x hx using hRel x hx
  refine ⟨fun h => key _ (dualCoupling_pos hK) ?_, key K hK⟩
  rwa [dualCoupling_dualCoupling hK]

/-- **Self-duality of a unique singular point.** If `f K = f K* + log sinh 2K` on `(0, ∞)` and
`f` fails to be `C^k` at exactly one positive coupling `K_c`, then `K_c = K_c*`, so
`K_c = ½ log(1 + √2)` and `sinh 2K_c = 1`. -/
theorem selfDual_of_unique_singularity (f : ℝ → ℝ) {k : WithTop ℕ∞}
    (hRel : ∀ K, 0 < K → f K = f (dualCoupling K) + Real.log (Real.sinh (2 * K)))
    {Kc : ℝ} (hKc : 0 < Kc) (hSing : ∀ K, 0 < K → (¬ ContDiffAt ℝ k f K ↔ K = Kc)) :
    Kc = criticalCoupling ∧ Real.sinh (2 * Kc) = 1 := by
  have h1 : ¬ ContDiffAt ℝ k f Kc := (hSing Kc hKc).mpr rfl
  have h2 : ¬ ContDiffAt ℝ k f (dualCoupling Kc) := by
    rwa [← contDiffAt_iff_contDiffAt_dualCoupling f hRel hKc]
  have h3 : dualCoupling Kc = Kc := (hSing _ (dualCoupling_pos hKc)).mp h2
  exact ⟨(dualCoupling_eq_self_iff_eq_criticalCoupling hKc).mp h3,
    (dualCoupling_eq_self_iff hKc).mp h3⟩


/-! ### Dual model versus the smaller grid -/

/-- Edge of the `N × N` grid read as the interior dual edge of the `(N+1) × (N+1)` grid. -/
private def interiorDualEdge (N : ℕ) : SqGridEdge N N → SqGridEdge (N + 1) (N + 1)
  | .inl p => .inr (⟨(p.1 : ℕ) + 1, by omega⟩, p.2)
  | .inr p => .inl (p.1, ⟨(p.2 : ℕ) + 1, by omega⟩)

private theorem interiorDualEdge_injective (N : ℕ) : Function.Injective (interiorDualEdge N) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;>
    simp_all [interiorDualEdge, Fin.ext_iff]

private theorem faceAt_succ_succ' {m n x y : ℕ} (hx : x < m) (hy : y < n) :
    sqFaceAt m n (x + 1) (y + 1) = some (⟨x, hx⟩, ⟨y, hy⟩) := by
  rw [sqFaceAt, dif_pos ⟨hx, hy⟩]

private theorem faceA_interiorDualEdge (N : ℕ) (e : SqGridEdge N N) :
    sqGridFaceA (N + 1) (N + 1) (interiorDualEdge N e) = some (sqGridSrc N N e) := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [interiorDualEdge, sqGridFaceA, sqGridSrc]
    rw [faceAt_succ_succ' (by omega) (by omega)]
    rfl
  · simp only [interiorDualEdge, sqGridFaceA, sqGridSrc]
    rw [faceAt_succ_succ' (by omega) (by omega)]
    rfl

private theorem faceB_interiorDualEdge (N : ℕ) (e : SqGridEdge N N) :
    sqGridFaceB (N + 1) (N + 1) (interiorDualEdge N e) = some (sqGridTgt N N e) := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [interiorDualEdge, sqGridFaceB, sqGridTgt, Fin.val_mk]
    rw [faceAt_succ_succ' (by omega) (by omega)]
    rfl
  · simp only [interiorDualEdge, sqGridFaceB, sqGridTgt, Fin.val_mk]
    rw [faceAt_succ_succ' (by omega) (by omega)]
    rfl

private theorem abs_spin_mul_spin (a b : ZMod 2) : |kwSpin a * kwSpin b| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    norm_num [spin_zero, spin_one]

/-- The dual energy differs from the energy of the smaller grid only through the
`4(N+1)` dual edges that touch the outer face. -/
private theorem abs_dual_energy_sub_le (N : ℕ) (τ : SqGridFace (N + 1) (N + 1) → ZMod 2) :
    |∑ e, kwSpin (τ (sqGridFaceA (N + 1) (N + 1) e)) * kwSpin (τ (sqGridFaceB (N + 1) (N + 1) e)) -
        ∑ e : SqGridEdge N N, kwSpin (τ (some (sqGridSrc N N e))) * kwSpin (τ (some (sqGridTgt N N e)))| ≤
      4 * ((N : ℝ) + 1) := by
  set g : SqGridEdge (N + 1) (N + 1) → ℝ :=
    fun e => kwSpin (τ (sqGridFaceA (N + 1) (N + 1) e)) * kwSpin (τ (sqGridFaceB (N + 1) (N + 1) e))
  have hImg : ∑ e ∈ univ.image (interiorDualEdge N), g e =
      ∑ e : SqGridEdge N N, kwSpin (τ (some (sqGridSrc N N e))) * kwSpin (τ (some (sqGridTgt N N e))) := by
    rw [sum_image (fun a _ b _ h => interiorDualEdge_injective N h)]
    refine sum_congr rfl fun e _ => ?_
    simp only [g, faceA_interiorDualEdge, faceB_interiorDualEdge]
  rw [← sum_add_sum_compl (univ.image (interiorDualEdge N)) g, hImg, add_sub_cancel_left]
  calc |∑ e ∈ (univ.image (interiorDualEdge N))ᶜ, g e|
      ≤ ∑ e ∈ (univ.image (interiorDualEdge N))ᶜ, |g e| := abs_sum_le_sum_abs _ _
    _ = ((univ.image (interiorDualEdge N))ᶜ.card : ℝ) := by
        simp only [g, abs_spin_mul_spin, sum_const, nsmul_eq_mul, mul_one]
    _ = 4 * ((N : ℝ) + 1) := by
        rw [card_compl, card_image_of_injective _ (interiorDualEdge_injective N), card_univ,
          card_gridE, card_gridE]
        have : (N + 1) * (N + 1 + 1) + (N + 1 + 1) * (N + 1) - (N * (N + 1) + (N + 1) * N) =
            4 * (N + 1) := by
          rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
        rw [this]; push_cast; ring

private theorem sum_option_pi {X : Type*} [Fintype X] [DecidableEq X] (g : (X → ZMod 2) → ℝ) :
    ∑ τ : Option X → ZMod 2, g (fun x => τ (some x)) = 2 * ∑ σ : X → ZMod 2, g σ := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ => ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.piOptionEquivProd, Equiv.coe_fn_symm_mk]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  norm_num

private theorem multigraphIsingPartition_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (K : ℝ) : 0 < multigraphIsingPartition src tgt K :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- **Boundary comparison.** For `L ≥ 0`, the dual model of the grid with `(N+1) × (N+1)` unit
squares and the Ising model on the grid with `(N+1) × (N+1)` vertices agree up to a factor
`2 e^{± 4(N+1) L}`: only the `4(N+1)` dual edges at the outer face differ. -/
theorem sqGrid_abs_log_dual_sub_le (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    |Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
          (sqGridFaceB (N + 1) (N + 1)) L) -
        Real.log 2 - Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L)| ≤
      4 * ((N : ℝ) + 1) * L := by
  set c : ℝ := 4 * ((N : ℝ) + 1) * L
  set ZS := multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1)) (sqGridFaceB (N + 1) (N + 1)) L
  set ZL := multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L
  have hZL := multigraphIsingPartition_pos (sqGridSrc N N) (sqGridTgt N N) L
  have hZS := multigraphIsingPartition_pos (sqGridFaceA (N + 1) (N + 1)) (sqGridFaceB (N + 1) (N + 1)) L
  have hSum : ∑ τ : SqGridFace (N + 1) (N + 1) → ZMod 2,
      Real.exp (L * ∑ e : SqGridEdge N N, kwSpin (τ (some (sqGridSrc N N e))) *
        kwSpin (τ (some (sqGridTgt N N e)))) = 2 * ZL :=
    sum_option_pi (fun σ => Real.exp (L * ∑ e : SqGridEdge N N, kwSpin (σ (sqGridSrc N N e)) *
        kwSpin (σ (sqGridTgt N N e))))
  have hUpper : ZS ≤ Real.exp c * (2 * ZL) := by
    rw [← hSum, mul_sum]
    refine sum_le_sum fun τ _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := abs_dual_energy_sub_le N τ
    rw [abs_le] at h
    nlinarith [h.2]
  have hLower : Real.exp (-c) * (2 * ZL) ≤ ZS := by
    rw [← hSum, mul_sum]
    refine sum_le_sum fun τ _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := abs_dual_energy_sub_le N τ
    rw [abs_le] at h
    nlinarith [h.1]
  have hLogU := Real.log_le_log hZS hUpper
  have hLogL := Real.log_le_log (by positivity) hLower
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) hZL.ne'] at hLogU hLogL
  rw [abs_le]
  constructor <;> linarith


/-- **Finite-volume free-energy duality** with an explicit boundary error: for `K > 0`,
`log Z_{N+1}(K) = (N+2)² log 2 + |E| (log cosh K − K*) + log Z_N(K*) + O(4(N+1)K*)`. -/
theorem sqGrid_log_duality (N : ℕ) {K : ℝ} (hK : 0 < K) :
    |Real.log (multigraphIsingPartition (sqGridSrc (N + 1) (N + 1)) (sqGridTgt (N + 1) (N + 1)) K) -
        (((N : ℝ) + 2) ^ 2 * Real.log 2 +
          2 * ((N : ℝ) + 1) * ((N : ℝ) + 2) * (Real.log (Real.cosh K) - dualCoupling K) +
          Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) (dualCoupling K)))| ≤
      4 * ((N : ℝ) + 1) * dualCoupling K := by
  set L := dualCoupling K
  have hL : 0 < L := dualCoupling_pos hK
  have hDual := sqGrid_kramersWannier (N + 1) (N + 1) (tanh_eq_exp_neg_two_mul_dualCoupling hK)
  have hZK := multigraphIsingPartition_pos (sqGridSrc (N + 1) (N + 1)) (sqGridTgt (N + 1) (N + 1)) K
  have hZS := multigraphIsingPartition_pos (sqGridFaceA (N + 1) (N + 1)) (sqGridFaceB (N + 1) (N + 1)) L
  have hLog := congrArg Real.log hDual
  rw [Real.log_mul (by positivity) hZK.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (by positivity) hZS.ne', Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow] at hLog
  have hB := sqGrid_abs_log_dual_sub_le N hL.le
  have hc := Real.cosh_pos K
  push_cast at hLog
  rw [abs_le] at hB ⊢
  constructor <;> nlinarith [hB.1, hB.2, hLog]

private theorem log_two_add_log_cosh_sub_dual {K : ℝ} (hK : 0 < K) :
    Real.log 2 + 2 * (Real.log (Real.cosh K) - dualCoupling K) = Real.log (Real.sinh (2 * K)) := by
  have hT := tanh_eq_exp_neg_two_mul_dualCoupling hK
  have hc := Real.cosh_pos K
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.mpr hK
  have hL : -2 * dualCoupling K = Real.log (Real.tanh K) := by
    rw [hT, Real.log_exp]
  have hSinh : Real.sinh (2 * K) = 2 * Real.cosh K ^ 2 * Real.tanh K := by
    rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]; field_simp
  have htanh : 0 < Real.tanh K := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  rw [hSinh, Real.log_mul (by positivity) htanh.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, ← hL]
  push_cast; ring

/-- **Kramers–Wannier relation for the free energy.** If the free energy per site of the
square grids exists for every positive coupling, it satisfies `f K = f K* + log sinh 2K`. -/
theorem sqGrid_freeEnergy_kramersWannier (f : ℝ → ℝ)
    (hLim : ∀ K, 0 < K → Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 (f K)))
    {K : ℝ} (hK : 0 < K) :
    f K = f (dualCoupling K) + Real.log (Real.sinh (2 * K)) := by
  set L := dualCoupling K
  have hL : 0 < L := dualCoupling_pos hK
  set c₁ := Real.log (Real.cosh K) - L
  set a : ℕ → ℝ := fun N =>
    Real.log (multigraphIsingPartition (sqGridSrc (N + 1) (N + 1)) (sqGridTgt (N + 1) (N + 1)) K) /
      ((N : ℝ) + 2) ^ 2
  set u : ℕ → ℝ := fun N =>
    Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L) / ((N : ℝ) + 1) ^ 2
  set ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2)
  set err : ℕ → ℝ := fun N =>
    Real.log (multigraphIsingPartition (sqGridSrc (N + 1) (N + 1)) (sqGridTgt (N + 1) (N + 1)) K) -
      (((N : ℝ) + 2) ^ 2 * Real.log 2 + 2 * ((N : ℝ) + 1) * ((N : ℝ) + 2) * c₁ +
        Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N => ?_
    simp only [Function.comp, ε]; push_cast; ring_nf
  have hA : Tendsto a atTop (𝓝 (f K)) := by
    refine ((hLim K hK).comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp only [Function.comp, a]; push_cast; ring_nf
  have hErr : Tendsto (fun N => err N / ((N : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => 4 * L * ε N) (fun N => ?_) ?_
    · have hb := sqGrid_log_duality N hK
      have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 2) ^ 2),
        div_le_iff₀ (by positivity)]
      simp only [ε]
      calc |err N| ≤ 4 * ((N : ℝ) + 1) * L := hb
        _ ≤ 4 * L * (1 / ((N : ℝ) + 2)) * ((N : ℝ) + 2) ^ 2 := by
          have hId : 4 * L * (1 / ((N : ℝ) + 2)) * ((N : ℝ) + 2) ^ 2 =
              4 * L * ((N : ℝ) + 2) := by
            field_simp
          rw [hId]; nlinarith
    · simpa using hε.const_mul (4 * L)
  have hRHS : Tendsto (fun N => Real.log 2 + 2 * (1 - ε N) * c₁ + u N * (1 - ε N) ^ 2 +
      err N / ((N : ℝ) + 2) ^ 2) atTop
      (𝓝 (Real.log 2 + 2 * (1 - 0) * c₁ + f L * (1 - 0) ^ 2 + 0)) := by
    refine ((tendsto_const_nhds.add ((tendsto_const_nhds.sub hε).const_mul 2 |>.mul_const c₁)).add
      ((hLim L hL).mul ((tendsto_const_nhds.sub hε).pow 2))).add hErr
  have hEq : a = fun N => Real.log 2 + 2 * (1 - ε N) * c₁ + u N * (1 - ε N) ^ 2 +
      err N / ((N : ℝ) + 2) ^ 2 := by
    funext N
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    simp only [a, u, ε, err]
    field_simp
    ring
  rw [hEq] at hA
  have hUniq := tendsto_nhds_unique hA hRHS
  rw [hUniq, ← log_two_add_log_cosh_sub_dual hK]
  ring


/-- **Kramers–Wannier location of a unique singularity.** If the per-site free energies of the
square grids converge for every positive coupling, and the limit fails to be `C^k` at exactly
one positive coupling `K_c`, then `K_c = ½ log(1 + √2)`, i.e. `sinh 2K_c = 1`. -/
theorem sqGrid_unique_singularity_eq_criticalCoupling (f : ℝ → ℝ) {k : WithTop ℕ∞}
    (hLim : ∀ K, 0 < K → Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 (f K)))
    {Kc : ℝ} (hKc : 0 < Kc) (hSing : ∀ K, 0 < K → (¬ ContDiffAt ℝ k f K ↔ K = Kc)) :
    Kc = criticalCoupling ∧ Real.sinh (2 * Kc) = 1 :=
  selfDual_of_unique_singularity f (fun _ hK => sqGrid_freeEnergy_kramersWannier f hLim hK) hKc hSing

/-! ### Existence of the thermodynamic limit -/

section TorusComparison

open CondensedMatter (IsingModel)

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 0 else 1

private theorem kwSpin_boolToZMod2 (b : Bool) : kwSpin (boolToZMod2 b) = IsingModel.spin b := by
  cases b <;> simp [boolToZMod2, kwSpin, IsingModel.spin]

/-- Rows-of-columns Boolean configurations of the torus read as grid configurations. -/
private def torusToGrid (N : ℕ) :
    (Fin (N + 1) → Fin (N + 1) → Bool) ≃ (SqGridVertex N N → ZMod 2) where
  toFun σ p := boolToZMod2 (σ p.2 p.1)
  invFun τ y x := decide (τ (x, y) = 0)
  left_inv σ := by
    funext y x
    cases h : σ y x <;> simp [boolToZMod2, h]
  right_inv τ := by
    funext p
    rcases zmod2_cases (τ p) with h | h <;> simp [boolToZMod2, h]

private theorem torus_energy_split (N : ℕ) (σ : Fin (N + 1) → Fin (N + 1) → Bool) :
    (∑ y, ∑ x, (IsingModel.spin (σ y x) * IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
      IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x))) =
      (∑ e, kwSpin (torusToGrid N σ (sqGridSrc N N e)) *
          kwSpin (torusToGrid N σ (sqGridTgt N N e))) +
        ((∑ y, IsingModel.spin (σ y (Fin.last N)) * IsingModel.spin (σ y 0)) +
          ∑ x, IsingModel.spin (σ (Fin.last N) x) * IsingModel.spin (σ 0 x)) := by
  have hRow : ∀ y : Fin (N + 1), ∑ x, IsingModel.spin (σ y x) *
      IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) =
      ∑ i : Fin N, IsingModel.spin (σ y i.castSucc) * IsingModel.spin (σ y i.succ) +
        IsingModel.spin (σ y (Fin.last N)) * IsingModel.spin (σ y 0) := by
    intro y
    rw [Fin.sum_univ_castSucc]
    simp [Fin.lastCases_castSucc, Fin.lastCases_last]
  have hCol : ∀ x : Fin (N + 1), ∑ y, IsingModel.spin (σ y x) *
      IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x) =
      ∑ j : Fin N, IsingModel.spin (σ j.castSucc x) * IsingModel.spin (σ j.succ x) +
        IsingModel.spin (σ (Fin.last N) x) * IsingModel.spin (σ 0 x) := by
    intro x
    rw [Fin.sum_univ_castSucc]
    simp [Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sqGridSrc, sqGridTgt, torusToGrid, Equiv.coe_fn_mk, kwSpin_boolToZMod2]
  simp only [sum_add_distrib]
  rw [sum_congr rfl fun y _ => hRow y, Finset.sum_comm (f := fun y x => IsingModel.spin (σ y x) *
      IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x)), sum_congr rfl fun x _ => hCol x]
  simp only [sum_add_distrib]
  rw [Finset.sum_comm (f := fun y (i : Fin N) =>
      IsingModel.spin (σ y i.castSucc) * IsingModel.spin (σ y i.succ))]
  ring

private theorem abs_torus_energy_sub_le (N : ℕ) (σ : Fin (N + 1) → Fin (N + 1) → Bool) :
    |(∑ y, ∑ x, (IsingModel.spin (σ y x) * IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
      IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x))) -
      ∑ e, kwSpin (torusToGrid N σ (sqGridSrc N N e)) *
          kwSpin (torusToGrid N σ (sqGridTgt N N e))| ≤ 2 * ((N : ℝ) + 1) := by
  rw [torus_energy_split, add_sub_cancel_left]
  have hOne : ∀ a b : Bool, |IsingModel.spin a * IsingModel.spin b| = 1 := by
    intro a b; rw [abs_mul, IsingModel.abs_spin, IsingModel.abs_spin, one_mul]
  calc _ ≤ |∑ y, IsingModel.spin (σ y (Fin.last N)) * IsingModel.spin (σ y 0)| +
        |∑ x, IsingModel.spin (σ (Fin.last N) x) * IsingModel.spin (σ 0 x)| := abs_add_le _ _
    _ ≤ (∑ y : Fin (N + 1), |IsingModel.spin (σ y (Fin.last N)) * IsingModel.spin (σ y 0)|) +
        ∑ x : Fin (N + 1), |IsingModel.spin (σ (Fin.last N) x) * IsingModel.spin (σ 0 x)| :=
        add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ = 2 * ((N : ℝ) + 1) := by
        simp only [hOne, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring

/-- Free and periodic boundary conditions change `log Z` by at most `2(N+1)|K|`. -/
theorem abs_log_torus_sub_grid (N : ℕ) (K : ℝ) :
    |Real.log (isingTorusPartition N N K) -
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K)| ≤
      2 * ((N : ℝ) + 1) * |K| := by
  set c : ℝ := 2 * ((N : ℝ) + 1) * |K|
  set ZT := isingTorusPartition N N K
  set ZG := multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K
  have hZG := multigraphIsingPartition_pos (sqGridSrc N N) (sqGridTgt N N) K
  have hGrid : ZG = ∑ σ : Fin (N + 1) → Fin (N + 1) → Bool,
      Real.exp (K * ∑ e, kwSpin (torusToGrid N σ (sqGridSrc N N e)) *
        kwSpin (torusToGrid N σ (sqGridTgt N N e))) :=
    ((torusToGrid N).sum_comp (fun τ => Real.exp (K * ∑ e, kwSpin (τ (sqGridSrc N N e)) *
        kwSpin (τ (sqGridTgt N N e))))).symm
  have hTerm : ∀ σ : Fin (N + 1) → Fin (N + 1) → Bool,
      |K * (∑ y, ∑ x, (IsingModel.spin (σ y x) *
          IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
        IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x))) -
        K * ∑ e, kwSpin (torusToGrid N σ (sqGridSrc N N e)) *
          kwSpin (torusToGrid N σ (sqGridTgt N N e))| ≤ c := by
    intro σ
    rw [← mul_sub, abs_mul]
    have := abs_torus_energy_sub_le N σ
    calc |K| * _ ≤ |K| * (2 * ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left this (abs_nonneg K)
      _ = c := by simp only [c]; ring
  have hUpper : ZT ≤ Real.exp c * ZG := by
    rw [hGrid, mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hTerm σ)).2])
  have hLower : Real.exp (-c) * ZG ≤ ZT := by
    rw [hGrid, mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hTerm σ)).1])
  have hZT : 0 < ZT := lt_of_lt_of_le (by positivity) hLower
  have hLogU := Real.log_le_log hZT hUpper
  have hLogL := Real.log_le_log (by positivity) hLower
  rw [Real.log_mul (Real.exp_pos _).ne' hZG.ne', Real.log_exp] at hLogU hLogL
  rw [abs_le]
  constructor <;> linarith

end TorusComparison

/-- **Existence of the thermodynamic limit.** For every real coupling the per-site free energy
of the free-boundary `(N+1) × (N+1)` grids converges, to `sqGridFreeEnergy K`. -/
theorem sqGrid_tendsto_freeEnergy (K : ℝ) :
    Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 (sqGridFreeEnergy K)) := by
  obtain ⟨P, hP⟩ := ising_joint_thermodynamic_limit K
  have hTorus := hP id id tendsto_id tendsto_id
  have hErr : Tendsto (fun N : ℕ =>
      (Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) -
        Real.log (isingTorusPartition N N K)) / ((N : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => 2 * |K| * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
    · have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hb := abs_log_torus_sub_grid N K
      rw [abs_sub_comm] at hb
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2),
        div_le_iff₀ (by positivity)]
      have hId : 2 * |K| * (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 2 =
          2 * ((N : ℝ) + 1) * |K| := by
        field_simp
      rw [hId]; exact hb
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * |K|)
  have hLim : Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)
      atTop (𝓝 P) := by
    have hSum := hTorus.add hErr
    rw [add_zero] at hSum
    refine hSum.congr fun N => ?_
    simp only [Function.comp, id, isingPeriodicPressure]
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp
    ring
  rwa [sqGridFreeEnergy, hLim.limUnder_eq]

/-- Finite-volume bounds `|V| log 2 ≤ log Z ≤ |V| log 2 + K |E|` for `K ≥ 0`. -/
private theorem sqGrid_log_partition_bounds (N : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ((N : ℝ) + 1) ^ 2 * Real.log 2 ≤
        Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) ∧
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) ≤
        ((N : ℝ) + 1) ^ 2 * Real.log 2 + K * (2 * (N : ℝ) * ((N : ℝ) + 1)) := by
  have hZ := multigraphIsingPartition_pos (sqGridSrc N N) (sqGridTgt N N) K
  have hcard : (2 : ℝ) ^ ((N + 1) * (N + 1)) = Real.exp (((N : ℝ) + 1) ^ 2 * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1; push_cast; ring
  constructor
  · -- lower bound from the high-temperature expansion
    have hT : 0 ≤ Real.tanh K := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hK) (Real.cosh_pos K).le
    have hSum : 1 ≤ ∑ A ∈ evenEdgeSets (sqGridSrc N N) (sqGridTgt N N), Real.tanh K ^ A.card := by
      have hMem : (∅ : Finset (SqGridEdge N N)) ∈ evenEdgeSets (sqGridSrc N N) (sqGridTgt N N) := by
        simp only [evenEdgeSets, mem_filter, mem_powerset, empty_subset, true_and]
        intro v; simp [edgeDegree]
      calc (1 : ℝ) = Real.tanh K ^ (∅ : Finset (SqGridEdge N N)).card := by simp
        _ ≤ _ := single_le_sum (fun A _ => pow_nonneg hT _) hMem
    have hCosh : 1 ≤ Real.cosh K ^ (N * (N + 1) + (N + 1) * N) :=
      one_le_pow₀ (Real.one_le_cosh K)
    have hGe : Real.exp (((N : ℝ) + 1) ^ 2 * Real.log 2) ≤
        multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K := by
      rw [sqGrid_highTemperature, ← hcard]
      have h2 : (0 : ℝ) < 2 ^ ((N + 1) * (N + 1)) := by positivity
      nlinarith [mul_le_mul hCosh hSum zero_le_one (by positivity)]
    have := Real.log_le_log (Real.exp_pos _) hGe
    rwa [Real.log_exp] at this
  · -- upper bound: every energy is at most the number of edges
    have hE : ∀ τ : SqGridVertex N N → ZMod 2,
        K * ∑ e, kwSpin (τ (sqGridSrc N N e)) * kwSpin (τ (sqGridTgt N N e)) ≤
          K * (2 * (N : ℝ) * ((N : ℝ) + 1)) := by
      intro τ
      refine mul_le_mul_of_nonneg_left ?_ hK
      calc _ ≤ ∑ _e : SqGridEdge N N, (1 : ℝ) := sum_le_sum fun e _ =>
            (le_abs_self _).trans (abs_spin_mul_spin _ _).le
        _ = 2 * (N : ℝ) * ((N : ℝ) + 1) := by
          rw [sum_const, card_univ, card_gridE, nsmul_eq_mul, mul_one]; push_cast; ring
    have hLe : multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K ≤
        Real.exp (((N : ℝ) + 1) ^ 2 * Real.log 2 + K * (2 * (N : ℝ) * ((N : ℝ) + 1))) := by
      calc _ ≤ ∑ _τ : SqGridVertex N N → ZMod 2,
            Real.exp (K * (2 * (N : ℝ) * ((N : ℝ) + 1))) :=
            sum_le_sum fun τ _ => Real.exp_le_exp.mpr (hE τ)
        _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, card_gridV, nsmul_eq_mul,
            Real.exp_add, ← hcard]
          push_cast; ring
    have := Real.log_le_log hZ hLe
    rwa [Real.log_exp] at this

/-- **Bounds on the free energy.** For `K ≥ 0`, `log 2 ≤ f(K) ≤ log 2 + 2K`. -/
theorem sqGridFreeEnergy_bounds {K : ℝ} (hK : 0 ≤ K) :
    Real.log 2 ≤ sqGridFreeEnergy K ∧ sqGridFreeEnergy K ≤ Real.log 2 + 2 * K := by
  have hT := sqGrid_tendsto_freeEnergy K
  constructor
  · refine ge_of_tendsto' hT fun N => ?_
    have h1 : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    rw [le_div_iff₀ h1]
    linarith [(sqGrid_log_partition_bounds N hK).1]
  · refine le_of_tendsto' hT fun N => ?_
    have h1 : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_iff₀ h1]
    have hb := (sqGrid_log_partition_bounds N hK).2
    have : K * (2 * (N : ℝ) * ((N : ℝ) + 1)) ≤ 2 * K * ((N : ℝ) + 1) ^ 2 := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    nlinarith

/-- `log Z` is convex in the coupling (Hölder's inequality). -/
private theorem convexOn_log_multigraphIsingPartition {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) :
    ConvexOn ℝ Set.univ (fun K => Real.log (multigraphIsingPartition src tgt K)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set H : (V → ZMod 2) → ℝ := fun σ => ∑ e, kwSpin (σ (src e)) * kwSpin (σ (tgt e))
  have hZ : ∀ K, multigraphIsingPartition src tgt K = ∑ σ, Real.exp (K * H σ) := fun K => rfl
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0; simp only [zero_add] at hab; subst hab; simp
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0; simp only [add_zero] at hab; subst hab; simp
  have ha1 : a < 1 := by linarith
  have hb' : b = 1 - a := by linarith
  have hHol := Real.inner_le_Lp_mul_Lq (s := (univ : Finset (V → ZMod 2)))
    (f := fun σ => Real.exp (a * (x * H σ))) (g := fun σ => Real.exp (b * (y * H σ)))
    (Real.HolderConjugate.inv_one_sub_inv ha0 ha1)
  have hp : ∀ (c u : ℝ), 0 < c → |Real.exp (c * u)| ^ c⁻¹ = Real.exp u := by
    intro c u hc
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 1; field_simp
  simp only [hp a _ ha0, ← hb', hp b _ hb0, one_div, inv_inv] at hHol
  rw [hb'] at hHol
  have hL : ∑ σ, Real.exp (a * (x * H σ)) * Real.exp ((1 - a) * (y * H σ)) =
      multigraphIsingPartition src tgt (a * x + b * y) := by
    rw [hZ]; refine sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add, hb']; ring_nf
  rw [hL, ← hZ, ← hZ] at hHol
  have hpos := multigraphIsingPartition_pos src tgt
  have := Real.log_le_log (hpos _) hHol
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) _).ne' (Real.rpow_pos_of_pos (hpos y) _).ne',
    Real.log_rpow (hpos x), Real.log_rpow (hpos y), ← hb'] at this
  linarith

/-- **Convexity of the free energy** in the coupling. -/
theorem sqGridFreeEnergy_convexOn : ConvexOn ℝ Set.univ sqGridFreeEnergy := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (sqGrid_tendsto_freeEnergy (a * x + b * y))
    (((sqGrid_tendsto_freeEnergy x).const_mul a).add ((sqGrid_tendsto_freeEnergy y).const_mul b))
    fun N => ?_
  have h1 : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hc := (convexOn_log_multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N)).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hc
  have hSplit : a * Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) x) /
        ((N : ℝ) + 1) ^ 2 +
      b * Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) y) /
        ((N : ℝ) + 1) ^ 2 =
      (a * Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) x) +
        b * Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) y)) /
        ((N : ℝ) + 1) ^ 2 := by ring
  rw [mul_div_assoc', mul_div_assoc', hSplit]
  exact div_le_div_of_nonneg_right hc h1.le

/-- **Free energy of the dual model.** For `L ≥ 0` the dual model of the `(N+1) × (N+1)`-square
grid has the same per-site free energy as the grid itself. -/
theorem sqGrid_dual_tendsto_freeEnergy {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
        (sqGridFaceB (N + 1) (N + 1)) L) / ((N : ℝ) + 2) ^ 2)
      atTop (𝓝 (sqGridFreeEnergy L)) := by
  set u : ℕ → ℝ := fun N =>
    Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L) / ((N : ℝ) + 1) ^ 2
  set ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2)
  set r : ℕ → ℝ := fun N =>
    Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
        (sqGridFaceB (N + 1) (N + 1)) L) -
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N => ?_
    simp only [Function.comp, ε]; push_cast; ring_nf
  have hR : Tendsto (fun N => r N / ((N : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => (Real.log 2 + 4 * L) * ε N) (fun N => ?_) ?_
    · have hb := sqGrid_abs_log_dual_sub_le N hL
      have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hr : |r N| ≤ Real.log 2 + 4 * ((N : ℝ) + 1) * L := by
        have := abs_add_le (Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
            (sqGridFaceB (N + 1) (N + 1)) L) - Real.log 2 -
            Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L)) (Real.log 2)
        rw [abs_of_nonneg hlog2] at this
        have hrw : r N = Real.log (multigraphIsingPartition (sqGridFaceA (N + 1) (N + 1))
            (sqGridFaceB (N + 1) (N + 1)) L) - Real.log 2 -
            Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) L) +
              Real.log 2 := by simp only [r]; ring
        rw [hrw]
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 2) ^ 2),
        div_le_iff₀ (by positivity)]
      have hId : (Real.log 2 + 4 * L) * ε N * ((N : ℝ) + 2) ^ 2 =
          (Real.log 2 + 4 * L) * ((N : ℝ) + 2) := by
        simp only [ε]; field_simp
      rw [hId]
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    · simpa using hε.const_mul (Real.log 2 + 4 * L)
  have hMain : Tendsto (fun N => u N * (1 - ε N) ^ 2 + r N / ((N : ℝ) + 2) ^ 2) atTop
      (𝓝 (sqGridFreeEnergy L * (1 - 0) ^ 2 + 0)) :=
    ((sqGrid_tendsto_freeEnergy L).mul ((tendsto_const_nhds.sub hε).pow 2)).add hR
  simp only [sub_zero, one_pow, mul_one, add_zero] at hMain
  refine hMain.congr fun N => ?_
  have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  simp only [u, ε, r]
  field_simp
  ring

/-- **Kramers–Wannier relation for the grid free energy** (no limit hypothesis):
`f(K) = f(K*) + log sinh 2K` for `K > 0`. -/
theorem sqGridFreeEnergy_kramersWannier {K : ℝ} (hK : 0 < K) :
    sqGridFreeEnergy K = sqGridFreeEnergy (dualCoupling K) + Real.log (Real.sinh (2 * K)) :=
  sqGrid_freeEnergy_kramersWannier sqGridFreeEnergy (fun K _ => sqGrid_tendsto_freeEnergy K) hK

/-- **Kramers–Wannier critical point** (no limit hypothesis): if the grid free energy fails to be
`C^k` at exactly one positive coupling `K_c`, then `K_c = ½ log(1 + √2)`, `sinh 2K_c = 1`. -/
theorem sqGridFreeEnergy_unique_singularity_eq_criticalCoupling {k : WithTop ℕ∞} {Kc : ℝ}
    (hKc : 0 < Kc) (hSing : ∀ K, 0 < K → (¬ ContDiffAt ℝ k sqGridFreeEnergy K ↔ K = Kc)) :
    Kc = criticalCoupling ∧ Real.sinh (2 * Kc) = 1 :=
  sqGrid_unique_singularity_eq_criticalCoupling sqGridFreeEnergy
    (fun K _ => sqGrid_tendsto_freeEnergy K) hKc hSing

open Set MeasureTheory

private theorem kw_quadratic_bound {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f c) (hm : IsLocalMin f c) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝[>] c, f x - f c ≤ C * (x - c) ^ 2 := by
  have hd : ContDiffAt ℝ 1 (deriv f) c := hf.derivWithin (by norm_num)
  let C := |deriv (deriv f) c| + 1
  have hC : 0 < C := by unfold C; positivity
  have hs := (hasDerivAt_iff_tendsto_slope.mp
    (hd.differentiableAt (by norm_num)).hasDerivAt).eventually
      (gt_mem_nhds (show deriv (deriv f) c < C by unfold C; linarith [le_abs_self (deriv (deriv f) c)]))
  have hright : ∀ᶠ x in 𝓝[>] c, ContDiffAt ℝ 2 f x ∧ slope (deriv f) c x < C :=
    (hf.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds |>.and
      (hs.filter_mono (nhdsWithin_mono _ fun _ hz => ne_of_gt hz))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with x hx
  have hCont : ContinuousOn f (Icc c x) := by
    intro y hy
    rcases hy.1.eq_or_lt with he | hlt
    · subst y; exact hf.continuousAt.continuousWithinAt
    · exact (hsub ⟨hlt, hy.2.trans_lt hx.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f hx.1 hCont fun z hz =>
    ((hsub ⟨hz.1, hz.2.trans hx.2⟩).1.differentiableAt (by norm_num)).differentiableWithinAt
  have hy' := (hsub ⟨hy.1, hy.2.trans hx.2⟩).2
  rw [slope_def_field, hm.deriv_eq_zero, sub_zero, div_lt_iff₀ (sub_pos.mpr hy.1)] at hy'
  have hle : (f x - f c) / (x - c) ≤ C * (x - c) :=
    he ▸ hy'.le.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hC.le)
  rw [div_le_iff₀ (sub_pos.mpr hx.1)] at hle
  nlinarith

private theorem kw_dispersion_increment {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (ht' : t ≤ 1 / 2) (hdt : d ≤ t ^ 2) :
    d / (16 * t) ≤ Real.arcosh (2 + d - Real.cos (2 * Real.pi * t)) -
      Real.arcosh (2 - Real.cos (2 * Real.pi * t)) := by
  let a := 2 - Real.cos (2 * Real.pi * t)
  have ha : 1 ≤ a := by unfold a; linarith [Real.cos_le_one (2 * Real.pi * t)]
  have hcont : ContinuousOn Real.arcosh (Icc a (a + d)) :=
    Real.continuousOn_arcosh.mono fun _ hx => ha.trans hx.1
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope Real.arcosh
    (fun x => (Real.sqrt (x ^ 2 - 1))⁻¹) (by linarith : a < a + d) hcont
    (fun _ hx => Real.hasDerivAt_arcosh (ha.trans_lt hx.1))
  have hy1 : 1 < y := ha.trans_lt hy.1
  have hy2 : y ≤ 4 := by
    unfold a at hy
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * t), hy.2]
  have hp : 0 < Real.pi := Real.pi_pos
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t)
  have hpi : (2 * Real.pi * t) ^ 2 ≤ (8 * t) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Real.pi_lt_four]
  have hy3 : y - 1 ≤ 33 * t ^ 2 := by unfold a at hy; linarith [hy.2]
  have hs : Real.sqrt (y ^ 2 - 1) ≤ 16 * t := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [mul_le_mul hy3 (show y + 1 ≤ 5 by linarith) (by linarith)
        (show 0 ≤ 33 * t ^ 2 by positivity)]
  have hpos : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hle := one_div_le_one_div_of_le hpos hs
  rw [one_div, one_div, he, add_sub_cancel_left] at hle
  rw [le_div_iff₀ hd] at hle
  rw [div_eq_mul_inv, mul_comm d]
  simpa only [a, sub_add_eq_add_sub] using hle

private theorem kw_integral_increment {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hsmall : d ≤ δ ^ 2) :
    d / 16 * Real.log ((1 / 2) / δ) ≤
      (∫ t in (0 : ℝ)..1, Real.arcosh (2 + d - Real.cos (2 * Real.pi * t))) -
      (∫ t in (0 : ℝ)..1, Real.arcosh (2 - Real.cos (2 * Real.pi * t))) := by
  let g (x t : ℝ) := Real.arcosh (2 + x - Real.cos (2 * Real.pi * t))
  have hc (x : ℝ) (hx : 0 ≤ x) : Continuous (g x) :=
    Real.continuousOn_arcosh.comp_continuous (by fun_prop) fun t => by
      change 1 ≤ 2 + x - Real.cos (2 * Real.pi * t)
      linarith [Real.cos_le_one (2 * Real.pi * t)]
  have hdiff := (hc d hd.le).sub (hc 0 le_rfl)
  have hn : ∀ t, 0 ≤ g d t - g 0 t := by
    intro t
    have hcos := Real.cos_le_one (2 * Real.pi * t)
    apply sub_nonneg.mpr
    unfold g
    exact (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr (by linarith)
  have hmono := intervalIntegral.integral_mono_interval hδ.le hδ'.le (by norm_num : (1:ℝ)/2 ≤ 1)
    (Filter.Eventually.of_forall hn) (hdiff.intervalIntegrable (μ := volume) 0 1)
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume δ (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hδ'.le]
    exact continuousOn_id.inv₀ fun _ hx => (hδ.trans_le hx.1).ne'
  have hbound := intervalIntegral.integral_mono_on hδ'.le (hinv.const_mul (d / 16))
    (hdiff.intervalIntegrable δ (1 / 2)) (fun t ht => by
      have ht0 := hδ.trans_le ht.1
      have h := kw_dispersion_increment hd ht0 ht.2
        (hsmall.trans (pow_le_pow_left₀ hδ.le ht.1 2))
      simpa only [Pi.sub_apply, g, add_zero, div_mul_eq_div_div, div_eq_mul_inv, mul_inv_rev, mul_assoc,
        mul_comm, mul_left_comm] using h)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ (by norm_num)] at hbound
  simp only [Pi.sub_apply] at hbound
  rw [intervalIntegral.integral_sub ((hc d hd.le).intervalIntegrable 0 1)
    ((hc 0 le_rfl).intervalIntegrable 0 1)] at hmono
  simpa only [g, add_zero] using hbound.trans hmono

private theorem kw_mass_identity {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * K) + 1 / Real.sinh (2 * K) =
      2 + (Real.sinh (2 * K) - 1) ^ 2 / Real.sinh (2 * K) := by
  have hs := Real.sinh_pos_iff.mpr (by positivity : 0 < 2 * K)
  field_simp
  ring

/-- With the Onsager integral identified with the square-grid pressure, the unique positive
failure of twice continuous differentiability occurs at the self-dual coupling. The integral
identification is the remaining spectral input. -/
theorem sqGridFreeEnergy_onsager_critical_iff
    (hOnsager : ∀ K : ℝ, 0 < K →
      sqGridFreeEnergy K = Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
          Real.arcosh (Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - Real.cos (2 * Real.pi * t))))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  let s (x : ℝ) := Real.sinh (2 * x)
  let d (x : ℝ) := (s x - 1) ^ 2 / s x
  let g (x t : ℝ) := Real.arcosh (2 + d x - Real.cos (2 * Real.pi * t))
  let F (x : ℝ) := ∫ t in (0 : ℝ)..1, g x t
  let L (x : ℝ) := Real.log (2 * s x) / 2
  have hs (x : ℝ) (hx : 0 < x) : 0 < s x := Real.sinh_pos_iff.mpr (by positivity)
  have hL (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ 2 L x := by
    have hpos := hs x hx
    unfold L s
    unfold s at hpos
    fun_prop (disch := positivity)
  have hF (x : ℝ) (hx : 0 < x) : sqGridFreeEnergy x = L x + 1 / 2 * F x := by
    unfold L F g d s
    rw [hOnsager x hx, kw_mass_identity hx]
  have hsc : s criticalCoupling = 1 := sinh_two_mul_criticalCoupling
  have hdc : d criticalCoupling = 0 := by simp [d, hsc]
  have hd (x : ℝ) (hx : 0 < x) : 0 ≤ d x := div_nonneg (sq_nonneg _) (hs x hx).le
  have hdp (x : ℝ) (hx : 0 < x) (hne : x ≠ criticalCoupling) : 0 < d x := by
    apply div_pos (sq_pos_of_ne_zero _) (hs x hx)
    intro he
    apply hne
    have he' : Real.sinh (2 * x) = Real.sinh (2 * criticalCoupling) :=
      (sub_eq_zero.mp he).trans hsc.symm
    linarith [Real.sinh_injective he']
  constructor
  · intro hbad
    by_contra hne
    let U := Ioi (0 : ℝ) \ {criticalCoupling}
    have hU : IsOpen U := isOpen_Ioi.sdiff isClosed_singleton
    have hKU : K ∈ U := ⟨hK, hne⟩
    have hg : ContDiffOn ℝ 2 (Function.uncurry g) (U ×ˢ Icc (0 : ℝ) 1) := by
      intro p hp
      have hpos := hs p.1 hp.1.1
      have harg : 1 < 2 + d p.1 - Real.cos (2 * Real.pi * p.2) := by
        linarith [hdp p.1 hp.1.1 hp.1.2, Real.cos_le_one (2 * Real.pi * p.2)]
      apply ContDiffAt.contDiffWithinAt
      exact ContDiffAt.comp (f := fun q : ℝ × ℝ =>
        2 + d q.1 - Real.cos (2 * Real.pi * q.2)) p (Real.contDiffAt_arcosh harg) (by
        unfold d s
        unfold s at hpos
        fun_prop (disch := positivity))
    have hInt := hg.parametric_integral (μ := volume) hU isCompact_Icc
      (Ioc_subset_Icc_self) measure_Ioc_lt_top.ne
    have hSmooth : ContDiffAt ℝ 2 F K := by
      simp only [F, intervalIntegral.integral_of_le zero_le_one]
      exact hInt.contDiffAt (hU.mem_nhds hKU)
    exact hbad (((hL K hK).add (contDiffAt_const.mul hSmooth)).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hK] with x hx using hF x hx))
  · rintro rfl hSmooth
    have hc := criticalCoupling_pos
    have hSmoothF : ContDiffAt ℝ 2 F criticalCoupling := by
      apply (contDiffAt_const (c := (2 : ℝ)) |>.mul (hSmooth.sub (hL _ hc))).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hc] with x hx
      rw [hF x hx]
      ring
    have hmin : IsLocalMin F criticalCoupling := by
      filter_upwards [lt_mem_nhds hc] with x hx
      have hcont (y : ℝ) (hy : 0 < y) : Continuous (g y) :=
        Real.continuousOn_arcosh.comp_continuous (by fun_prop) fun t => by
          change 1 ≤ 2 + d y - Real.cos (2 * Real.pi * t)
          linarith [hd y hy, Real.cos_le_one (2 * Real.pi * t)]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((hcont _ hc).intervalIntegrable 0 1) ((hcont x hx).intervalIntegrable 0 1)
        (fun t _ => by
          unfold g
          rw [hdc]
          have hcos := Real.cos_le_one (2 * Real.pi * t)
          have hpos := hd x hx
          exact (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr (by linarith))
    obtain ⟨C, hbound⟩ := kw_quadratic_bound hSmoothF hmin
    let δ := 1 / 2 / Real.exp (16 * (|C| + 1))
    have hδ : 0 < δ := by unfold δ; positivity
    have hδ' : δ < 1 / 2 := by
      unfold δ
      exact div_lt_self (by norm_num) (Real.one_lt_exp_iff.mpr (by positivity))
    have hlog : Real.log ((1 / 2) / δ) = 16 * (|C| + 1) := by
      unfold δ
      rw [div_div_cancel₀ (by norm_num : (1:ℝ)/2 ≠ 0), Real.log_exp]
    have hsc' : ContinuousAt s criticalCoupling := by unfold s; fun_prop
    have hdc' : ContinuousAt d criticalCoupling := by
      unfold d
      exact ((hsc'.sub continuousAt_const).pow 2).div hsc' (by rw [hsc]; norm_num)
    have small : ∀ᶠ x in 𝓝[>] criticalCoupling, d x < δ ^ 2 ∧ s x < 2 :=
      ((hdc'.eventually (gt_mem_nhds (by rw [hdc]; positivity : d criticalCoupling < δ ^ 2))).and
        (hsc'.eventually (gt_mem_nhds (by rw [hsc]; norm_num : s criticalCoupling < 2)))).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨x, hx, hupper, hsmall, hs2⟩ :=
      (eventually_mem_nhdsWithin.and (hbound.and small)).exists
    have hxc : criticalCoupling < x := hx
    have hx0 := hc.trans hxc
    have hmass : (x - criticalCoupling) ^ 2 ≤ d x := by
      have hmono := Real.sinh_sub_id_strictMono (show 2 * criticalCoupling < 2 * x by linarith)
      change s criticalCoupling - 2 * criticalCoupling < s x - 2 * x at hmono
      rw [hsc] at hmono
      unfold d
      rw [le_div_iff₀ (hs x hx0)]
      nlinarith [mul_le_mul_of_nonneg_left hs2.le (sq_nonneg (x - criticalCoupling)),
        sq_nonneg (s x - 1 - 2 * (x - criticalCoupling))]
    have hlower := kw_integral_increment (hdp x hx0 hxc.ne') hδ hδ' hsmall.le
    rw [hlog] at hlower
    unfold F g at hupper
    rw [hdc, add_zero] at hupper
    have hstrict : C * (x - criticalCoupling) ^ 2 < d x * (|C| + 1) := by
      calc
        _ < (|C| + 1) * (x - criticalCoupling) ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith [le_abs_self C]) (sq_pos_of_pos (sub_pos.mpr hxc))
        _ ≤ (|C| + 1) * d x := mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = _ := mul_comm _ _
    linarith

open scoped Matrix

/-- A finite-width formula for the positive transfer eigenvalue suffices to locate the
unique positive failure of `C²` of the free-boundary square-grid pressure. -/
theorem sqGridFreeEnergy_critical_of_transferSpectrum
    (hspec : ∀ (K : ℝ), 0 < K → ∀ (w : ℕ) (r : ℝ)
      (v : (Fin (w + 1) → Bool) → ℝ), 0 < r → (∀ i, 0 < v i) →
      isingTorusTransfer w K *ᵥ v = r • v →
      Real.log r = ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1)))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  apply sqGridFreeEnergy_onsager_critical_iff _ hK
  intro x hx
  choose r hr v hv he using fun w => ising_transfer_positive_eigenpair w x
  have hTorus := ising_joint_onsager_of_spectrum x hx r v hr hv he
    (fun w => hspec x hx w (r w) (v w) (hr w) (hv w) (he w)) id id tendsto_id tendsto_id
  have hgrid := sqGrid_tendsto_freeEnergy x
  have hdiff := hgrid.sub hTorus
  have hzero : Tendsto (fun N : ℕ =>
      Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) x) / ((N : ℝ) + 1) ^ 2 -
        isingPeriodicPressure N N x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => 2 * |x| * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
    · have hN : 0 < (N : ℝ) + 1 := by positivity
      simp only [isingPeriodicPressure, Real.norm_eq_abs]
      rw [div_div, ← sq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2),
        div_le_iff₀ (by positivity), abs_sub_comm]
      have hId : 2 * |x| * (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 2 =
          2 * ((N : ℝ) + 1) * |x| := by field_simp
      rw [hId]
      exact abs_log_torus_sub_grid N x
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * |x|)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

end Coelestis.CriticalPhenomena
