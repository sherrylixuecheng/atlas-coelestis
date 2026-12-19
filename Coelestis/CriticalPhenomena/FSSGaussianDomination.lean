import Mathlib
import Coelestis.CriticalPhenomena.FSSMeasureReflection

/-!
# CP-18 · Gaussian domination on the periodic box

**Theory.** Fröhlich–Simon–Spencer Gaussian domination for a nearest-neighbour N-vector
type model on a periodic box: the inhomogeneous Gibbs integral
`Z(h) = ∫ exp(-(1/4) Σ_{x,y} J x y |(σ(ω x) - h x) - (σ(ω y) - h y)|²) Π_x dμ₀(ω x)`
is maximised by the zero field, `Z(h) ≤ Z(0)`. Expanding the square turns this into a
sub-Gaussian bound on the moment generating function of the bond observable
`X_h = Σ_{(x,y) bond} (h_y - h_x)·(σ_y - σ_x)` under the normalised Gibbs measure.

**Setting and assumptions.** Vertex set `(ZMod L)^d` with `L` even and nonzero; coupling
`fssGDTorusCoupling β`, equal to `β ≥ 0` on nearest-neighbour pairs `y - x = ±e_i` and `0`
otherwise; a single-spin space `S` with a finite a priori measure `μ₀`; a measurable spin
map `σ : S → ℝ^N` with bounded components (spheres `S^{N-1}` are one example); an
arbitrary field `h : (ZMod L)^d → ℝ^N`. For the MGF bound `β > 0`; for the Gibbs measure
to be a probability measure, `μ₀ ≠ 0`.

**Results.**
* `fss_le_const_of_reflection_list`: abstract maximiser argument. If each map of a list
  has a partner with `Z f² ≤ Z(f ∘ c) Z(f ∘ c')` and the composite of the list is
  constant, then `Z u ≤ Z(const)` for some constant field.
* `fssTorusGibbs_gaussianDomination`: `Z(h) ≤ Z(0)` on the torus.
* `fssTorusGibbs_expand`: `Z(h) = exp(-(β/4)‖∇h‖²) ∫ e^{-H(σ)} exp((β/2) X_h)`.
* `fssTorusGibbs_subgaussianMGF`: `X_h` has a sub-Gaussian MGF with parameter
  `(2/β) ‖∇h‖²` under `fssGDGibbsMeasure`.
* `fssGDGibbsMeasure_isProbability`, `fssGDGibbsIntegral_const`,
  `fssGDTorusGibbs_translate`: normalisation, invariance under constant shifts of the
  field, and translation invariance.

**Proof sketch.** Among the finitely many relabelled fields `h ∘ r`, `r : V → V`, pick
one maximising `Z`. Reflection Cauchy–Schwarz (CP-60, `fssTorusGibbs_reflection_sq_le`)
gives `Z(f)² ≤ Z(f ∘ ℓ) Z(f ∘ ρ)` for the two folds `ℓ`, `ρ` of the box through the planes
`x_j = -1/2, L/2 - 1/2`; translations leave `Z` unchanged. Hence precomposing a
maximiser with a fold or a translation gives another maximiser. The map
`x ↦ ℓ_j(x - e_j)` moves coordinate `j` one step towards `0` inside the half box, so its
`L`-th iterate sends coordinate `j` to `0`; composing over all `j` gives a constant map.
A maximiser composed with it is a constant field, whose integral equals `Z(0)` since only
field differences enter. For the MGF, expand the square and apply domination to the
field `(2t/β) h`.

**Not covered.** Unbounded spins (Gaussian or φ⁴ a priori measures), odd `L`, couplings
other than uniform nearest-neighbour, non-gradient bond fields in the MGF bound, the
Fourier-space infrared bound, the thermodynamic limit and long-range order.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

/-- Inhomogeneous Gibbs integral
`Z(h) = ∫ exp(-(1/4) Σ_{x,y} J x y |(σ(ω x) - h x) - (σ(ω y) - h y)|²) Π_x dμ₀(ω x)`. -/
noncomputable def fssGDGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on the periodic box `(ZMod L)^d`: `β` if `y - x = ±e_i`
for some `i`, and `0` otherwise. -/
noncomputable def fssGDTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0


/-- Oriented nearest-neighbour bonds `(x, y)` of the periodic box, `y - x = ±e_i`. -/
abbrev fssGDTorusBond (d L : ℕ) : Type :=
  {p : (Fin d → ZMod L) × (Fin d → ZMod L) //
    ∃ i, p.2 - p.1 = Pi.single i 1 ∨ p.1 - p.2 = Pi.single i 1}

/-- Pair an oriented bond field with spin differences (same formula as CP-39). -/
noncomputable def fssGDBondObservable {Ω V E K : Type*} [Fintype E] [Fintype K]
    (tail head : E → V) (spin : Ω → V → K → ℝ) (field : E → K → ℝ) (ω : Ω) : ℝ :=
  ∑ e, ∑ k, field e k * (spin ω (head e) k - spin ω (tail e) k)

/-- Squared Euclidean norm of an oriented bond field (same formula as CP-39). -/
noncomputable def fssGDBondNormSq {E K : Type*} [Fintype E] [Fintype K]
    (field : E → K → ℝ) : NNReal :=
  ⟨∑ e, ∑ k, field e k ^ 2, Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- Normalised Gibbs measure on configurations `ω : V → S`: density
`exp(-(1/4) Σ_{x,y} J x y |σ(ω x) - σ(ω y)|²) / Z(0)` against the product a priori measure. -/
noncomputable def fssGDGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssGDGibbsIntegral μ₀ σ J 0)

/-! ### Abstract maximiser argument -/

section Abstract

variable {V α : Type*}

private def IsMaxRel (Z : (V → α) → ℝ) (u : V → α) (r : V → V) : Prop :=
  ∀ s : V → V, Z (u ∘ s) ≤ Z (u ∘ r)

private def Preserves (Z : (V → α) → ℝ) (u : V → α) (c : V → V) : Prop :=
  ∀ r, IsMaxRel Z u r → IsMaxRel Z u (r ∘ c)

private theorem preserves_of_pair {Z : (V → α) → ℝ} (hZ : ∀ f, 0 ≤ Z f) (u : V → α)
    {c c' : V → V} (hcc : ∀ f, Z f ^ 2 ≤ Z (f ∘ c) * Z (f ∘ c')) : Preserves Z u c := by
  intro r hr s
  have hp := hcc (u ∘ r)
  have ha := hr (r ∘ c)
  have hb := hr (r ∘ c')
  have h0a := hZ (u ∘ (r ∘ c))
  have h0b := hZ (u ∘ (r ∘ c'))
  have hs := hr s
  change Z (u ∘ r) ^ 2 ≤ Z (u ∘ (r ∘ c)) * Z (u ∘ (r ∘ c')) at hp
  refine hs.trans ?_
  by_contra hlt
  push Not at hlt
  nlinarith

private theorem preserves_comp {Z : (V → α) → ℝ} {u : V → α} {c₁ c₂ : V → V}
    (h₁ : Preserves Z u c₁) (h₂ : Preserves Z u c₂) : Preserves Z u (c₁ ∘ c₂) :=
  fun r hr => h₂ (r ∘ c₁) (h₁ r hr)

private theorem preserves_id {Z : (V → α) → ℝ} {u : V → α} : Preserves Z u id :=
  fun _ hr => hr

private theorem preserves_iterate {Z : (V → α) → ℝ} {u : V → α} {c : V → V}
    (hc : Preserves Z u c) (n : ℕ) : Preserves Z u c^[n] := by
  induction n with
  | zero => exact preserves_id
  | succ n ih => rw [Function.iterate_succ]; exact preserves_comp ih hc

private theorem le_of_preserves_const [Finite V] [Nonempty V] {Z : (V → α) → ℝ} {u : V → α}
    {c : V → V}
    (hc : Preserves Z u c) (hconst : ∀ x y, c x = c y) : ∃ y, Z u ≤ Z (fun _ => u y) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r, -, hr⟩ := Finset.univ.exists_max_image (fun r : V → V => Z (u ∘ r))
    ⟨id, Finset.mem_univ _⟩
  have hmax : IsMaxRel Z u r := fun s => hr s (Finset.mem_univ s)
  obtain ⟨x₀⟩ := ‹Nonempty V›
  refine ⟨r (c x₀), ?_⟩
  have h1 := hc r hmax id
  have h2 : (u ∘ (r ∘ c)) = fun _ => u (r (c x₀)) := by
    funext x; simp [hconst x x₀]
  simpa [h2] using h1

/-- Abstract Gaussian-domination step. Let `Z` be a nonnegative weight on fields
`V → α` over a finite set. Suppose every map in the list `cs` comes with a partner map
such that `Z f ^ 2 ≤ Z (f ∘ c) * Z (f ∘ c')` for every field `f` (a reflection
Cauchy–Schwarz inequality, or invariance `Z (f ∘ c) = Z f` with `c' = c`), and the
composite of the list is a constant map. Then every `Z u` is bounded by `Z` of some
constant field. -/
theorem fss_le_const_of_reflection_list [Finite V] [Nonempty V] (Z : (V → α) → ℝ)
    (hZ : ∀ f, 0 ≤ Z f)
    (cs : List (V → V))
    (hcs : ∀ c ∈ cs, ∃ c' : V → V, ∀ f, Z f ^ 2 ≤ Z (f ∘ c) * Z (f ∘ c'))
    (hconst : ∀ x y, cs.foldr (· ∘ ·) id x = cs.foldr (· ∘ ·) id y) (u : V → α) :
    ∃ y, Z u ≤ Z (fun _ => u y) := by
  refine le_of_preserves_const (c := cs.foldr (· ∘ ·) id) ?_ hconst
  clear hconst
  induction cs with
  | nil => exact preserves_id
  | cons c cs ih =>
    obtain ⟨c', hc'⟩ := hcs c List.mem_cons_self
    show Preserves Z u (c ∘ cs.foldr (· ∘ ·) id)
    exact preserves_comp (preserves_of_pair hZ u hc')
      (ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)))

end Abstract

/-! ### General facts about the Gibbs integral -/

section Gibbs

variable {S : Type*} [MeasurableSpace S] {N : ℕ}

theorem fssGDGibbsIntegral_nonneg {V : Type*} [Fintype V] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) :
    0 ≤ fssGDGibbsIntegral μ₀ σ J h :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- Only differences of the field enter: a constant field gives the same integral as the
zero field. -/
theorem fssGDGibbsIntegral_const {V : Type*} [Fintype V] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (J : V → V → ℝ) (a : Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ J (fun _ => a) = fssGDGibbsIntegral μ₀ σ J 0 := by
  unfold fssGDGibbsIntegral
  simp only [Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]

theorem fssGDGibbsIntegral_reindex {V W : Type*} [Fintype V] [Fintype W] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ)
    (e : W ≃ V) :
    fssGDGibbsIntegral μ₀ σ J h =
      fssGDGibbsIntegral μ₀ σ (fun a b => J (e a) (e b)) (fun a => h (e a)) := by
  unfold fssGDGibbsIntegral
  rw [← (measurePreserving_piCongrLeft (fun _ : V => μ₀) e).integral_comp']
  congr 1
  ext ω
  congr 2
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]

end Gibbs

/-! ### The periodic box -/

section Torus

variable {d L : ℕ}

/-- Translation invariance of the nearest-neighbour coupling. -/
theorem fssGDTorusCoupling_sub (β : ℝ) (t x y : Fin d → ZMod L) :
    fssGDTorusCoupling β (x - t) (y - t) = fssGDTorusCoupling β x y := by
  unfold fssGDTorusCoupling
  simp only [sub_sub_sub_cancel_right]

/-- Translation invariance of the torus Gibbs integral. -/
theorem fssGDTorusGibbs_translate [NeZero L] {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] {N : ℕ} (σ : S → Fin N → ℝ) (β : ℝ) (t : Fin d → ZMod L)
    (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) (fun x => h (x - t)) =
      fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) h := by
  rw [fssGDGibbsIntegral_reindex μ₀ σ (fssGDTorusCoupling β) h (Equiv.subRight t)]
  simp only [Equiv.subRight_apply, fssGDTorusCoupling_sub]

/-- Left fold of the box through the reflection `x_j ↦ -1 - x_j`. -/
private def foldL (j : Fin d) (x : Fin d → ZMod L) : Fin d → ZMod L :=
  if 2 * (x j).val < L then x else fssTorusReflect j x

/-- Right fold of the box through the reflection `x_j ↦ -1 - x_j`. -/
private def foldR (j : Fin d) (x : Fin d → ZMod L) : Fin d → ZMod L :=
  if 2 * (x j).val < L then fssTorusReflect j x else x

/-- One step of the shrinking map: translate by `-e_j`, then fold. -/
private def shrink (j : Fin d) (x : Fin d → ZMod L) : Fin d → ZMod L :=
  foldL j (x - Pi.single j 1)

/-- The shrinking map on one coordinate. -/
private def shrink1 (a : ZMod L) : ZMod L :=
  if 2 * (a - 1).val < L then a - 1 else -1 - (a - 1)

private theorem shrink_apply_self (j : Fin d) (x : Fin d → ZMod L) :
    shrink j x j = shrink1 (x j) := by
  unfold shrink foldL shrink1
  simp only [Pi.sub_apply, Pi.single_eq_same]
  split_ifs <;> simp [fssTorusReflect]

private theorem shrink_apply_ne (j k : Fin d) (hkj : k ≠ j) (x : Fin d → ZMod L) :
    shrink j x k = x k := by
  unfold shrink foldL
  split_ifs <;> simp [fssTorusReflect, hkj]

private theorem val_neg_one_sub' [NeZero L] (a : ZMod L) : (-1 - a).val = L - 1 - a.val := by
  have ha := ZMod.val_lt a
  have hcast : (-1 - a : ZMod L) = ((L - 1 - a.val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [hcast, ZMod.val_cast_of_lt (by omega)]

private theorem val_sub_one [NeZero L] (hL : 2 ≤ L) (a : ZMod L) (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have h1 : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hpos : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
  rw [ZMod.val_sub (by omega), h1]

private theorem shrink1_half [NeZero L] (hEven : Even L) (a : ZMod L) :
    2 * (shrink1 a).val < L := by
  obtain ⟨M, hM⟩ := hEven
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL2 : 2 ≤ L := by omega
  have hlt := ZMod.val_lt a
  unfold shrink1
  by_cases ha : a = 0
  · subst ha
    have : (-1 - (0 - 1 : ZMod L)) = 0 := by ring
    have hv : (0 - 1 : ZMod L).val = L - 1 := by
      rw [zero_sub, show (-1 : ZMod L) = -1 - 0 by ring, val_neg_one_sub', ZMod.val_zero]
      omega
    split_ifs with hc
    · omega
    · rw [this, ZMod.val_zero]; omega
  · have hv := val_sub_one hL2 a ha
    split_ifs with h
    · exact h
    · rw [val_neg_one_sub', hv]; rw [hv] at h; omega

private theorem shrink1_le [NeZero L] (hEven : Even L) (a : ZMod L) (ha : 2 * a.val < L) :
    (shrink1 a).val ≤ a.val - 1 := by
  obtain ⟨M, hM⟩ := hEven
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL2 : 2 ≤ L := by omega
  unfold shrink1
  by_cases ha0 : a = 0
  · subst ha0
    have : (-1 - (0 - 1 : ZMod L)) = 0 := by ring
    have hv : (0 - 1 : ZMod L).val = L - 1 := by
      rw [zero_sub, show (-1 : ZMod L) = -1 - 0 by ring, val_neg_one_sub', ZMod.val_zero]
      omega
    split_ifs with hc
    · omega
    · rw [this, ZMod.val_zero]
  · have hv := val_sub_one hL2 a ha0
    split_ifs with hc
    · rw [hv]
    · omega

private theorem shrink1_iterate [NeZero L] (hEven : Even L) (a : ZMod L) (n : ℕ) :
    2 * (shrink1^[n + 1] a).val < L ∧ (shrink1^[n + 1] a).val ≤ L / 2 - 1 - n := by
  obtain ⟨M, hM⟩ := hEven
  induction n with
  | zero =>
    have h := shrink1_half ⟨M, hM⟩ a
    change 2 * (shrink1 a).val < L ∧ (shrink1 a).val ≤ L / 2 - 1 - 0
    have h2 := ZMod.val_lt (shrink1 a)
    exact ⟨h, by omega⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := shrink1_le ⟨M, hM⟩ _ ih.1
    exact ⟨shrink1_half ⟨M, hM⟩ _, by omega⟩

private theorem shrink1_iterate_eq_zero [NeZero L] (hEven : Even L) (a : ZMod L) :
    shrink1^[L] a = 0 := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have h := (shrink1_iterate hEven a n).2
  rw [← hn] at h
  rw [← ZMod.val_eq_zero]
  omega

private theorem shrink_iterate_self (j : Fin d) (x : Fin d → ZMod L) (n : ℕ) :
    (shrink j)^[n] x j = shrink1^[n] (x j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      shrink_apply_self, ih]

private theorem shrink_iterate_ne (j k : Fin d) (hkj : k ≠ j) (x : Fin d → ZMod L) (n : ℕ) :
    (shrink j)^[n] x k = x k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', shrink_apply_ne j k hkj, ih]

/-- Composite of the shrinking maps over a list of coordinates. -/
private def collapse (l : List (Fin d)) (x : Fin d → ZMod L) : Fin d → ZMod L :=
  l.foldr (fun j acc => (shrink j)^[L] ∘ acc) id x

private theorem collapse_apply [NeZero L] (hEven : Even L) (l : List (Fin d))
    (x : Fin d → ZMod L) (k : Fin d) (hk : k ∈ l) : collapse l x k = 0 := by
  induction l with
  | nil => simp at hk
  | cons j l ih =>
    simp only [collapse, List.foldr_cons, Function.comp_apply] at ih ⊢
    by_cases hkj : k = j
    · subst hkj
      rw [shrink_iterate_self, shrink1_iterate_eq_zero hEven]
    · rw [shrink_iterate_ne j k hkj]
      exact ih (List.mem_of_ne_of_mem hkj hk)

private theorem collapse_const [NeZero L] (hEven : Even L) (x : Fin d → ZMod L) :
    collapse (List.finRange d) x = 0 := by
  funext k
  exact collapse_apply hEven _ x k (List.mem_finRange k)

/-- **Gaussian domination** on the periodic box `(ZMod L)^d`, `L` even, for the
nearest-neighbour O(N)-type Gibbs integral with `β ≥ 0`, bounded measurable spins and a
finite a priori measure: `Z(h) ≤ Z(0)` for every external field `h`. -/
theorem fssTorusGibbs_gaussianDomination [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] {N : ℕ}
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 ≤ β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) h ≤
      fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) (0 : (Fin d → ZMod L) → Fin N → ℝ) := by
  set Z : ((Fin d → ZMod L) → Fin N → ℝ) → ℝ :=
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) with hZdef
  have hZ : ∀ f, 0 ≤ Z f := fun f => fssGDGibbsIntegral_nonneg μ₀ σ (fssGDTorusCoupling β) f
  have hfold (j : Fin d) : Preserves Z h (foldL j) := by
    refine preserves_of_pair hZ h (c' := foldR j) fun f => ?_
    have hl : fssReflectFieldLeft (fssTorusReflect j) (fun x => 2 * (x j).val < L) f =
        f ∘ foldL j := by
      funext x; simp only [fssReflectFieldLeft, foldL, Function.comp_apply]; split_ifs <;> rfl
    have hr : fssReflectFieldRight (fssTorusReflect j) (fun x => 2 * (x j).val < L) f =
        f ∘ foldR j := by
      funext x; simp only [fssReflectFieldRight, foldR, Function.comp_apply]; split_ifs <;> rfl
    have := fssTorusGibbs_reflection_sq_le hEven j μ₀ hσm hσb hβ f
    rw [hl, hr] at this
    exact this
  have htrans (j : Fin d) : Preserves Z h (fun x => x - Pi.single j 1) := by
    refine preserves_of_pair hZ h (c' := fun x => x - Pi.single j 1) fun f => ?_
    have : Z (fun x => f (x - Pi.single j 1)) = Z f :=
      fssGDTorusGibbs_translate μ₀ σ β (Pi.single j 1) f
    change Z f ^ 2 ≤ Z (fun x => f (x - Pi.single j 1)) * Z (fun x => f (x - Pi.single j 1))
    rw [this, pow_two]
  have hshrink (j : Fin d) : Preserves Z h (shrink j) :=
    preserves_comp (hfold j) (htrans j)
  have hcollapse (l : List (Fin d)) : Preserves Z h (collapse l) := by
    induction l with
    | nil => exact preserves_id
    | cons j l ih =>
      show Preserves Z h ((shrink j)^[L] ∘ collapse l)
      exact preserves_comp (preserves_iterate (hshrink j) L) ih
  obtain ⟨y, hy⟩ := le_of_preserves_const (hcollapse (List.finRange d))
    (fun x y => by rw [collapse_const hEven, collapse_const hEven])
  refine hy.trans (le_of_eq ?_)
  exact fssGDGibbsIntegral_const μ₀ σ _ (h y)

end Torus

/-! ### Gibbs integrand, measurability and normalisation -/

theorem fssGDBondNormSq_coe {E K : Type*} [Fintype E] [Fintype K] (field : E → K → ℝ) :
    (fssGDBondNormSq field : ℝ) = ∑ e, ∑ k, field e k ^ 2 := rfl

section Measure

variable {S : Type*} [MeasurableSpace S] {N : ℕ}

private theorem integrand_integrable {V : Type*} [Fintype V] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (J : V → V → ℝ)
    (hJ : ∀ x y, 0 ≤ J x y) (g : V → Fin N → ℝ) :
    Integrable (fun ω : V → S => Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - g x k) - (σ (ω y) k - g y k)) ^ 2)) (Measure.pi fun _ => μ₀) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ ∑ x, ∑ y, J x y *
        ∑ k, ((σ (ω x) k - g x k) - (σ (ω y) k - g y k)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hJ x y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith

/-- The Gibbs measure is a probability measure when the a priori measure is nonzero
and the coupling is nonnegative. -/
theorem fssGDGibbsMeasure_isProbability {V : Type*} [Fintype V] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) :
    IsProbabilityMeasure (fssGDGibbsMeasure μ₀ σ J) := by
  have hint := integrand_integrable μ₀ hσm J hJ 0
  simp only [Pi.zero_apply, sub_zero] at hint
  have hZ0 : fssGDGibbsIntegral μ₀ σ J 0 =
      ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
        ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) ∂(Measure.pi fun _ => μ₀) := by
    unfold fssGDGibbsIntegral
    simp only [Pi.zero_apply, sub_zero]
  have : NeZero (Measure.pi fun _ : V => μ₀) := ⟨fun h0 => by
    have h1 := congrArg (fun m : Measure (V → S) => m Set.univ) h0
    simp only [Measure.pi_univ, FunLike.coe_zero, Pi.zero_apply,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Measure.measure_univ_eq_zero] at h1
    obtain ⟨_, h2⟩ := h1
    exact NeZero.ne μ₀ h2⟩
  have hpos : 0 < fssGDGibbsIntegral μ₀ σ J 0 := by
    rw [hZ0]; exact integral_exp_pos hint
  constructor
  unfold fssGDGibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, ← hZ0, div_self hpos.ne', ENNReal.ofReal_one]
  · exact hint.div_const _
  · exact Filter.Eventually.of_forall fun ω => div_nonneg (Real.exp_pos _).le hpos.le

end Measure

/-! ### Expanding the square on the torus -/

section Expand

variable {d L : ℕ} {N : ℕ}

private theorem torus_bond_sum [NeZero L] (β : ℝ)
    (F : (Fin d → ZMod L) → (Fin d → ZMod L) → ℝ) :
    ∑ x, ∑ y, fssGDTorusCoupling β x y * F x y =
      β * ∑ e : fssGDTorusBond d L, F e.1.1 e.1.2 := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun x y => fssGDTorusCoupling β x y * F x y)]
  simp only [fssGDTorusCoupling, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_subtype (p := fun p : (Fin d → ZMod L) × (Fin d → ZMod L) =>
    ∃ i, p.2 - p.1 = Pi.single i 1 ∨ p.1 - p.2 = Pi.single i 1)
    (Finset.univ.filter _) (fun p => by simp)]

private theorem torus_exponent [NeZero L] (β : ℝ) (s g : (Fin d → ZMod L) → Fin N → ℝ) :
    ∑ x, ∑ y, fssGDTorusCoupling β x y * ∑ k, ((s x k - g x k) - (s y k - g y k)) ^ 2 =
      ∑ x, ∑ y, fssGDTorusCoupling β x y * ∑ k, (s x k - s y k) ^ 2
        - 2 * β * fssGDBondObservable (fun e : fssGDTorusBond d L => e.1.1) (fun e => e.1.2)
            (fun (_ : Unit) x k => s x k) (fun e k => g e.1.2 k - g e.1.1 k) ()
        + β * (fssGDBondNormSq (fun e : fssGDTorusBond d L => fun k =>
            g e.1.2 k - g e.1.1 k) : ℝ) := by
  rw [torus_bond_sum, torus_bond_sum, fssGDBondNormSq_coe]
  simp only [fssGDBondObservable]
  have : ∑ e : fssGDTorusBond d L, ∑ k,
      ((s e.1.1 k - g e.1.1 k) - (s e.1.2 k - g e.1.2 k)) ^ 2 =
      ∑ e : fssGDTorusBond d L, ∑ k, (s e.1.1 k - s e.1.2 k) ^ 2
        - 2 * ∑ e : fssGDTorusBond d L, ∑ k,
            (g e.1.2 k - g e.1.1 k) * (s e.1.2 k - s e.1.1 k)
        + ∑ e : fssGDTorusBond d L, ∑ k, (g e.1.2 k - g e.1.1 k) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]
  ring

/-- **Expanding the square.** On the torus,
`Z(h) = exp(-(β/4) ‖∇h‖²) ∫ exp(-(1/4) Σ J |∇σ|²) exp((β/2) X_h) dμ₀^V`, where
`X_h = Σ_{bonds} (h_y - h_x)·(σ_y - σ_x)` is the bond observable of the gradient field and
`‖∇h‖²` its squared norm, both summed over oriented nearest-neighbour bonds. -/
theorem fssTorusGibbs_expand [NeZero L] {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (β : ℝ) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β) h =
      Real.exp (-(β / 4) * (fssGDBondNormSq (fun e : fssGDTorusBond d L => fun k =>
          h e.1.2 k - h e.1.1 k) : ℝ)) *
        ∫ ω, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, fssGDTorusCoupling β x y *
            ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) *
          Real.exp (β / 2 * fssGDBondObservable (fun e : fssGDTorusBond d L => e.1.1)
            (fun e => e.1.2) (fun ω x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k) ω)
          ∂(Measure.pi fun _ => μ₀) := by
  unfold fssGDGibbsIntegral
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [torus_exponent β (fun x k => σ (ω x) k) h]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [fssGDBondObservable]
  ring

end Expand

section SubGaussian

variable {d L : ℕ} {N : ℕ}

private theorem bondObservable_smul {Ω V E K : Type*} [Fintype E] [Fintype K]
    (tail head : E → V) (spin : Ω → V → K → ℝ) (g : V → K → ℝ) (c : ℝ) (ω : Ω) :
    fssGDBondObservable tail head spin (fun e k => c * g (head e) k - c * g (tail e) k) ω =
      c * fssGDBondObservable tail head spin (fun e k => g (head e) k - g (tail e) k) ω := by
  simp only [fssGDBondObservable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem bondNormSq_smul {V E K : Type*} [Fintype E] [Fintype K]
    (tail head : E → V) (g : V → K → ℝ) (c : ℝ) :
    (fssGDBondNormSq (fun e k => c * g (head e) k - c * g (tail e) k) : ℝ) =
      c ^ 2 * (fssGDBondNormSq (fun e k => g (head e) k - g (tail e) k) : ℝ) := by
  rw [fssGDBondNormSq_coe, fssGDBondNormSq_coe, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Gaussian domination as a sub-Gaussian MGF bound.** Under the normalised torus Gibbs
measure, the bond observable `X_h` of every gradient field `∇h` satisfies
`E[exp(t X_h)] ≤ exp((2/β) ‖∇h‖² t² / 2)`, the hypothesis of CP-39 with
`invJ = 2/β`. -/
theorem fssTorusGibbs_subgaussianMGF [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    ProbabilityTheory.HasSubgaussianMGF
      (fssGDBondObservable (fun e : fssGDTorusBond d L => e.1.1) (fun e => e.1.2)
        (fun ω x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k))
      (Real.toNNReal (2 / β) *
        fssGDBondNormSq (fun e : fssGDTorusBond d L => fun k => h e.1.2 k - h e.1.1 k))
      (fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β)) := by
  set X := fssGDBondObservable (fun e : fssGDTorusBond d L => e.1.1) (fun e => e.1.2)
    (fun (ω : (Fin d → ZMod L) → S) x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k)
    with hX
  set M : ℝ := (fssGDBondNormSq (fun e : fssGDTorusBond d L => fun k =>
    h e.1.2 k - h e.1.1 k) : ℝ) with hM
  set Z0 := fssGDGibbsIntegral μ₀ σ (fssGDTorusCoupling β)
    (0 : (Fin d → ZMod L) → Fin N → ℝ) with hZ0
  set A : ((Fin d → ZMod L) → S) → ℝ := fun ω => ∑ x, ∑ y, fssGDTorusCoupling β x y *
    ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2 with hA
  have hJ : ∀ x y : Fin d → ZMod L, 0 ≤ fssGDTorusCoupling β x y := by
    intro x y; unfold fssGDTorusCoupling; split_ifs <;> linarith
  have hZ0nn : 0 ≤ Z0 := fssGDGibbsIntegral_nonneg μ₀ σ _ _
  -- the integrand of `Z(g)` for `g = (2t/β) h`
  let G : ℝ → ((Fin d → ZMod L) → S) → ℝ := fun t ω =>
    Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, fssGDTorusCoupling β x y *
      ∑ k, ((σ (ω x) k - 2 * t / β * h x k) - (σ (ω y) k - 2 * t / β * h y k)) ^ 2)
  have hGint (t : ℝ) : Integrable (G t) (Measure.pi fun _ => μ₀) :=
    integrand_integrable μ₀ hσm _ hJ (fun x k => 2 * t / β * h x k)
  have hGZ (t : ℝ) : ∫ ω, G t ω ∂(Measure.pi fun _ => μ₀) ≤ Z0 :=
    fssTorusGibbs_gaussianDomination hEven μ₀ hσm hσb hβ.le (fun x k => 2 * t / β * h x k)
  have hpoint (t : ℝ) (ω : (Fin d → ZMod L) → S) :
      Real.exp (-(1 / 4 : ℝ) * A ω) / Z0 * Real.exp (t * X ω) =
        (Z0⁻¹ * Real.exp (t ^ 2 * M / β)) * G t ω := by
    simp only [G]
    rw [torus_exponent β (fun x k => σ (ω x) k) (fun x k => 2 * t / β * h x k),
      bondObservable_smul, bondNormSq_smul]
    rw [div_eq_inv_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    simp only [hA, hX, hM, fssGDBondObservable]
    field_simp
    ring
  have hdens : Measurable fun ω : (Fin d → ZMod L) → S =>
      ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * A ω) / Z0) := by
    simp only [hA]; fun_prop
  have hfin : ∀ᵐ ω ∂(Measure.pi fun _ => μ₀),
      ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * A ω) / Z0) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have htoReal (ω : (Fin d → ZMod L) → S) :
      (ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * A ω) / Z0)).toReal =
        Real.exp (-(1 / 4 : ℝ) * A ω) / Z0 :=
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ0nn)
  have hμ : fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β) =
      (Measure.pi fun _ => μ₀).withDensity fun ω =>
        ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * A ω) / Z0) := rfl
  constructor
  · intro t
    rw [hμ, integrable_withDensity_iff_integrable_smul' hdens hfin]
    simp only [htoReal, smul_eq_mul, hpoint]
    exact (hGint t).const_mul _
  · intro t
    rw [ProbabilityTheory.mgf, hμ, integral_withDensity_eq_integral_toReal_smul hdens hfin]
    simp only [htoReal, smul_eq_mul, hpoint]
    rw [integral_const_mul]
    have hc : ((Real.toNNReal (2 / β) * fssGDBondNormSq (fun e : fssGDTorusBond d L =>
        fun k => h e.1.2 k - h e.1.1 k) : NNReal) : ℝ) * t ^ 2 / 2 = t ^ 2 * M / β := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
      field_simp
      rw [hM]
      ring
    rw [hc]
    have hle : Z0⁻¹ * ∫ ω, G t ω ∂(Measure.pi fun _ => μ₀) ≤ 1 := by
      rcases hZ0nn.eq_or_lt with h0 | h0
      · rw [← h0, inv_zero, zero_mul]; exact zero_le_one
      · rw [inv_mul_le_iff₀ h0, mul_one]; exact hGZ t
    calc Z0⁻¹ * Real.exp (t ^ 2 * M / β) * ∫ ω, G t ω ∂(Measure.pi fun _ => μ₀)
        = Real.exp (t ^ 2 * M / β) * (Z0⁻¹ * ∫ ω, G t ω ∂(Measure.pi fun _ => μ₀)) := by ring
      _ ≤ Real.exp (t ^ 2 * M / β) * 1 :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * M / β) := mul_one _

end SubGaussian

end Coelestis.CriticalPhenomena
