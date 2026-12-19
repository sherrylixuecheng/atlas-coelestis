import Mathlib

/-!
# NE-16 · Finite-state Markov jump generators: stationary law, Poisson equation,
semigroup and the variance rate of additive functionals

Infrastructure for the thermodynamic uncertainty relation (NE-16). The network
drafts take as inputs a stationary law, a centered Poisson corrector and a
variance-rate formula. This file derives these inputs from a finite generator.

Setting. A finite state type `S` and a real matrix `Q` with `Q x y ≥ 0` for
`x ≠ y` and zero row sums (`IsMarkovGenerator`). Irreducibility
(`IsIrreducibleGenerator`) means that every `x` reaches every `y` along a chain
of positive rates (`Relation.ReflTransGen`).

Results.
* Maximum principle: harmonic functions (`Q g = 0`) are constant.
* Stationary law: there is a probability vector `π` with `π Q = 0` and every
  entry positive. Any two normalized left null vectors of `Q` coincide, with no
  sign assumption. Existence uses `det Q = 0` from `Q 1 = 0`; positivity uses
  the stationarity of `|π|` and backward propagation of zeros along positive rates.
* Fredholm alternative: `Q g = h` is solvable iff `∑ π h = 0`. Solutions differ
  by constants, and exactly one solution is `π`-centered.
* Semigroup `P(t) = exp(t Q)` (Mathlib `NormedSpace.exp`): forward and backward
  Kolmogorov equations entrywise, rows summing to one, `π P(t) = π`, and entries
  in `[0, 1]` for `t ≥ 0`. Nonnegativity writes `Q = A - c I` with `A ≥ 0`.
* Variance rate. Let `C(r) = ∑ₓ π x h x (P(r) h) x` and
  `V(t) = 2 ∫₀ᵗ ∫₀ˢ C(s - u) du ds`. For `π`-centered `h` and `Q g = h`,
  `V(t) = -2 t ∑ π h g + 2 (∑ π h P(t) g₂ - ∑ π h g₂)` with `Q g₂ = g` exactly,
  and `V(t) / t → -2 ∑ₓ π x h x g x`. No spectral gap is used: the remainder
  is bounded because `P(t)` is stochastic.

Not covered. No path measure is constructed. `V(t)` is the semigroup
expression for the second moment of `∫₀ᵗ h(X_s) ds` under the stationary chain,
and is not derived from a process. The result concerns additive functionals of
the state, not jump-counting currents. The draft variance rate in
`NetworkCurrentBound` for antisymmetric edge currents is therefore not derived
here. Convergence `P(t) → 1 πᵀ` is not proved.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Matrix

variable {S : Type*} [Fintype S]

/-- A generator (Q-matrix) on a finite state space: nonnegative off-diagonal
rates and zero row sums. -/
def IsMarkovGenerator (Q : Matrix S S ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 ≤ Q x y) ∧ ∀ x, ∑ y, Q x y = 0

/-- Irreducibility: every state reaches every other along jumps of positive rate. -/
def IsIrreducibleGenerator (Q : Matrix S S ℝ) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y

/-- The generator acting on a function, written with rate times increment. -/
theorem markov_mulVec_eq_increment (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (f : S → ℝ) (x : S) : (Q *ᵥ f) x = ∑ y, Q x y * (f y - f x) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hgen.2 x, zero_mul,
    sub_zero, mulVec, dotProduct]

/-- Maximum principle: only constants are harmonic for an irreducible generator. -/
theorem markov_harmonic_const (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (hirr : IsIrreducibleGenerator Q) [Nonempty S] (g : S → ℝ) (hg : Q *ᵥ g = 0) :
    ∃ c : ℝ, ∀ x, g x = c := by
  obtain ⟨o, _, ho⟩ := Finset.exists_max_image (Finset.univ : Finset S) g Finset.univ_nonempty
  have hmax (i : S) := ho i (Finset.mem_univ i)
  have hstep (i j : S) (hi : g i = g o) (hj : 0 < Q i j) : g j = g o := by
    have hn (n : S) : 0 ≤ Q i n * (g i - g n) := by
      by_cases hin : i = n
      · subst hin; simp
      · rw [hi]; exact mul_nonneg (hgen.1 i n hin) (sub_nonneg.mpr (hmax n))
    have hsum : (∑ n, Q i n * (g i - g n)) = 0 := by
      have h' := markov_mulVec_eq_increment Q hgen g i
      rw [hg] at h'
      calc _ = -(∑ n, Q i n * (g n - g i)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
        _ = 0 := by rw [← h']; simp
    have hjle : Q i j * (g i - g j) ≤ ∑ n, Q i n * (g i - g n) :=
      Finset.single_le_sum (f := fun n => Q i n * (g i - g n)) (fun n _ => hn n)
        (Finset.mem_univ j)
    have hz : Q i j * (g i - g j) = 0 := le_antisymm (hjle.trans_eq hsum) (hn j)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hj.ne')
    exact he.symm.trans hi
  have hpath (i : S) (h : Relation.ReflTransGen (fun a b => 0 < Q a b) o i) : g i = g o := by
    induction h with
    | refl => rfl
    | tail _ hj ih => exact hstep _ _ ih hj
  exact ⟨g o, fun i => hpath i (hirr o i)⟩

/-- For a stationary signed measure, `|π| Q` has nonnegative entries. -/
theorem markov_abs_vecMul_nonneg (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (y : S) : 0 ≤ ((fun x => |π x|) ᵥ* Q) y := by
  obtain ⟨ε, hε1, hεy⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * π y = |π y| := by
    rcases le_or_gt 0 (π y) with h | h
    · exact ⟨1, by simp, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by simp [abs_of_neg h]⟩
  have hterm (x : S) : 0 ≤ |π x| * Q x y - ε * (π x * Q x y) := by
    by_cases hxy : x = y
    · subst hxy; rw [← mul_assoc, hεy]; simp
    · have hq := hgen.1 x y hxy
      have : ε * π x ≤ |π x| := by
        calc ε * π x ≤ |ε * π x| := le_abs_self _
          _ = |π x| := by rw [abs_mul, hε1, one_mul]
      nlinarith
  have hzero : ∑ x, π x * Q x y = 0 := congrFun hπ y
  have := Finset.sum_nonneg (s := Finset.univ) fun x (_ : x ∈ Finset.univ) => hterm x
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero] at this
  simpa [vecMul, dotProduct] using this

/-- If `π` is stationary then so is `|π|`. -/
theorem markov_abs_stationary (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) : (fun x => |π x|) ᵥ* Q = 0 := by
  have htot : ∑ y, ((fun x => |π x|) ᵥ* Q) y = 0 := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hgen.2]
  funext y
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun z _ => markov_abs_vecMul_nonneg Q hgen π hπ z)).mp htot y (Finset.mem_univ y)

/-- A stationary measure with one positive entry is positive everywhere. -/
theorem markov_stationary_pos_of_pos (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (hirr : IsIrreducibleGenerator Q) (π : S → ℝ) (hπ : π ᵥ* Q = 0)
    (x₀ : S) (hx₀ : 0 < π x₀) : ∀ x, 0 < π x := by
  have habs := markov_abs_stationary Q hgen π hπ
  set μ : S → ℝ := fun x => |π x| + π x with hμ
  have hμnn (x : S) : 0 ≤ μ x := by simp only [hμ]; linarith [neg_abs_le (π x)]
  have hμstat : μ ᵥ* Q = 0 := by
    have : μ = (fun x => |π x|) + π := rfl
    rw [this, add_vecMul, habs, hπ, add_zero]
  -- Zeros of `μ` propagate backwards along positive rates.
  have hback (x y : S) (hxy : 0 < Q x y) (hy : μ y = 0) : μ x = 0 := by
    have hsum : ∑ z, μ z * Q z y = 0 := congrFun hμstat y
    have hnn (z : S) : 0 ≤ μ z * Q z y := by
      by_cases hzy : z = y
      · subst hzy; simp [hy]
      · exact mul_nonneg (hμnn z) (hgen.1 z y hzy)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hnn z)).mp hsum x
      (Finset.mem_univ x)
    exact (mul_eq_zero.mp this).resolve_right hxy.ne'
  intro x
  by_contra hx
  have hμx : μ x = 0 := by
    have : |π x| = -π x := abs_of_nonpos (not_lt.mp hx)
    simp [hμ, this]
  have hreach : ∀ z, Relation.ReflTransGen (fun a b => 0 < Q a b) z x → μ z = 0 := by
    intro z hz
    induction hz using Relation.ReflTransGen.head_induction_on with
    | refl => exact hμx
    | head hab _ ih => exact hback _ _ hab ih
  have h0 := hreach x₀ (hirr x₀ x)
  have : μ x₀ = 2 * π x₀ := by simp [hμ, abs_of_pos hx₀]; ring
  linarith

/-- Existence of a strictly positive stationary probability vector. -/
theorem markov_stationary_exists [Nonempty S] (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (hirr : IsIrreducibleGenerator Q) :
    ∃ π : S → ℝ, (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* Q = 0 := by
  classical
  have hdet : Q.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h (Classical.arbitrary S)
      simp at this
    · funext x
      simp [mulVec, dotProduct, hgen.2 x]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨w, hw, x₀, hx₀⟩ : ∃ w : S → ℝ, w ᵥ* Q = 0 ∧ ∃ x, 0 < w x := by
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨-v, by rw [neg_vecMul, hv, neg_zero], x, by simp; linarith⟩
    · exact ⟨v, hv, x, h⟩
  have hpos := markov_stationary_pos_of_pos Q hgen hirr w hw x₀ hx₀
  have hsum : 0 < ∑ x, w x := Finset.sum_pos (fun x _ => hpos x) Finset.univ_nonempty
  refine ⟨(∑ x, w x)⁻¹ • w, fun x => ?_, ?_, ?_⟩
  · simpa using mul_pos (inv_pos.mpr hsum) (hpos x)
  · simp [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  · rw [smul_vecMul, hw, smul_zero]

/-- Centered Poisson corrector: for a normalized stationary vector `π` and a
`π`-centered source `h`, the equation `Q g = h` has exactly one `π`-centered
solution. -/
theorem markov_poisson_centered_existsUnique [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1)
    (h : S → ℝ) (hh : π ⬝ᵥ h = 0) :
    ∃! g : S → ℝ, π ⬝ᵥ g = 0 ∧ Q *ᵥ g = h := by
  let average : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => π ⬝ᵥ f
      map_add' := dotProduct_add π
      map_smul' := fun c f => by simp [dotProduct_smul] }
  have havg (f : S → ℝ) : average f = π ⬝ᵥ f := rfl
  have hcent (f : S → ℝ) : π ⬝ᵥ (Q *ᵥ f) = 0 := by
    rw [dotProduct_mulVec, hπ, zero_dotProduct]
  let Z := LinearMap.ker average
  let L : Z →ₗ[ℝ] Z :=
    LinearMap.codRestrict Z (Q.mulVecLin.domRestrict Z) (fun f => by
      change average (Q *ᵥ (f : S → ℝ)) = 0
      rw [havg, hcent])
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hf₀ : Q *ᵥ (f : S → ℝ) = 0 := congrArg Subtype.val hf
    obtain ⟨c, hc⟩ := markov_harmonic_const Q hgen hirr f hf₀
    have hcenter : average f = 0 := f.property
    rw [havg, show (f : S → ℝ) = fun _ => c from funext hc] at hcenter
    simp only [dotProduct, ← Finset.sum_mul, hnorm, one_mul] at hcenter
    apply Subtype.ext
    exact funext fun i => (hc i).trans hcenter
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  let hZ : Z := ⟨h, by change average h = 0; rw [havg, hh]⟩
  obtain ⟨g, hg⟩ := hsurj hZ
  refine ⟨g, ⟨g.property, congrArg Subtype.val hg⟩, ?_⟩
  intro g' hg'
  let gZ : Z := ⟨g', by change average g' = 0; rw [havg, hg'.1]⟩
  have hgg : L gZ = L g := by
    apply Subtype.ext
    change Q *ᵥ g' = Q *ᵥ (g : S → ℝ)
    rw [hg'.2, show Q *ᵥ (g : S → ℝ) = h from congrArg Subtype.val hg]
  exact congrArg Subtype.val (hinj hgg)

/-- Fredholm alternative: `Q g = h` is solvable iff `h` is `π`-centered. -/
theorem markov_poisson_solvable_iff [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1) (h : S → ℝ) :
    (∃ g : S → ℝ, Q *ᵥ g = h) ↔ π ⬝ᵥ h = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [dotProduct_mulVec, hπ, zero_dotProduct]
  · intro hh
    obtain ⟨g, hg, _⟩ := markov_poisson_centered_existsUnique Q hgen hirr π hπ hnorm h hh
    exact ⟨g, hg.2⟩

/-- Solutions of the Poisson equation differ by additive constants. -/
theorem markov_poisson_unique_up_to_const [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (g g' : S → ℝ) (hgg : Q *ᵥ g = Q *ᵥ g') : ∃ c : ℝ, ∀ x, g x = g' x + c := by
  obtain ⟨c, hc⟩ := markov_harmonic_const Q hgen hirr (g - g') (by
    rw [mulVec_sub, hgg, sub_self])
  exact ⟨c, fun x => by have := hc x; simp only [Pi.sub_apply] at this; linarith⟩

/-- Uniqueness of the stationary probability vector (no sign assumption). -/
theorem markov_stationary_unique [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π π' : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1)
    (hπ' : π' ᵥ* Q = 0) (hnorm' : ∑ x, π' x = 1) : π' = π := by
  classical
  funext x
  let h : S → ℝ := fun y => (if y = x then 1 else 0) - π x
  have hh : π ⬝ᵥ h = 0 := by
    simp [h, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm]
  obtain ⟨g, hg⟩ := (markov_poisson_solvable_iff Q hgen hirr π hπ hnorm h).mpr hh
  have h' : π' ⬝ᵥ h = 0 := by rw [← hg, dotProduct_mulVec, hπ', zero_dotProduct]
  simp [h, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm'] at h'
  linarith

/-- The stationarity equation in weak form against every test function, as
used by the network drafts: `∑ₓ π x ∑ᵧ Q x y (u y - u x) = 0`. -/
theorem markov_stationary_weak (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (u : S → ℝ) :
    ∑ x, π x * ∑ y, Q x y * (u y - u x) = 0 := by
  have := dotProduct_mulVec π Q u
  rw [hπ, zero_dotProduct] at this
  rw [← this]
  simp only [dotProduct, markov_mulVec_eq_increment Q hgen]

section Semigroup

variable [DecidableEq S]

/-- The transition semigroup `P(t) = exp(t Q)`. -/
noncomputable def markovSemigroup (Q : Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  NormedSpace.exp (t • Q)

/-- `P(0)` is the identity. -/
theorem markovSemigroup_zero (Q : Matrix S S ℝ) : markovSemigroup Q 0 = 1 := by
  simp [markovSemigroup, NormedSpace.exp_zero]

/-- Forward Kolmogorov equation `P' = P Q`, entrywise. -/
theorem markovSemigroup_hasDerivAt_forward (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun s => markovSemigroup Q s i j) ((markovSemigroup Q t * Q) i j) t := by
  let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix S S ℝ →L[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q t)

/-- Backward Kolmogorov equation `P' = Q P`, entrywise. -/
theorem markovSemigroup_hasDerivAt_backward (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun s => markovSemigroup Q s i j) ((Q * markovSemigroup Q t) i j) t := by
  let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix S S ℝ →L[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t)

/-- Rows of `P(t)` sum to one, for every real `t`. -/
theorem markovSemigroup_row_sum (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (i : S) : ∑ j, markovSemigroup Q t i j = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ j, markovSemigroup Q r i j) 0 s := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      fun j (_ : j ∈ Finset.univ) => markovSemigroup_hasDerivAt_forward Q s i j
    convert this using 1
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hgen.2]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hconst, markovSemigroup_zero]
  simp [Matrix.one_apply]

/-- The stationary vector is invariant: `π P(t) = π`, for every real `t`. -/
theorem markovSemigroup_stationary (Q : Matrix S S ℝ) (π : S → ℝ) (hπ : π ᵥ* Q = 0)
    (t : ℝ) : π ᵥ* markovSemigroup Q t = π := by
  funext j
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ i, π i * markovSemigroup Q r i j) 0 s := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      fun i (_ : i ∈ Finset.univ) => (markovSemigroup_hasDerivAt_backward Q s i j).const_mul (π i)
    convert this using 1
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have (k : S) : ∑ i, π i * (Q i k * markovSemigroup Q s k j) =
        (π ᵥ* Q) k * markovSemigroup Q s k j := by
      simp only [vecMul, dotProduct, Finset.sum_mul, mul_assoc]
    simp [this, hπ]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change ∑ i, π i * markovSemigroup Q t i j = π j
  rw [hconst, markovSemigroup_zero]
  simp [Matrix.one_apply]

/-- Powers of an entrywise nonnegative matrix are entrywise nonnegative. -/
theorem markov_matrix_pow_nonneg (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

/-- Entries of `exp (t A)` are nonnegative when `A` is entrywise nonnegative and `t ≥ 0`. -/
theorem markov_exp_smul_nonneg (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (t : ℝ) (ht : 0 ≤ t) (i j : S) : 0 ≤ NormedSpace.exp (t • A) i j := by
  have hpow := markov_matrix_pow_nonneg (t • A) (fun x y => by
    simpa using mul_nonneg ht (hA x y))
  let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (t • A)]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A)
  rw [Matrix.tsum_apply hs]
  exact tsum_nonneg fun n => by
    simpa using mul_nonneg (by positivity) (hpow n i j)

/-- `P(t)` has nonnegative entries for `t ≥ 0`. -/
theorem markovSemigroup_nonneg (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (ht : 0 ≤ t) (i j : S) : 0 ≤ markovSemigroup Q t i j := by
  let _ : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  set c : ℝ := ∑ x, |Q x x|
  set A : Matrix S S ℝ := Q + c • 1
  have hA (x y : S) : 0 ≤ A x y := by
    by_cases hxy : x = y
    · subst hxy
      have : |Q x x| ≤ c := Finset.single_le_sum (f := fun x => |Q x x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      simp [A]
      linarith [neg_abs_le (Q x x)]
    · simp [A, hxy, hgen.1 x y hxy]
  have hsplit : t • Q = t • A + algebraMap ℝ (Matrix S S ℝ) (-(t * c)) := by
    simp [A, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, neg_smul]
  have hexp : markovSemigroup Q t =
      NormedSpace.exp (t • A) * algebraMap ℝ (Matrix S S ℝ) (NormedSpace.exp (-(t * c))) := by
    rw [markovSemigroup, hsplit, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _)]
    congr 1
    exact (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix S S ℝ) (-(t * c))).symm
  rw [hexp, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Matrix.smul_apply,
    smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  exact mul_nonneg (Real.exp_pos _).le (markov_exp_smul_nonneg A hA t ht i j)

/-- Each entry of `P(t)` lies in `[0, 1]` for `t ≥ 0`. -/
theorem markovSemigroup_le_one (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (ht : 0 ≤ t) (i j : S) : markovSemigroup Q t i j ≤ 1 := by
  rw [← markovSemigroup_row_sum Q hgen t i]
  exact Finset.single_le_sum (f := fun k => markovSemigroup Q t i k)
    (fun k _ => markovSemigroup_nonneg Q hgen t ht i k) (Finset.mem_univ j)

end Semigroup

section Variance

variable [DecidableEq S]

open Filter Topology

/-- Stationary autocovariance `C(r) = ∑ₓ π x h x (P(r) h) x`, i.e. `E_π[h(X₀) h(X_r)]`
for the chain started in `π`. -/
noncomputable def markovStationaryCovariance (Q : Matrix S S ℝ) (π h : S → ℝ) (r : ℝ) : ℝ :=
  ∑ x, π x * h x * (markovSemigroup Q r *ᵥ h) x

/-- The semigroup expression for the second moment of `∫₀ᵗ h(X_s) ds` under the
stationary chain: `2 ∫₀ᵗ ∫₀ˢ C(s - u) du ds`. -/
noncomputable def markovAdditiveSecondMoment (Q : Matrix S S ℝ) (π h : S → ℝ) (t : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, markovStationaryCovariance Q π h (s - u)

/-- `d/dr ∑ₓ π x h x (P(r) w) x = ∑ₓ π x h x (P(r) Q w) x`. -/
theorem markov_pairing_hasDerivAt (Q : Matrix S S ℝ) (π h w : S → ℝ) (s : ℝ) :
    HasDerivAt (fun r => ∑ x, π x * h x * (markovSemigroup Q r *ᵥ w) x)
      (∑ x, π x * h x * (markovSemigroup Q s *ᵥ (Q *ᵥ w)) x) s := by
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.const_mul
  rw [mulVec_mulVec]
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ =>
    (markovSemigroup_hasDerivAt_forward Q s x j).mul_const (w j)

/-- Integrated form: `∫ₐᵇ ∑ π h (P(r) Q w) dr = [∑ π h (P(r) w)]ₐᵇ`. -/
theorem markov_pairing_integral (Q : Matrix S S ℝ) (π h w : S → ℝ) (a b : ℝ) :
    ∫ r in a..b, ∑ x, π x * h x * (markovSemigroup Q r *ᵥ (Q *ᵥ w)) x =
      (∑ x, π x * h x * (markovSemigroup Q b *ᵥ w) x) -
        ∑ x, π x * h x * (markovSemigroup Q a *ᵥ w) x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · exact fun s _ => markov_pairing_hasDerivAt Q π h w s
  · apply Continuous.intervalIntegrable
    exact continuous_iff_continuousAt.2 fun s =>
      (markov_pairing_hasDerivAt Q π h (Q *ᵥ w) s).continuousAt

/-- Exact finite-time formula. If `Q g = h` and `Q g₂ = g`, then
`2 ∫₀ᵗ ∫₀ˢ C(s-u) du ds = -2 t ∑ π h g + 2 (∑ π h (P(t) g₂) - ∑ π h g₂)`. -/
theorem markov_additive_second_moment_eq (Q : Matrix S S ℝ) (π h g g₂ : S → ℝ)
    (hg : Q *ᵥ g = h) (hg₂ : Q *ᵥ g₂ = g) (t : ℝ) :
    markovAdditiveSecondMoment Q π h t =
      -2 * t * (∑ x, π x * h x * g x) +
        2 * ((∑ x, π x * h x * (markovSemigroup Q t *ᵥ g₂) x) - ∑ x, π x * h x * g₂ x) := by
  have hinner (s : ℝ) : ∫ u in (0 : ℝ)..s, markovStationaryCovariance Q π h (s - u) =
      (∑ x, π x * h x * (markovSemigroup Q s *ᵥ g) x) - ∑ x, π x * h x * g x := by
    rw [intervalIntegral.integral_comp_sub_left (fun r => markovStationaryCovariance Q π h r) s]
    simp only [sub_self, sub_zero, markovStationaryCovariance]
    have key := markov_pairing_integral Q π h g 0 s
    rw [hg] at key
    rw [key, markovSemigroup_zero, one_mulVec]
  have hcont : Continuous fun s => ∑ x, π x * h x * (markovSemigroup Q s *ᵥ g) x :=
    continuous_iff_continuousAt.2 fun s => (markov_pairing_hasDerivAt Q π h g s).continuousAt
  unfold markovAdditiveSecondMoment
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  have := markov_pairing_integral Q π h g₂ 0 t
  rw [hg₂] at this
  rw [this, markovSemigroup_zero, one_mulVec]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- `|(P(t) v) x| ≤ ∑ⱼ |v j|` for `t ≥ 0`. -/
theorem markovSemigroup_mulVec_abs_le (Q : Matrix S S ℝ) (hgen : IsMarkovGenerator Q)
    (t : ℝ) (ht : 0 ≤ t) (v : S → ℝ) (x : S) :
    |(markovSemigroup Q t *ᵥ v) x| ≤ ∑ j, |v j| := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (markovSemigroup_nonneg Q hgen t ht x j)]
  exact mul_le_of_le_one_left (abs_nonneg _) (markovSemigroup_le_one Q hgen t ht x j)

/-- Variance-rate representation for an additive functional: if `h` is
`π`-centered and `Q g = h`, then `(1/t) · 2 ∫₀ᵗ ∫₀ˢ C(s-u) du ds → -2 ∑ π h g`. -/
theorem markov_additive_variance_rate [Nonempty S] (Q : Matrix S S ℝ)
    (hgen : IsMarkovGenerator Q) (hirr : IsIrreducibleGenerator Q)
    (π : S → ℝ) (hπ : π ᵥ* Q = 0) (hnorm : ∑ x, π x = 1)
    (h g : S → ℝ) (hh : π ⬝ᵥ h = 0) (hg : Q *ᵥ g = h) :
    Tendsto (fun t => markovAdditiveSecondMoment Q π h t / t) atTop
      (𝓝 (-2 * ∑ x, π x * h x * g x)) := by
  -- Recentre `g` and solve `Q g₂ = g - (π ⬝ g)`.
  set c := π ⬝ᵥ g
  set g' : S → ℝ := fun x => g x - c
  have hg'c : π ⬝ᵥ g' = 0 := by
    simp [g', c, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm]
  have hQg' : Q *ᵥ g' = h := by
    rw [← hg]
    funext x
    simp [g', mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hgen.2 x]
  have hsame : ∑ x, π x * h x * g' x = ∑ x, π x * h x * g x := by
    have : ∑ x, π x * h x = 0 := by simpa [dotProduct] using hh
    simp [g', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, this]
  obtain ⟨g₂, ⟨_, hg₂⟩, _⟩ :=
    markov_poisson_centered_existsUnique Q hgen hirr π hπ hnorm g' hg'c
  set R : ℝ → ℝ := fun t =>
    2 * ((∑ x, π x * h x * (markovSemigroup Q t *ᵥ g₂) x) - ∑ x, π x * h x * g₂ x)
  set B : ℝ := 2 * (2 * ∑ x, |π x * h x| * ∑ j, |g₂ j|)
  have hR (t : ℝ) (ht : 0 ≤ t) : |R t| ≤ B := by
    have hb (v : S → ℝ) (hv : ∀ x, |v x| ≤ ∑ j, |g₂ j|) :
        |∑ x, π x * h x * v x| ≤ ∑ x, |π x * h x| * ∑ j, |g₂ j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)
    have h1 := hb _ (markovSemigroup_mulVec_abs_le Q hgen t ht g₂)
    have h2 := hb g₂ (fun x => Finset.single_le_sum (f := fun j => |g₂ j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    simp only [R, B]
    rw [abs_mul, abs_two]
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    linarith
  have hsplit : ∀ᶠ t in atTop, markovAdditiveSecondMoment Q π h t / t =
      -2 * (∑ x, π x * h x * g x) + R t / t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [markov_additive_second_moment_eq Q π h g' g₂ hQg' hg₂ t, hsame]
    field_simp
    simp only [R]
    ring
  rw [tendsto_congr' hsplit]
  conv => rhs; rw [← add_zero (-2 * ∑ x, π x * h x * g x)]
  refine tendsto_const_nhds.add ?_
  have hBt : Tendsto (fun t : ℝ => B / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hBt
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (hR t ht.le) ht.le

end Variance

end Coelestis.Nonequilibrium
