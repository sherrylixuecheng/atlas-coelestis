import Coelestis.CondensedMatter.OneHoleConfigurationGraph
import Coelestis.CondensedMatter.OneHoleConnectedGroundState
import QM.ManyBody.Lattice.MarshallGround

/-!
# CD-83 · Ground ray of a connected one-hole spin sector (part of CD-11)

The scalar site hopping has a strictly positive top eigenvector by real
spectral minimization and connectedness. Its lift to each spin sector
closed under hole hops attains the ground energy of negative hopping.
Connectedness of the sector then gives uniqueness of its real ground ray.
The sector connectivity and the fermionic sign reduction are hypotheses
of the physical application. No total-spin operator is used here.
-/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.CondensedMatter

/-- Existence of a strictly positive scalar hopping eigenvector on a
connected site graph, using the Marshall absolute-value argument. -/
theorem oneHole_positive_site_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (W : ι → ι → ℝ)
    (hsym : ∀ i j, W i j = W j i) (hW : ∀ i j, 0 ≤ W i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b) i j) :
    ∃ (k : ℝ) (p : ι → ℝ), (∀ i, 0 < p i) ∧
      ∀ i, ∑ j, W i j * p j = k * p i := by
  let K : Matrix ι ι ℝ := fun i j => -W i j
  have hK : K.IsSymm := by
    change K.transpose = K
    ext i j
    change -W j i = -W i j
    rw [hsym j i]
  have hoff : ∀ i j, i ≠ j → K i j ≤ 0 := fun i j _ => neg_nonpos.mpr (hW i j)
  obtain ⟨hb, v, hv, he⟩ := QM.ManyBody.Marshall.real_ground_data hK
  let p : ι → ℝ := fun i => |v i|
  have hpEig : K *ᵥ p = QM.Finite.groundEnergy (QM.ManyBody.Marshall.complexMatrix K) • p :=
    QM.ManyBody.Marshall.abs_eigen_of_nonpos hK hoff hb he
  have hpNonneg (i : ι) : 0 ≤ p i := abs_nonneg _
  have hprop {a b : ι} (h : Relation.ReflTransGen (fun i j => 0 < W i j) a b)
      (ha : p a = 0) : p b = 0 := by
    induction h with
    | refl => exact ha
    | tail _ hEdge ih =>
      exact QM.ManyBody.Marshall.zero_of_negative_bond hoff hpNonneg hpEig
        (neg_neg_of_pos hEdge) ih
  refine ⟨-QM.Finite.groundEnergy (QM.ManyBody.Marshall.complexMatrix K), p, ?_, ?_⟩
  · intro i
    by_contra! hi
    apply hv
    funext j
    exact abs_eq_zero.mp (hprop (hconn i j) (le_antisymm hi (hpNonneg i)))
  · intro i
    have h := congrFun hpEig i
    change (∑ j, -W i j * p j) =
      QM.Finite.groundEnergy (QM.ManyBody.Marshall.complexMatrix K) * p i at h
    simp only [neg_mul, Finset.sum_neg_distrib] at h
    linarith

/-- Configurations restricted to an arbitrary hop-invariant sector. -/
abbrev OneHoleSector {ι : Type*} (P : ∀ i : ι, oneHoleSpinConfig i → Prop) :=
  (i : ι) × {σ : oneHoleSpinConfig i // P i σ}

/-- Hopping restricted to the sector. -/
noncomputable def oneHoleSectorWeight {ι : Type*} [DecidableEq ι] (W : ι → ι → ℝ)
    {P : ∀ i : ι, oneHoleSpinConfig i → Prop} (x y : OneHoleSector P) : ℝ :=
  oneHoleConfigWeight W ⟨x.1, x.2.val⟩ ⟨y.1, y.2.val⟩

/-- Every destination hole fiber contains exactly one target for a hop. -/
theorem oneHole_sector_weight_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) (P : ∀ i : ι, oneHoleSpinConfig i → Prop)
    [∀ i, DecidablePred (P i)]
    (hP : ∀ i j σ, P i σ → P j (oneHoleSpinHop i j σ))
    (x : OneHoleSector P) (j : ι) :
    ∑ τ : {σ : oneHoleSpinConfig j // P j σ}, oneHoleSectorWeight W x ⟨j, τ⟩ = W x.1 j := by
  classical
  let y : {σ : oneHoleSpinConfig j // P j σ} :=
    ⟨oneHoleSpinHop x.1 j x.2.val, hP x.1 j x.2.val x.2.property⟩
  rw [Finset.sum_eq_single y]
  · simp [oneHoleSectorWeight, oneHoleConfigWeight, y]
  · intro b _ hb
    have hb' : b.val ≠ oneHoleSpinHop x.1 j x.2.val :=
      fun he => hb (Subtype.ext he)
    simp [oneHoleSectorWeight, oneHoleConfigWeight, hb']
  · simp

/-- Negative hopping has minimum Rayleigh energy `-k` in the connected
sector, attained precisely on the ray lifted from the site Perron vector. -/
theorem oneHole_sector_ground_ray {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (W : ι → ι → ℝ) (P : ∀ i : ι, oneHoleSpinConfig i → Prop)
    [∀ i, DecidablePred (P i)] [Nonempty (OneHoleSector P)]
    (hsym : ∀ i j, W i j = W j i) (hW : ∀ i j, 0 ≤ W i j)
    (hsite : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b) i j)
    (hP : ∀ i j σ, P i σ → P j (oneHoleSpinHop i j σ))
    (hsector : ∀ x y,
      Relation.ReflTransGen (fun a b : OneHoleSector P => 0 < oneHoleSectorWeight W a b) x y) :
    ∃ (k : ℝ) (p : ι → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, W i j * p j = k * p i) ∧
      ∀ v : OneHoleSector P → ℝ,
        let q := ∑ x, ∑ y, oneHoleSectorWeight W x y * v x * v y
        q ≤ k * (∑ x, v x ^ 2) ∧
          (q = k * (∑ x, v x ^ 2) ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) := by
  obtain ⟨k, p, hp, he⟩ := oneHole_positive_site_eigenvector W hsym hW hsite
  let U : OneHoleSector P → OneHoleSector P → ℝ := oneHoleSectorWeight W
  let u : OneHoleSector P → ℝ := fun x => p x.1
  have hUsym (x y : OneHoleSector P) : U x y = U y x :=
    oneHole_config_weight_symmetric W hsym _ _
  have hU (x y : OneHoleSector P) : 0 ≤ U x y := by
    classical
    unfold U oneHoleSectorWeight oneHoleConfigWeight
    split <;> first | exact hW _ _ | exact le_rfl
  have hu (x : OneHoleSector P) : 0 < u x := hp x.1
  have hueig (x : OneHoleSector P) : ∑ y, U x y * u y = k * u x := by
    change (∑ y : OneHoleSector P, oneHoleSectorWeight W x y * p y.1) = k * p x.1
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_mul, oneHole_sector_weight_fiber W P hP x]
    exact he x.1
  refine ⟨k, p, hp, he, fun v => ?_⟩
  let r : OneHoleSector P → ℝ := fun x => v x / u x
  have hr (x : OneHoleSector P) : u x * r x = v x := by
    dsimp [r]
    rw [mul_comm, div_mul_cancel₀ _ (hu x).ne']
  constructor
  · have h := (oneHole_groundState_transform U u k hUsym hU hu hueig r).2
    simp only [hr] at h
    exact sub_nonneg.mp h
  · constructor
    · intro h
      have heq : k * (∑ x, (u x * r x) ^ 2) =
          ∑ x, ∑ y, U x y * (u x * r x) * (u y * r y) := by
        simpa only [hr] using h.symm
      obtain ⟨c, hc⟩ :=
        oneHole_connected_ground_state_unique U u k hUsym hU hu hueig hsector r heq
      refine ⟨c, fun x => ?_⟩
      calc
        v x = u x * r x := (hr x).symm
        _ = c * p x.1 := by simpa only [hc] using (mul_comm (u x) c)
    · rintro ⟨c, hc⟩
      have hrconst (x : OneHoleSector P) : r x = c := by
        change v x / p x.1 = c
        rw [hc, mul_div_cancel_right₀ _ (hp x.1).ne']
      have h := (oneHole_groundState_transform U u k hUsym hU hu hueig r).1
      simp only [hr] at h
      simp only [hrconst, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        Finset.sum_const_zero] at h
      linarith

end Coelestis.CondensedMatter
