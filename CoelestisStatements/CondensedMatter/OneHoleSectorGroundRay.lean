import CoelestisStatements.CondensedMatter.OneHoleConfigurationGraph
import CoelestisStatements.CondensedMatter.OneHoleConnectedGroundState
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
  sorry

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
  sorry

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
  sorry

end Coelestis.CondensedMatter
