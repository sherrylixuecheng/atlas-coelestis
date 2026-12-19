import Mathlib

/-!
# CP-20 · The four-replica identity for the third cumulant

For arbitrary finite-state weights with positive partition sum, the product
of three signed replica coordinates has expectation minus four times the
third joint cumulant. Grouping the replicas into two independent pairs
makes the alternating terms cancel. This is the algebraic identity, before
using ferromagnetic coupling and local spin moment positivity.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Unnormalized moment of a function against finite real weights. -/
private noncomputable def replicaMoment {A : Type*} [Fintype A]
    (w f : A → ℝ) : ℝ := ∑ a, f a * w a

private def replicaTensor {A B : Type*} (f : A → ℝ) (g : B → ℝ) :
    A × B → ℝ := fun p => f p.1 * g p.2

private theorem replicaMoment_add {A : Type*} [Fintype A] (w f g : A → ℝ) :
    replicaMoment w (f + g) = replicaMoment w f + replicaMoment w g := by
  simp [replicaMoment, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem replicaMoment_sub {A : Type*} [Fintype A] (w f g : A → ℝ) :
    replicaMoment w (f - g) = replicaMoment w f - replicaMoment w g := by
  simp [replicaMoment, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem replicaMoment_tensor {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (f : A → ℝ) (g : B → ℝ) :
    replicaMoment (replicaTensor w v) (replicaTensor f g) =
      replicaMoment w f * replicaMoment v g := by
  unfold replicaMoment replicaTensor
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private def replicaPlus {A : Type*} (f : A → ℝ) : A × A → ℝ :=
  fun p => f p.1 + f p.2

private def replicaMinus {A : Type*} (f : A → ℝ) : A × A → ℝ :=
  fun p => f p.1 - f p.2

private theorem replicaMoment_one {A : Type*} [Fintype A] (w : A → ℝ) :
    replicaMoment (replicaTensor w w) (1 : A × A → ℝ) =
      replicaMoment w (1 : A → ℝ) ^ 2 := by
  have h : (1 : A × A → ℝ) = replicaTensor (1 : A → ℝ) (1 : A → ℝ) := by
    ext p
    simp [replicaTensor]
  rw [h, replicaMoment_tensor, pow_two]

private theorem replicaMoment_plus {A : Type*} [Fintype A] (w f : A → ℝ) :
    replicaMoment (replicaTensor w w) (replicaPlus f) =
      2 * replicaMoment w (1 : A → ℝ) * replicaMoment w f := by
  have h : replicaPlus f = replicaTensor f 1 + replicaTensor 1 f := by
    ext p
    simp [replicaPlus, replicaTensor]
  rw [h, replicaMoment_add, replicaMoment_tensor, replicaMoment_tensor]
  ring

private theorem replicaMoment_minus {A : Type*} [Fintype A] (w f : A → ℝ) :
    replicaMoment (replicaTensor w w) (replicaMinus f) = 0 := by
  have h : replicaMinus f = replicaTensor f 1 - replicaTensor 1 f := by
    ext p
    simp [replicaMinus, replicaTensor]
  rw [h, replicaMoment_sub, replicaMoment_tensor, replicaMoment_tensor]
  ring

private theorem replicaMoment_twoMinuses {A : Type*} [Fintype A] (w y z : A → ℝ) :
    replicaMoment (replicaTensor w w) (replicaMinus y * replicaMinus z) =
      2 * replicaMoment w (1 : A → ℝ) * replicaMoment w (y * z) -
        2 * replicaMoment w y * replicaMoment w z := by
  have h : replicaMinus y * replicaMinus z =
      replicaTensor (y * z) 1 + replicaTensor 1 (y * z) -
        replicaTensor y z - replicaTensor z y := by
    ext p
    simp only [replicaMinus, replicaTensor, Pi.mul_apply, Pi.one_apply, Pi.add_apply, Pi.sub_apply]
    ring
  rw [h]
  simp only [replicaMoment_add, replicaMoment_sub, replicaMoment_tensor]
  ring

private theorem replicaMoment_plusTwoMinuses {A : Type*} [Fintype A]
    (w x y z : A → ℝ) :
    replicaMoment (replicaTensor w w) (replicaPlus x * replicaMinus y * replicaMinus z) =
      2 * replicaMoment w (1 : A → ℝ) * replicaMoment w (x * y * z) +
        2 * replicaMoment w x * replicaMoment w (y * z) -
        2 * replicaMoment w (x * y) * replicaMoment w z -
        2 * replicaMoment w (x * z) * replicaMoment w y := by
  have h : replicaPlus x * replicaMinus y * replicaMinus z =
      replicaTensor (x * y * z) 1 + replicaTensor 1 (x * y * z) +
        replicaTensor x (y * z) + replicaTensor (y * z) x -
        replicaTensor (x * y) z - replicaTensor z (x * y) -
        replicaTensor (x * z) y - replicaTensor y (x * z) := by
    ext p
    simp only [replicaPlus, replicaMinus, replicaTensor, Pi.mul_apply, Pi.one_apply,
      Pi.add_apply, Pi.sub_apply]
    ring
  rw [h]
  simp only [replicaMoment_add, replicaMoment_sub, replicaMoment_tensor]
  ring

private theorem replicaMoment_four {A : Type*} [Fintype A] (w x y z : A → ℝ) :
    let W := replicaTensor w w
    let X := replicaPlus x
    let Y := replicaMinus y
    let Z := replicaMinus z
    replicaMoment (replicaTensor W W)
      (fun q => (X q.1 - X q.2) * (Y q.1 + Y q.2) * (Z q.2 - Z q.1)) =
      2 * (replicaMoment W X * replicaMoment W (Y * Z) -
        replicaMoment W (1 : A × A → ℝ) * replicaMoment W (X * Y * Z)) := by
  dsimp only
  let W := replicaTensor w w
  let X := replicaPlus x
  let Y := replicaMinus y
  let Z := replicaMinus z
  change replicaMoment (replicaTensor W W)
      (fun q => (X q.1 - X q.2) * (Y q.1 + Y q.2) * (Z q.2 - Z q.1)) = _
  have h : (fun q : (A × A) × (A × A) =>
      (X q.1 - X q.2) * (Y q.1 + Y q.2) * (Z q.2 - Z q.1)) =
      replicaTensor (X * Y) Z - replicaTensor (X * Y * Z) 1 +
        replicaTensor X (Y * Z) - replicaTensor (X * Z) Y -
        replicaTensor Y (X * Z) + replicaTensor (Y * Z) X -
        replicaTensor 1 (X * Y * Z) + replicaTensor Z (X * Y) := by
    ext q
    simp only [replicaTensor, Pi.mul_apply, Pi.one_apply, Pi.add_apply, Pi.sub_apply]
    ring
  change _ = 2 * (replicaMoment W X * replicaMoment W (Y * Z) -
    replicaMoment W (1 : A × A → ℝ) * replicaMoment W (X * Y * Z))
  have hY : replicaMoment W Y = 0 := replicaMoment_minus w y
  have hZ : replicaMoment W Z = 0 := replicaMoment_minus w z
  rw [h]
  simp only [replicaMoment_add, replicaMoment_sub, replicaMoment_tensor, hY, hZ, mul_zero,
    zero_mul]
  ring
/-- The unnormalized product of signed coordinates is minus four partition sums
times the normalized joint third cumulant. -/
theorem ghs_four_replica_identity {Ω : Type*} [Fintype Ω] (w x y z : Ω → ℝ)
    (hZ : 0 < ∑ s, w s) :
    let Z := ∑ s, w s
    let m := fun f : Ω → ℝ => (∑ s, f s * w s) / Z
    (∑ q : Ω × Ω × Ω × Ω,
      (x q.1 + x q.2.1 - x q.2.2.1 - x q.2.2.2) *
        (y q.1 - y q.2.1 + y q.2.2.1 - y q.2.2.2) *
        (-z q.1 + z q.2.1 + z q.2.2.1 - z q.2.2.2) *
        (w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2)) =
      -4 * Z ^ 4 * (m (fun s => x s * y s * z s) -
        m (fun s => x s * y s) * m z - m (fun s => x s * z s) * m y -
        m (fun s => y s * z s) * m x + 2 * m x * m y * m z) := by
  dsimp only
  let W := replicaTensor w w
  let X := replicaPlus x
  let Y := replicaMinus y
  let R := replicaMinus z
  let e : (Ω × Ω × Ω × Ω) ≃ ((Ω × Ω) × (Ω × Ω)) :=
    { toFun := fun q => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
      invFun := fun q => (q.1.1, q.1.2, q.2.1, q.2.2)
      left_inv := by rintro ⟨a, b, c, d⟩; rfl
      right_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl }
  have hReindex :
      (∑ q : Ω × Ω × Ω × Ω,
        (x q.1 + x q.2.1 - x q.2.2.1 - x q.2.2.2) *
          (y q.1 - y q.2.1 + y q.2.2.1 - y q.2.2.2) *
          (-z q.1 + z q.2.1 + z q.2.2.1 - z q.2.2.2) *
          (w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2)) =
        replicaMoment (replicaTensor W W)
          (fun q => (X q.1 - X q.2) * (Y q.1 + Y q.2) * (R q.2 - R q.1)) := by
    unfold replicaMoment
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro q _
    simp only [e, W, X, Y, R, replicaTensor, replicaPlus, replicaMinus, Equiv.coe_fn_mk]
    ring
  rw [hReindex]
  change replicaMoment (replicaTensor W W)
    (fun q => (X q.1 - X q.2) * (Y q.1 + Y q.2) * (R q.2 - R q.1)) = _
  rw [show replicaMoment (replicaTensor W W)
      (fun q => (X q.1 - X q.2) * (Y q.1 + Y q.2) * (R q.2 - R q.1)) =
        2 * (replicaMoment W X * replicaMoment W (Y * R) -
          replicaMoment W (1 : Ω × Ω → ℝ) * replicaMoment W (X * Y * R)) from
    replicaMoment_four w x y z]
  dsimp only [W, X, Y, R]
  rw [replicaMoment_plus, replicaMoment_twoMinuses, replicaMoment_one,
    replicaMoment_plusTwoMinuses]
  simp only [replicaMoment, Pi.one_apply, Pi.mul_apply, one_mul]
  field_simp [hZ.ne'] <;> ring

end Coelestis.CriticalPhenomena
