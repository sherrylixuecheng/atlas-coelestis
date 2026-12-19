import Coelestis.GeneralRelativity.LovelockDimensionCutoff

/-!
# First-order Lovelock contraction and the mixed Einstein tensor (GR-15 supplement)

For curvature components alternating in both pairs of indices, the determinant
with three Kronecker-delta rows expands into six terms. Contracting its first
two columns against the curvature tensor leaves the Ricci contraction and half
the scalar contraction with the identity. This is the same index convention
as the first-order Lovelock term. It does not classify arbitrary natural
divergence-free metric tensors.
-/

open scoped BigOperators

namespace Coelestis.GeneralRelativity

set_option autoImplicit false


private def lovelockDelta {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- The first-order generalized-delta contraction equals the mixed Einstein
tensor, with the curvature pair antisymmetries made explicit. -/
theorem lovelockEinstein_explicit_contraction {n : ℕ}
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n)
    (hLeft : ∀ c d e f, R c d e f = -R d c e f)
    (hRight : ∀ c d e f, R c d e f = -R c d f e) :
    -(1 / 4 : ℝ) * (∑ c, ∑ d, ∑ e, ∑ f,
      (Matrix.of (fun i j : Fin 3 =>
        if (![a, c, d] : Fin 3 → Fin n) i = (![b, e, f] : Fin 3 → Fin n) j
        then (1 : ℝ) else 0)).det * R e f c d) =
    (∑ d, R a d b d) - (if a = b then (1 : ℝ) else 0) *
      (∑ c, ∑ d, R c d c d) / 2 := by
  let δ := @lovelockDelta n
  have pick (i : Fin n) (F : Fin n → ℝ) : ∑ j, δ i j * F j = F i := by
    simp [δ, lovelockDelta, ite_mul, Finset.sum_ite_eq']
  have pickTwo (i j : Fin n) (F : Fin n → Fin n → ℝ) :
      ∑ e, ∑ f, δ i e * δ j f * F e f = F i j := by
    simp_rw [mul_assoc, ← Finset.mul_sum, pick]
  have hInner (c d : Fin n) :
      (∑ e, ∑ f, (Matrix.of (fun i j : Fin 3 =>
        if (![a, c, d] : Fin 3 → Fin n) i = (![b, e, f] : Fin 3 → Fin n) j
        then (1 : ℝ) else 0)).det * R e f c d) =
        δ a b * R c d c d - δ a b * R d c c d
        - δ c b * R a d c d + δ d b * R a c c d
        + δ c b * R d a c d - δ d b * R c a c d := by
    have hexpand (e f : Fin n) :
        (Matrix.of (fun i j : Fin 3 =>
          if (![a, c, d] : Fin 3 → Fin n) i = (![b, e, f] : Fin 3 → Fin n) j
          then (1 : ℝ) else 0)).det * R e f c d =
          δ a b * (δ c e * δ d f * R e f c d) -
          δ a b * (δ d e * δ c f * R e f c d) -
          δ c b * (δ a e * δ d f * R e f c d) +
          δ d b * (δ a e * δ c f * R e f c d) +
          δ c b * (δ d e * δ a f * R e f c d) -
          δ d b * (δ c e * δ a f * R e f c d) := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change (δ a b * δ c e * δ d f - δ a b * δ c f * δ d e -
        δ a e * δ c b * δ d f + δ a e * δ c f * δ d b +
        δ a f * δ c b * δ d e - δ a f * δ c e * δ d b) * R e f c d = _
      ring
    simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      pickTwo]
  have hSym (c d : Fin n) :
      δ a b * R c d c d - δ a b * R d c c d
        - δ c b * R a d c d + δ d b * R a c c d
        + δ c b * R d a c d - δ d b * R c a c d =
      2 * δ a b * R c d c d - 2 * (δ c b * R a d c d) -
        2 * (δ d b * R a c d c) := by
    rw [hLeft d c c d, hLeft d a c d, hLeft c a c d, hRight a c c d]
    ring
  have pickRev (i : Fin n) (F : Fin n → ℝ) : ∑ j, δ j i * F j = F i := by
    simpa only [δ, lovelockDelta, eq_comm] using pick i F
  simp only [hInner, hSym, Finset.sum_sub_distrib, ← Finset.mul_sum, pickRev]
  dsimp only [δ, lovelockDelta]
  ring
/-- The order-one component in the existing Lovelock definition is the mixed Einstein tensor. -/
theorem lovelockTensorComponent_one_eq_einstein {n : ℕ}
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n)
    (hLeft : ∀ c d e f, R c d e f = -R d c e f)
    (hRight : ∀ c d e f, R c d e f = -R c d f e) :
    lovelockTensorComponent 1 R a b =
      (∑ d, R a d b d) - (if a = b then (1 : ℝ) else 0) *
        (∑ c, ∑ d, R c d c d) / 2 := by
  have hSum (F : Fin n → Fin n → ℝ) :
      (∑ u : Fin 2 → Fin n, F (u 0) (u 1)) = ∑ c, ∑ d, F c d := by
    calc
      (∑ u : Fin 2 → Fin n, F (u 0) (u 1)) = ∑ p : Fin n × Fin n, F p.1 p.2 :=
        Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin n)) _ _ (fun _ => rfl)
      _ = ∑ c, ∑ d, F c d := Fintype.sum_prod_type' F
  have hVec (a : Fin n) (u : Fin 2 → Fin n) :
      Fin.cons (α := fun _ => Fin n) a u = ![a, u 0, u 1] := by
    funext i
    fin_cases i <;> rfl
  unfold lovelockTensorComponent
  simp only [Fin.prod_univ_one]
  rw [show (1 / (2 : ℝ) ^ (1 + 1 : ℕ)) = 1 / 4 by norm_num]
  change -(1 / 4 : ℝ) * (∑ u : Fin 2 → Fin n, ∑ v : Fin 2 → Fin n,
      (Matrix.of (fun i j : Fin 3 => if Fin.cons (α := fun _ => Fin n) a u i =
        Fin.cons (α := fun _ => Fin n) b v j then (1 : ℝ) else 0)).det *
        R (v 0) (v 1) (u 0) (u 1)) = _
  simp_rw [hVec]
  rw [show (∑ u : Fin 2 → Fin n, ∑ v : Fin 2 → Fin n,
      (Matrix.of (fun i j : Fin 3 => if (![a, u 0, u 1] : Fin 3 → Fin n) i =
        (![b, v 0, v 1] : Fin 3 → Fin n) j then (1 : ℝ) else 0)).det *
        R (v 0) (v 1) (u 0) (u 1)) =
      ∑ c, ∑ d, ∑ e, ∑ f,
        (Matrix.of (fun i j : Fin 3 => if (![a, c, d] : Fin 3 → Fin n) i =
          (![b, e, f] : Fin 3 → Fin n) j then (1 : ℝ) else 0)).det *
          R e f c d by
    trans ∑ u : Fin 2 → Fin n, ∑ e, ∑ f,
        (Matrix.of (fun i j : Fin 3 => if (![a, u 0, u 1] : Fin 3 → Fin n) i =
          (![b, e, f] : Fin 3 → Fin n) j then (1 : ℝ) else 0)).det *
          R e f (u 0) (u 1)
    · apply Finset.sum_congr rfl
      intro u _
      exact hSum (fun e f =>
        (Matrix.of (fun i j : Fin 3 => if (![a, u 0, u 1] : Fin 3 → Fin n) i =
          (![b, e, f] : Fin 3 → Fin n) j then (1 : ℝ) else 0)).det * R e f (u 0) (u 1))
    · exact hSum (fun c d => ∑ e, ∑ f,
        (Matrix.of (fun i j : Fin 3 => if (![a, c, d] : Fin 3 → Fin n) i =
          (![b, e, f] : Fin 3 → Fin n) j then (1 : ℝ) else 0)).det * R e f c d)]
  exact lovelockEinstein_explicit_contraction R a b hLeft hRight

end Coelestis.GeneralRelativity
