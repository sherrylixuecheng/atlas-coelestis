import Coelestis.QuantumInformation.FiniteRankRowAdd

set_option autoImplicit false

/-!
# QI-125 · Finite sequences of elementary row additions

A finite sequence of elementary tableau row additions preserves linear independence
when each source and target index are distinct.  This is the inductive bridge from
the single elementary operation to finite Gaussian/tableau elimination steps in
Gottesman (1998), https://arxiv.org/abs/quant-ph/9807006.
-/

namespace Coelestis.QuantumInformation

structure RowAddOp (𝕜 : Type*) (m : ℕ) where
  source : Fin m
  target : Fin m
  coefficient : 𝕜
  distinct : source ≠ target

def applyRowAddOp {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} (op : RowAddOp 𝕜 m) (rows : Fin m → V) : Fin m → V :=
  rowAdd op.source op.target op.coefficient rows

def applyRowAddSequence {𝕜 V : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {m : ℕ} : List (RowAddOp 𝕜 m) → (Fin m → V) → (Fin m → V)
  | [], rows => rows
  | op :: ops, rows => applyRowAddSequence ops (applyRowAddOp op rows)

/-- A finite valid sequence of elementary row additions preserves independence. -/
theorem rowAddSequence_linearIndependent {𝕜 V : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {m : ℕ} (ops : List (RowAddOp 𝕜 m))
    {rows : Fin m → V} (hrows : LinearIndependent 𝕜 rows) :
    LinearIndependent 𝕜 (applyRowAddSequence ops rows) := by
  induction ops generalizing rows with
  | nil => simpa [applyRowAddSequence]
  | cons op ops ih =>
      simpa [applyRowAddSequence] using
        ih (rows := applyRowAddOp op rows)
          (rowAdd_linearIndependent op.distinct op.coefficient hrows)

end Coelestis.QuantumInformation
