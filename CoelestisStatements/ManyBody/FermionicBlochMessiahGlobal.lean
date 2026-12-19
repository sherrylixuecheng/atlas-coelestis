import CoelestisStatements.ManyBody.FermionicBlochMessiahAssembly

/-!
# MB-19 · A global canonical pair matrix

Index all modes by the finite dependent sum of singular fibers. The
fiberwise canonical bases assemble into a single unitary matrix. Its
normal block stays diagonal, and its anomalous block is one block-diagonal
matrix with identity hole slots, zero particle slots, and two-mode skew
blocks in every interior sector. The global index has a bijection with
the original mode labels.
-/

set_option autoImplicit false
open Matrix WithLp
open scoped Matrix InnerProductSpace
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Both factors are single global unitary matrices. The anomalous factor
has displayed canonical blocks, with a bijection from each interior
fiber's indices to complete pairs. -/
theorem fermionic_bloch_messiah_global (U V : Matrix ι ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    ∃ p : ι → ℝ,
      let S := Set.range p
      letI : Fintype S := (Set.finite_range p).fintype
      letI : DecidableEq S := Classical.decEq S
      let κ (a : S) := {i : ι // p i = a.val}
      let σ := Σ a : S, κ a
      let e : σ ≃ ι := Equiv.sigmaSubtypeFiberEquiv p (fun a => a ∈ S) fun i => ⟨i, rfl⟩
      ∃ (L R : Matrix.unitaryGroup σ ℂ) (W : ∀ a : S, Matrix (κ a) (κ a) ℂ),
        U.submatrix e e = L.val * Matrix.diagonal (fun i : σ => (i.1.val : ℂ)) * R.valᴴ ∧
        V.submatrix e e = L.val * Matrix.blockDiagonal' W * R.valᵀ ∧
        ∀ a : S,
          (0 ≤ a.val ∧ a.val ≤ 1) ∧ (a.val = 0 → W a = 1) ∧ (a.val = 1 → W a = 0) ∧
          (0 < a.val → a.val < 1 → ∃ k : ℕ, ∃ pair : κ a ≃ Fin k × Fin 2,
            ∀ i j : κ a, W a i j =
              if (pair i).1 = (pair j).1 then (Real.sqrt (1 - a.val ^ 2) : ℂ) *
                (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (pair i).2 (pair j).2 else 0) := by
  sorry

end Coelestis.ManyBody
