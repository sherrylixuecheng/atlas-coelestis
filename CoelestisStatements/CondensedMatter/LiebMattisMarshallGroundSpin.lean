import CoelestisStatements.CondensedMatter.LiebMattisReferenceOverlap
import QM.ManyBody.Lattice.Marshall

/-!
# CD-22 · Transfer of a Marshall reference spin to the Heisenberg ground state

For the imported finite connected bipartite spin-half Hamiltonian with
positive edge exchange, the Marshall theorem gives positivity and complex
simplicity of the sector ground state. Passing simplicity to the real
sector makes the reference-overlap argument apply directly to this
Hamiltonian. The input is a Marshall-nonnegative highest-weight
reference with a given Casimir factorization. Identifying this
factorization and the paired reference in the physical sector basis,
and the full energy ordering across spin sectors, remain separate.
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

theorem lieb_mattis_marshall_ground_spin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y)
    (r : ℕ) (hr : r ≤ Fintype.card V)
    (Q : Matrix (SpinSector V r) (SpinSector V r) ℝ)
    (w : SpinSector V r → ℝ) (S : ℝ)
    (hQ : Qᵀ = Q) (hcomm : Commute (heisenberg G A J r) Q)
    (F : (SpinSector V r → ℝ) →ₗ[ℝ] (SpinSector V r → ℝ))
    (R : (SpinSector V r → ℝ) →ₗ[ℝ] (SpinSector V r → ℝ))
    (hFactor : ∀ f, Q *ᵥ f = F (R f) + (S * (S + 1)) • f)
    (hRaised : R w = 0)
    (hw : ∀ j, 0 ≤ marshallSign A j * w j)
    (hwpos : ∃ j, 0 < marshallSign A j * w j) :
    let H := heisenberg G A J r
    let E := groundEnergy (complexMatrix H)
    ∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ H *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧ Q *ᵥ v = (S * (S + 1)) • v := by
  classical
  let H := heisenberg G A J r
  let E := groundEnergy (complexMatrix H)
  obtain ⟨⟨v, hvnorm, hv, hvsign⟩, hrank⟩ := marshall_spin_half G hG A hAB J hJ r hr
  let L := Module.End.eigenspace (complexMatrix H).mulVecLin (E : ℂ)
  let vc : L :=
    ⟨fun j => (v j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hv)⟩
  obtain ⟨j, _⟩ := id hwpos
  have hvj : v j ≠ 0 := fun hz => by simpa [hz] using hvsign j
  have hvc : vc ≠ 0 := by
    intro hz
    exact (Complex.ofReal_ne_zero.mpr hvj)
      (congrArg (fun u : L => (u : SpinSector V r → ℂ) j) hz)
  have hs (u : SpinSector V r → ℝ) (hu : H *ᵥ u = E • u) :
      ∃ k : ℝ, u = k • v := by
    let uc : L :=
      ⟨fun j => (u j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hu)⟩
    obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ) vc hvc).mp hrank uc
    refine ⟨k.re, funext fun i => ?_⟩
    have he := congrArg (fun f : L => ((f : SpinSector V r → ℂ) i).re) hk
    change ((k * (v i : ℂ)).re = (u i : ℂ).re) at he
    simpa [Pi.smul_apply, smul_eq_mul, Complex.mul_re] using he.symm
  have href : Q *ᵥ w = (S * (S + 1)) • w := by
    rw [hFactor, hRaised, map_zero, zero_add]
  exact ⟨v, hvnorm, hv, hvsign, lieb_mattis_reference_spin H Q
    (marshallSign A) v w E (S * (S + 1)) hQ hcomm hv hs href
    (marshallSign_sq A) hvsign hw hwpos⟩

end Coelestis.CondensedMatter
