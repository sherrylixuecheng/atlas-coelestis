import Coelestis.DFT.OptimizedEffectivePotentialResponse

/-! # OEP orbital response: witnesses and a known answer (DF-20.2–DF-20.3)

* Witness for DF-20.3: two lattice sites, `H₀ = 0`, `v = (0, 1)`, one occupied orbital `e₀`
  and one virtual orbital `e₁`. For every direction `w` the branch `φ(t) = e₀`,
  `ε(t) = w₀ t` solves `H(v + t w) φ(t) = ε(t) φ(t)`, so all hypotheses hold together.
* Witness for DF-20.2 with a non-diagonal Hamiltonian: for the hopping matrix
  `H₀ = [[0, 1], [1, 0]]`, `v = 0`, the eigenvectors `(1, −1)` (energy `−1`) and `(1, 1)`
  (energy `1`) satisfy the hypotheses, and the lemma returns their orthogonality.
* Known answer: the local matrix element of `w` between `e₀` and `e₁` is zero. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

private def e₀ : Fin 2 → ℝ := ![1, 0]
private def e₁ : Fin 2 → ℝ := ![0, 1]
private def v₀ : Fin 2 → ℝ := ![0, 1]

/-- Known answer: `⟨e₁|w|e₀⟩ = 0` for every local `w`. -/
example (w : Fin 2 → ℝ) :
    oepLocalElement (O := Unit) (A := Unit) (fun _ _ x => e₀ x * e₁ x) w () () = 0 := by
  simp [oepLocalElement, e₀, e₁, Fin.sum_univ_two]

/-- Witness: the hypotheses of `oep_response_of_eigenBranch` hold together for the diagonal
two-site model, for every direction `w`; the response vanishes, as does `⟨e₁|w|e₀⟩`. -/
example (w : Fin 2 → ℝ) :
    (∑ x, e₁ x * (0 : ℝ)) * (w 0 * 0 - 1) =
      oepLocalElement (O := Unit) (A := Unit) (fun _ _ x => e₀ x * e₁ x) w () () :=
  oep_response_of_eigenBranch (O := Unit) (A := Unit) (fun _ _ => (0 : ℝ)) (fun _ _ => rfl) v₀ w
    (fun _ => e₁) (fun _ => 1)
    (fun _ x => by fin_cases x <;> simp [v₀, e₁])
    (fun _ _ => e₀) (fun t _ => w 0 * t) (fun _ _ => 0) (fun _ => w 0)
    (Filter.Eventually.of_forall fun t _ x => by fin_cases x <;> simp [v₀, e₀])
    (fun _ _ => hasDerivAt_const _ _)
    (fun _ => by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (w 0))
    (fun _ _ => by norm_num) () ()

/-- Witness for DF-20.2 with off-diagonal hopping: `(1, −1)` and `(1, 1)` are orthogonal. -/
example : ∑ x, (![1, 1] : Fin 2 → ℝ) x * (![1, -1] : Fin 2 → ℝ) x = 0 :=
  oep_orbital_orthogonal (fun x y : Fin 2 => if x = y then (0 : ℝ) else 1)
    (fun x y => by fin_cases x <;> fin_cases y <;> simp) 0 ![1, -1] ![1, 1] (-1) 1
    (fun x => by fin_cases x <;> simp [Fin.sum_univ_two])
    (fun x => by fin_cases x <;> simp [Fin.sum_univ_two])
    (by norm_num)

end CoelestisTest.DFT
