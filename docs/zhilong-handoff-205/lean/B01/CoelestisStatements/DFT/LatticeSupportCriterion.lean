import DFT.Lattice.HK.Gap

/-!
# DF-02 · The support hypothesis of strong lattice Hohenberg–Kohn is necessary and sufficient

Finite real setting: configurations `C`, sites `V`, `H(v) = H0 + diag(Σ_i v_i n_i)`, `H0` symmetric.
Let `ψ` be a normalized ground state of `H(v)` with a gap `g > 0` in the variational sense.
The potentials having `ψ` as a ground state are exactly determined up to a constant if and only
if every site weight that is constant on the support of `ψ` is constant.

Sufficiency is `strong_hk`. For necessity, a nonconstant weight `w` that is constant on the
support leaves `ψ` the ground state of `H(v + ε w)` for a small `ε > 0`, by `persist_of_gap`.

Catalogue: DF-02 (extension of DF-02.2). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open DFT.Lattice.HK QM.Finite Matrix

/-- For a gapped ground state, uniqueness of the potential up to a constant among all potentials
sharing that ground state is equivalent to the support hypothesis of `strong_hk`. -/
theorem lattice_hk_unique_iff_support {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]
    {H0 : Matrix C C ℝ} (hSymm : H0.IsSymm) {n : V → C → ℝ} {v : V → ℝ} {ψ : C → ℝ}
    (hGround : IsGroundState (hamN H0 n v) ψ) (hNorm : ψ ⬝ᵥ ψ = 1) {g : ℝ} (hPos : 0 < g)
    (hGap : ∀ χ, ψ ⬝ᵥ χ = 0 → (qf (hamN H0 n v) ψ + g) * (χ ⬝ᵥ χ) ≤ qf (hamN H0 n v) χ) :
    (∀ (w : V → ℝ) (κ : ℝ), (∀ c, ψ c ≠ 0 → ∑ i, w i * n i c = κ) → ∃ k, ∀ i, w i = k) ↔
      ∀ v' : V → ℝ, IsGroundState (hamN H0 n v') ψ → ∃ k, ∀ i, v i - v' i = k := by
  sorry

end Coelestis.DFT
