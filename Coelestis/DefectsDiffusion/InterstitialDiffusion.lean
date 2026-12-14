import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic

/-!
# DD-08 · Interstitial diffusion via bcc octahedral sites (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/InterstitialDiffusion.lean`,
under the same names. Catalogue id DD-08 (depends on DD-05).

Setting (as in the statement file): bcc host with cubic lattice parameter `a`; positions are
measured in units of `a/2`, so a point is `(a/2) m` with `m : Fin 3 → ℤ`. Host atoms are the
points with all coordinates of `m` even (cube corners) or all odd (body centres). An octahedral
site of type `k` has its odd-one-out parity in coordinate `k` (`m i − m k` odd for `i ≠ k`).
Each jump goes to one of the four neighbouring sites `± (a/2) eᵢ`, `i ≠ k`, at rate `Γ`.

**Proof sketch.**
* Geometry: reduce membership to parities of the integer coordinates and close each of the
  `3` (site types) `× 4` (jumps) cases with `omega`.
* Scalar diffusivity: each of the four jump vectors has `|r|² = (a/2)²`, so
  `D = (1/6) · 4 Γ (a/2)² = Γ a²/6`.
* Tensor: entrywise computation over the `3 × 3` entries of each of the three site types gives
  `(Γ a²/4)` on the two diagonal entries perpendicular to the tetragonal axis and `0` elsewhere;
  averaging the three types with weight `1/3` gives `(1/3)(2 · Γ a²/4) = Γ a²/6` on every diagonal
  entry.
* Arrhenius: substitute `Γ = ν e^{−Q/kT}` into `D = Γ a²/6`.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- A bcc host-atom position, in units of `a/2`: all coordinates even (cube corners) or all odd
(body centres). -/
def IsBccAtomHalf (m : Fin 3 → ℤ) : Prop :=
  (∀ i, Even (m i)) ∨ ∀ i, Odd (m i)

/-- An octahedral interstitial site of the bcc lattice with tetragonal axis `k`, in units of
`a/2`: coordinate `k` has the opposite parity to both other coordinates. Examples for `k = 2`
(`z`): the face centre `(1, 1, 0)` and the edge midpoint `(0, 0, 1)`. -/
def IsBccOctaSiteHalf (k : Fin 3) (m : Fin 3 → ℤ) : Prop :=
  ∀ i, i ≠ k → Odd (m i - m k)

/-- The four jumps from an octahedral site with tetragonal axis `k`, in units of `a/2`:
`±e_i` for the two axes `i ≠ k` (for `k = x`: `±e_y, ±e_z`; for `k = y`: `±e_x, ±e_z`;
for `k = z`: `±e_x, ±e_y`). -/
def bccOctaStep : Fin 3 → Fin 4 → Fin 3 → ℤ :=
  ![![![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]]

/-- Tetragonal axis of the site reached by jump `j` from a site of type `k`: the axis that is
neither `k` nor the jump direction. -/
def bccOctaNeighbourType : Fin 3 → Fin 4 → Fin 3 :=
  ![![2, 2, 1, 1], ![2, 2, 0, 0], ![1, 1, 0, 0]]

/-- The jump vectors in length units: `r_{k,j} = (a/2) · bccOctaStep k j`. -/
noncomputable def bccOctaJump (a : ℝ) (k : Fin 3) (j : Fin 4) : Fin 3 → ℝ :=
  fun i => a / 2 * bccOctaStep k j i

/-- Uncorrelated-walk diffusivity from jump vectors `r j` with rates `Γ j`:
`D = (1/6) Σ_j Γ_j |r_j|²` (the DD-05 convention `D = Σ Γ |r|²/(2d)` with `d = 3`). -/
noncomputable def jumpDiffusivity {m : ℕ} (Γ : Fin m → ℝ) (r : Fin m → Fin 3 → ℝ) : ℝ :=
  (1 / 6) * ∑ j, Γ j * ∑ i, r j i ^ 2

/-- Diffusion tensor of the jumps from one site, `D_{ii'} = (1/2) Σ_j Γ_j r_{j,i} r_{j,i'}`. -/
noncomputable def jumpDiffusionTensor {m : ℕ} (Γ : Fin m → ℝ) (r : Fin m → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i i' => (1 / 2) * ∑ j, Γ j * r j i * r j i'

/-- **Site geometry, nearest atoms.** The two host atoms at `± (a/2) e_k` from an octahedral site
of type `k` are bcc lattice points. -/
theorem bccOctaSite_axis_atoms {k : Fin 3} {m : Fin 3 → ℤ} (hSite : IsBccOctaSiteHalf k m) :
    IsBccAtomHalf (m + Pi.single k 1) ∧ IsBccAtomHalf (m - Pi.single k 1) := by
  unfold IsBccOctaSiteHalf at hSite
  unfold IsBccAtomHalf
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff] at hSite ⊢
  fin_cases k <;> simp [Int.even_iff, Int.odd_iff] at hSite ⊢ <;> omega

/-- **Site geometry, jumps.** Each of the four jumps from an octahedral site of type `k` lands on
an octahedral site, of type `bccOctaNeighbourType k j ≠ k`. -/
theorem bccOctaSite_step {k : Fin 3} {m : Fin 3 → ℤ} (hSite : IsBccOctaSiteHalf k m) (j : Fin 4) :
    bccOctaNeighbourType k j ≠ k ∧
      IsBccOctaSiteHalf (bccOctaNeighbourType k j) (m + bccOctaStep k j) := by
  unfold IsBccOctaSiteHalf at hSite ⊢
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff] at hSite ⊢
  fin_cases k <;> fin_cases j <;>
    simp [bccOctaNeighbourType, bccOctaStep, Int.odd_iff] at hSite ⊢ <;> omega

/-- Each jump is perpendicular to the tetragonal axis `k` of its starting site. -/
theorem bccOctaJump_perp (a : ℝ) (k : Fin 3) (j : Fin 4) : bccOctaJump a k j k = 0 := by
  fin_cases k <;> fin_cases j <;> simp [bccOctaJump, bccOctaStep]

/-- Each jump has length `a/2`: `|r_{k,j}|² = (a/2)²`. -/
theorem bccOctaJump_sq_norm (a : ℝ) (k : Fin 3) (j : Fin 4) :
    ∑ i, bccOctaJump a k j i ^ 2 = (a / 2) ^ 2 := by
  fin_cases k <;> fin_cases j <;> simp [bccOctaJump, bccOctaStep, Fin.sum_univ_three]

/-- The scalar diffusivity is one third of the trace of the diffusion tensor. -/
theorem jumpDiffusivity_eq_trace {m : ℕ} (Γ : Fin m → ℝ) (r : Fin m → Fin 3 → ℝ) :
    jumpDiffusivity Γ r = Matrix.trace (jumpDiffusionTensor Γ r) / 3 := by
  simp only [jumpDiffusivity, jumpDiffusionTensor, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three, ← Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Interstitial diffusivity for bcc octahedral sites.** With equal rate `Γ` to each of the four
neighbouring octahedral sites, `D = Γ a²/6` for every site type `k`. -/
theorem jumpDiffusivity_bccOcta {Γj : Fin 4 → ℝ} {Γ : ℝ} (a : ℝ) (k : Fin 3)
    (hΓ : ∀ j, Γj j = Γ) :
    jumpDiffusivity Γj (bccOctaJump a k) = Γ * a ^ 2 / 6 := by
  simp only [jumpDiffusivity, bccOctaJump_sq_norm, hΓ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Per-site tensor.** From a site of type `k` the diffusion tensor is
`(Γ a²/4)(I − e_k e_kᵀ)`: anisotropic, with no motion along the tetragonal axis. -/
theorem jumpDiffusionTensor_bccOcta {Γj : Fin 4 → ℝ} {Γ : ℝ} (a : ℝ) (k : Fin 3)
    (hΓ : ∀ j, Γj j = Γ) :
    jumpDiffusionTensor Γj (bccOctaJump a k) =
      Matrix.of fun i i' => if i = i' ∧ i ≠ k then Γ * a ^ 2 / 4 else 0 := by
  ext i i'
  simp only [jumpDiffusionTensor, Matrix.of_apply, hΓ, Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases i' <;> simp [bccOctaJump, bccOctaStep] <;> ring

/-- **Cubic average.** With the three site types equally occupied (`p k = 1/3`), the averaged
diffusion tensor is isotropic, `(Γ a²/6) I`. -/
theorem jumpDiffusionTensor_bccOcta_cubicAverage {Γj : Fin 4 → ℝ} {Γ : ℝ} {p : Fin 3 → ℝ}
    (a : ℝ) (hΓ : ∀ j, Γj j = Γ) (hEqualOcc : ∀ k, p k = 1 / 3) :
    ∑ k, p k • jumpDiffusionTensor Γj (bccOctaJump a k) =
      (Γ * a ^ 2 / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i i'
  simp only [jumpDiffusionTensor_bccOcta a _ hΓ, hEqualOcc, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases i' <;> simp <;> ring

/-- **Arrhenius form.** With thermally activated jumps `Γ = ν e^{−Q/kT}`,
`D = (a² ν/6) e^{−Q/kT}`. -/
theorem jumpDiffusivity_bccOcta_arrhenius {Γj : Fin 4 → ℝ} (a ν kB T Q : ℝ) (k : Fin 3)
    (hΓ : ∀ j, Γj j = ν * Real.exp (-Q / (kB * T))) :
    jumpDiffusivity Γj (bccOctaJump a k) = a ^ 2 * ν / 6 * Real.exp (-Q / (kB * T)) := by
  rw [jumpDiffusivity_bccOcta a k hΓ]
  ring

end Coelestis.DefectsDiffusion
