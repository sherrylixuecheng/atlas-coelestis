import Coelestis.Elasticity.CubicSymmetry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# EA-03 · Cauchy relations for central pair forces

**Theory.** In a crystal held together by central pair forces, with every atom at a centre of
inversion, the elastic constants satisfy the Cauchy relations. For a cubic crystal they reduce to
`C₁₂ = C₄₄`.

**Setting.** One atom per primitive cell (a Bravais lattice), positive volume `Ω > 0` per atom. The
neighbour shell is a finite set `S` of nonzero vectors `R ∈ ℝ³` (`Fin 3 → ℝ`, Euclidean length
`|R|`). A pair potential `φ` is differentiable on `(0, ∞)` with derivative `φ₁ = φ′`, and `φ₁` is
differentiable on `(0, ∞)` with derivative `φ₂ = φ″`; these are explicit hypotheses. Truncating the
lattice sum to `S` is a modelling assumption, as for any finite shell. A homogeneous
displacement gradient `ε` maps each bond `R` to `(I + ε) R`. The energy per site is
`E(ε) = ½ ∑_{R∈S} φ(|(I + ε) R|)`.

**What is proved.**
* The first strain derivative of `E/Ω` is the stress `σⱼₗ = (1/(2Ω)) ∑_R φ′ Rⱼ Rₗ/|R|`.
* The mixed second derivative is `Cᵢⱼₖₗ + δᵢₖ σⱼₗ` with
  `Cᵢⱼₖₗ = (1/(2Ω)) ∑_R (φ″ − φ′/|R|) Rᵢ Rⱼ Rₖ Rₗ / |R|²`.
* Under the zero-stress hypothesis `∑_R φ′(|R|) Rⱼ Rₗ / |R| = 0` the stress term drops out, so `C`
  is the elastic tensor. This derives the zero-stress formula; it is not assumed.
* If `S = −S` (centrosymmetric site), the net force on an atom vanishes under every homogeneous
  deformation that keeps all deformed bonds nonzero. In this one-atom cell there is no relative
  basis coordinate to relax.
* `C` is symmetric under all 24 permutations of its indices. This gives the six Cauchy relations
  `C₂₃ = C₄₄, C₃₁ = C₅₅, C₁₂ = C₆₆, C₁₄ = C₅₆, C₂₅ = C₆₄, C₃₆ = C₄₅` (Voigt order
  `xx, yy, zz, yz, xz, xy`; Lean indices are 0-based).
* If `S` is closed under signed permutations of the axes (cubic), `C` is EA-02's cubic tensor
  `cubic C₁₁ C₁₂ C₄₄` with `C₄₄ = C₁₂`. The fcc nearest-neighbour shell in the tests gives
  `C₁₁ = 1` and `C₁₂ = C₄₄ = 1/2` at primitive-cell volume `Ω = 2` in the test's half-cube-edge
  units, so `C₁₁ ≠ C₁₂` in general.

**Conventions.** `ε` is the displacement gradient, not the symmetrized strain. At zero stress the
second derivatives agree with those in the symmetric (Lagrangian) strain. Stress is
tensile-positive, as in `OMAIElasticity`. The Voigt matrix `toVoigt C` has entries
`C_{αβ} = C_{ij kl}` with no shear factors.

**Not covered.** Collapsed deformed bonds, where a central force direction is undefined. Lattices
with a basis or with sites that are not inversion centres, where internal
strain breaks the relations. Many-body, angular or embedded-atom forces, which break them. Infinite
lattice sums and their convergence. Thermal and zero-point contributions. Stressed reference states,
where only `C + δσ` is computed. The size of the observed deviations (`C₁₂ − C₄₄`) in real crystals.

**Proof sketch.** The chain rule through `|v| = √(∑ vₘ²)` gives the derivatives on a
neighbourhood of zero strain, where every bond length stays positive. Each bond contributes
`(φ″ − φ′/r) (R·AR)(R·BR)/r² + φ′ (AR·BR)/r`, and contracting with matrix units gives `C + δσ`.
Index symmetry holds because `Rᵢ Rⱼ Rₖ Rₗ` is a product. The cubic case reindexes the sum by the
signed permutation and applies EA-02 (`cubicInvariant_iff`). The force vanishes because the bonds
`R` and `−R` cancel.

Catalogue: EA-03 (`catalog/52_Elasticity.toml`). Reuses `Stiffness`, `Tensor2`, `kron`, `cubic`
from `OMAIElasticity` and `CubicInvariant`, `cubicInvariant_iff` from EA-02.
-/

namespace Coelestis.Elasticity

open OMAI.PhyslibBridge.Elasticity
open Filter Topology

/-- Euclidean length `|R|` of a Cartesian vector. -/
noncomputable def bondLength (R : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ m, R m ^ 2)

/-- Energy per lattice site, `E(ε) = ½ ∑_{R∈S} φ(|(I + ε) R|)`, of the homogeneously deformed
lattice with displacement gradient `ε`; each bond is shared by two sites. -/
noncomputable def latticeEnergy (S : Finset (Fin 3 → ℝ)) (φ : ℝ → ℝ)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2) * ∑ R ∈ S, φ (bondLength (R + ε.mulVec R))

/-- Stress of the undeformed lattice, `σⱼₗ = (1/(2Ω)) ∑_R φ′(|R|) Rⱼ Rₗ / |R|`, with `φ₁ = φ′`
and positive `Ω` the volume per site. Physical theorems below require `0 < Ω`. -/
noncomputable def pairStress (S : Finset (Fin 3 → ℝ)) (φ₁ : ℝ → ℝ) (Ω : ℝ) : Tensor2 :=
  fun j l => (1 / (2 * Ω)) * ∑ R ∈ S, φ₁ (bondLength R) * (R j * R l) / bondLength R

/-- Pair-potential elastic tensor in zero-stress form,
`Cᵢⱼₖₗ = (1/(2Ω)) ∑_R (φ″(|R|) − φ′(|R|)/|R|) Rᵢ Rⱼ Rₖ Rₗ / |R|²`, with `φ₁ = φ′`, `φ₂ = φ″`
and positive `Ω` the volume per site. Physical theorems below require `0 < Ω`. -/
noncomputable def pairStiffness (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ) :
    Stiffness :=
  fun i j k l => (1 / (2 * Ω)) * ∑ R ∈ S,
    (φ₂ (bondLength R) - φ₁ (bondLength R) / bondLength R) * (R i * R j * R k * R l)
      / bondLength R ^ 2

/-- Voigt index `α ↦ (i, j)`, order `xx, yy, zz, yz, xz, xy` (0-based). -/
def voigtPair : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]

/-- The 6 × 6 Voigt matrix `C_{αβ} = C_{ij kl}` of a fourth-rank stiffness. -/
def toVoigt (C : Stiffness) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun α β => C (voigtPair α).1 (voigtPair α).2 (voigtPair β).1 (voigtPair β).2

/-- A neighbour set closed under the signed permutations of the coordinate axes, the convention
of EA-02's `CubicInvariant`. -/
def CubicStar (S : Finset (Fin 3 → ℝ)) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), (∀ i, s i ^ 2 = 1) →
    ∀ R ∈ S, (fun a => s a * R (p a)) ∈ S

private theorem hasDerivAt_bondLength_line (c b : Fin 3 → ℝ) (x : ℝ)
    (hpos : 0 < ∑ m, (c m + x * b m) ^ 2) :
    HasDerivAt (fun t => bondLength (c + t • b))
      ((∑ m, (c m + x * b m) * b m) / bondLength (c + x • b)) x := by
  have hq : HasDerivAt (fun t => ∑ m, (c m + t * b m) ^ 2)
      (∑ m, 2 * (c m + x * b m) * b m) x := by
    have := HasDerivAt.sum (u := Finset.univ) (x := x)
      (A := fun m t => (c m + t * b m) ^ 2) (A' := fun m => 2 * (c m + x * b m) * b m)
      (fun m _ => by
        have h := (((hasDerivAt_id x).mul_const (b m)).const_add (c m)).pow 2
        convert h using 1
        · funext t; simp
        · simp)
    convert this using 1
    funext t
    simp [Finset.sum_apply]
  have hs := hq.sqrt (ne_of_gt hpos)
  have hfun : (fun t => bondLength (c + t • b)) = fun t => Real.sqrt (∑ m, (c m + t * b m) ^ 2) := by
    funext t; simp [bondLength]
  rw [hfun]
  convert hs using 1
  simp only [bondLength, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ m, 2 * (c m + x * b m) * b m = 2 * ∑ m, (c m + x * b m) * b m by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring]
  have : Real.sqrt (∑ m, (c m + x * b m) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

private theorem sum4_swap (A B : Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin 3 → ℝ))
    (F : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (∑ R ∈ S, F R i j k l)
      = ∑ R ∈ S, ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * F R i j k l := by
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (t := S)]

private theorem deform_line (A B : Matrix (Fin 3) (Fin 3) ℝ) (R : Fin 3 → ℝ) (s t : ℝ) :
    R + (s • A + t • B).mulVec R = (R + s • A.mulVec R) + t • B.mulVec R := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, add_assoc]

private theorem sumsq_pos_of_ne_zero (R : Fin 3 → ℝ) (hR : R ≠ 0) : 0 < ∑ m, R m ^ 2 := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hR
  have hle : R m ^ 2 ≤ ∑ m, R m ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (R i)) (Finset.mem_univ m)
  have : 0 < R m ^ 2 := by simpa using pow_pos (abs_pos.mpr hm) 2
  linarith

private theorem bondLength_pos (R : Fin 3 → ℝ) (hR : R ≠ 0) : 0 < bondLength R :=
  Real.sqrt_pos.2 (sumsq_pos_of_ne_zero R hR)

private theorem bond_contraction (A B : Matrix (Fin 3) (Fin 3) ℝ) (R : Fin 3 → ℝ) (f g : ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (f * (R i * R j * R k * R l) + kron i k * (g * (R j * R l)))
      = f * (∑ m, R m * A.mulVec R m) * (∑ m, R m * B.mulVec R m)
        + g * ∑ m, A.mulVec R m * B.mulVec R m := by
  simp only [Fin.sum_univ_three, kron, Matrix.mulVec, dotProduct]
  simp
  ring

private theorem bondLength_signedPerm (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (R : Fin 3 → ℝ) :
    bondLength (fun a => s a * R (p a)) = bondLength R := by
  unfold bondLength
  congr 1
  calc ∑ m, (s m * R (p m)) ^ 2 = ∑ m, R (p m) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, hs, one_mul]
    _ = ∑ m, R m ^ 2 := Equiv.sum_comp p (fun m => R m ^ 2)

/-- **Stress of the pair-potential lattice.** Along any homogeneous displacement gradient
`t • B`, the energy per cell volume `E(t B) / Ω` has derivative `∑ₖₗ Bₖₗ σₖₗ` at `t = 0`, with
`σ = pairStress S φ₁ Ω`. So `pairStress` is the (tensile-positive) stress of the undeformed
lattice, and the zero-stress hypothesis below says exactly that it vanishes. -/
theorem hasDerivAt_latticeEnergy (S : Finset (Fin 3 → ℝ)) (φ φ₁ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ R ∈ S, R ≠ 0)
    (hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r)
    (B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => latticeEnergy S φ (t • B) / Ω)
      (∑ k, ∑ l, B k l * pairStress S φ₁ Ω k l) 0 := by
  have hR : ∀ R ∈ S, HasDerivAt (fun t : ℝ => φ (bondLength (R + t • B.mulVec R)))
      (φ₁ (bondLength R) * ((∑ m, R m * B.mulVec R m) / bondLength R)) 0 := by
    intro R hRS
    have hr := bondLength_pos R (hS R hRS)
    have hline := hasDerivAt_bondLength_line R (B.mulVec R) 0
      (by simpa using sumsq_pos_of_ne_zero R (hS R hRS))
    have h := HasDerivAt.comp (0 : ℝ) (hφ (bondLength (R + (0 : ℝ) • B.mulVec R)) (by simpa using hr)) hline
    exact h.congr_deriv (by simp)
  have hsum := (HasDerivAt.sum (u := S) (fun R hRS => hR R hRS)).const_mul (1 / 2) |>.div_const Ω
  convert hsum using 1
  · funext t
    simp only [latticeEnergy, Matrix.smul_mulVec, Finset.sum_apply]
  simp only [pairStress, Finset.mul_sum]
  simp_rw [Finset.sum_comm (t := S)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun R hRS => ?_
  have hr := (bondLength_pos R (hS R hRS)).ne'
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  field_simp

/-- **Second strain derivative of the lattice energy.** For two homogeneous displacement-gradient
directions `A`, `B`, the mixed second derivative of the energy per cell volume at zero strain is
`∑ᵢⱼₖₗ Aᵢⱼ Bₖₗ (Cᵢⱼₖₗ + δᵢₖ σⱼₗ)`, with `C = pairStiffness S φ₁ φ₂ Ω` and
`σ = pairStress S φ₁ Ω`. Taking `A`, `B` to be matrix units recovers each component. -/
theorem hasDerivAt_deriv_latticeEnergy (S : Finset (Fin 3 → ℝ)) (φ φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ R ∈ S, R ≠ 0)
    (hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r)
    (hφ₁ : ∀ r, 0 < r → HasDerivAt φ₁ (φ₂ r) r)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => latticeEnergy S φ (s • A + t • B) / Ω) 0)
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l *
        (pairStiffness S φ₁ φ₂ Ω i j k l + kron i k * pairStress S φ₁ Ω j l)) 0 := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s : ℝ => (1 / 2 * ∑ R ∈ S,
      φ₁ (bondLength ((R + s • A.mulVec R) + (0 : ℝ) • B.mulVec R)) *
        ((∑ m, ((R + s • A.mulVec R) m + 0 * B.mulVec R m) * B.mulVec R m) /
          bondLength ((R + s • A.mulVec R) + (0 : ℝ) • B.mulVec R))) / Ω := ⟨_, rfl⟩
  have hEv : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ R ∈ S,
      0 < ∑ m, ((R + s • A.mulVec R) m + 0 * B.mulVec R m) ^ 2 := by
    refine (Filter.eventually_all_finset S).2 fun R hR => ?_
    have hc : Continuous fun s : ℝ => ∑ m, ((R + s • A.mulVec R) m + 0 * B.mulVec R m) ^ 2 := by
      fun_prop
    refine ContinuousAt.eventually_lt continuousAt_const hc.continuousAt ?_
    simpa using sumsq_pos_of_ne_zero R (hS R hR)
  have hInner : ∀ s : ℝ, (∀ R ∈ S, 0 < ∑ m, ((R + s • A.mulVec R) m + 0 * B.mulVec R m) ^ 2) →
      HasDerivAt (fun t : ℝ => latticeEnergy S φ (s • A + t • B) / Ω) (G s) 0 := by
    intro s hs
    have hR : ∀ R ∈ S, HasDerivAt (fun t : ℝ => φ (bondLength ((R + s • A.mulVec R) + t • B.mulVec R)))
        (φ₁ (bondLength ((R + s • A.mulVec R) + (0 : ℝ) • B.mulVec R)) *
          ((∑ m, ((R + s • A.mulVec R) m + 0 * B.mulVec R m) * B.mulVec R m) /
            bondLength ((R + s • A.mulVec R) + (0 : ℝ) • B.mulVec R))) 0 := by
      intro R hRS
      have hline := hasDerivAt_bondLength_line (R + s • A.mulVec R) (B.mulVec R) 0 (hs R hRS)
      have hpos : 0 < bondLength ((R + s • A.mulVec R) + (0 : ℝ) • B.mulVec R) := by
        refine Real.sqrt_pos.2 ?_
        simpa using hs R hRS
      exact HasDerivAt.comp (0 : ℝ) (hφ _ hpos) hline
    have hsum := (HasDerivAt.sum (u := S) (fun R hRS => hR R hRS)).const_mul (1 / 2) |>.div_const Ω
    rw [hG]
    convert hsum using 1
    funext t
    simp only [latticeEnergy, deform_line, Finset.sum_apply]
  have hEq : (fun s : ℝ => deriv (fun t : ℝ => latticeEnergy S φ (s • A + t • B) / Ω) 0) =ᶠ[𝓝 0] G :=
    hEv.mono fun s hs => (hInner s hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  simp only [zero_smul, add_zero, zero_mul] at hG
  rw [hG]
  have hterm : ∀ R ∈ S, HasDerivAt (fun s : ℝ => φ₁ (bondLength (R + s • A.mulVec R)) *
      ((∑ m, (R + s • A.mulVec R) m * B.mulVec R m) / bondLength (R + s • A.mulVec R)))
      (φ₂ (bondLength R) * ((∑ m, R m * A.mulVec R m) / bondLength R) *
          ((∑ m, R m * B.mulVec R m) / bondLength R) +
        φ₁ (bondLength R) * (((∑ m, A.mulVec R m * B.mulVec R m) * bondLength R -
          (∑ m, R m * B.mulVec R m) * ((∑ m, R m * A.mulVec R m) / bondLength R)) /
            bondLength R ^ 2)) 0 := by
    intro R hRS
    have hr := bondLength_pos R (hS R hRS)
    have hL := hasDerivAt_bondLength_line R (A.mulVec R) 0
      (by simpa using sumsq_pos_of_ne_zero R (hS R hRS))
    simp only [zero_mul, add_zero, zero_smul] at hL
    have hPfun : (fun s : ℝ => ∑ m, (R + s • A.mulVec R) m * B.mulVec R m)
        = fun s : ℝ => (∑ m, R m * B.mulVec R m) + s * ∑ m, A.mulVec R m * B.mulVec R m := by
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    have hP : HasDerivAt (fun s : ℝ => ∑ m, (R + s • A.mulVec R) m * B.mulVec R m)
        (∑ m, A.mulVec R m * B.mulVec R m) 0 := by
      rw [hPfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ m, A.mulVec R m * B.mulVec R m)).const_add
        (∑ m, R m * B.mulVec R m)
    have hφL : HasDerivAt (fun s : ℝ => φ₁ (bondLength (R + s • A.mulVec R)))
        (φ₂ (bondLength R) * ((∑ m, R m * A.mulVec R m) / bondLength R)) 0 := by
      have h := HasDerivAt.comp (0 : ℝ)
        (hφ₁ (bondLength (R + (0 : ℝ) • A.mulVec R)) (by simpa using hr)) hL
      simp only [zero_smul, add_zero] at h
      exact h
    exact (hφL.mul (hP.div hL (by simpa using hr.ne'))).congr_deriv (by simp)
  have hsum := (HasDerivAt.sum (u := S) (fun R hRS => hterm R hRS)).const_mul (1 / 2)
    |>.div_const Ω
  convert hsum using 1
  · funext x
    simp only [Finset.sum_apply]
  have hpt : ∀ i j k l, pairStiffness S φ₁ φ₂ Ω i j k l + kron i k * pairStress S φ₁ Ω j l
      = ∑ R ∈ S, ((1 / (2 * Ω) * ((φ₂ (bondLength R) - φ₁ (bondLength R) / bondLength R)
          / bondLength R ^ 2)) * (R i * R j * R k * R l)
        + kron i k * ((1 / (2 * Ω) * (φ₁ (bondLength R) / bondLength R)) * (R j * R l))) := by
    intro i j k l
    simp only [pairStiffness, pairStress, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => by ring
  simp_rw [hpt]
  rw [sum4_swap A B S (fun R i j k l => (1 / (2 * Ω) * ((φ₂ (bondLength R) - φ₁ (bondLength R) /
      bondLength R) / bondLength R ^ 2)) * (R i * R j * R k * R l)
        + kron i k * ((1 / (2 * Ω) * (φ₁ (bondLength R) / bondLength R)) * (R j * R l)))]
  simp_rw [bond_contraction]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun R hRS => ?_
  have hr := (bondLength_pos R (hS R hRS)).ne'
  field_simp
  ring

/-- **Elastic constants of a stress-free pair lattice.** If the lattice is in equilibrium under
zero applied stress, `∑_R φ′(|R|) Rⱼ Rₗ / |R| = 0`, the second strain derivative of the energy
per cell volume is given by `pairStiffness` alone: the formula
`Cᵢⱼₖₗ = (1/(2Ω)) ∑_R (φ″ − φ′/|R|) Rᵢ Rⱼ Rₖ Rₗ / |R|²` is the zero-stress elastic tensor. -/
theorem hasDerivAt_deriv_latticeEnergy_of_zeroStress (S : Finset (Fin 3 → ℝ))
    (φ φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ) (hΩ : 0 < Ω) (hS : ∀ R ∈ S, R ≠ 0)
    (hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r)
    (hφ₁ : ∀ r, 0 < r → HasDerivAt φ₁ (φ₂ r) r)
    (hZero : ∀ j l, ∑ R ∈ S, φ₁ (bondLength R) * (R j * R l) / bondLength R = 0)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => latticeEnergy S φ (s • A + t • B) / Ω) 0)
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * pairStiffness S φ₁ φ₂ Ω i j k l) 0 := by
  have h := hasDerivAt_deriv_latticeEnergy S φ φ₁ φ₂ Ω hΩ hS hφ hφ₁ A B
  simpa [pairStress, hZero] using h

/-- **Centrosymmetric site: no internal force.** If the neighbour set is closed under
`R ↦ −R` and every deformed bond is nonzero, the net central pair force on the reference atom
vanishes under the homogeneous deformation `ε`. The force direction is undefined at a collapsed
bond, so no claim is made for deformations that collapse one. -/
theorem centralForce_eq_zero (S : Finset (Fin 3 → ℝ)) (hNeg : ∀ R ∈ S, -R ∈ S)
    (φ₁ : ℝ → ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ)
    (_hNoCollapse : ∀ R ∈ S, R + ε.mulVec R ≠ 0) :
    ∑ R ∈ S, (φ₁ (bondLength (R + ε.mulVec R)) / bondLength (R + ε.mulVec R)) •
      (R + ε.mulVec R) = 0 := by
  set f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun R =>
    (φ₁ (bondLength (R + ε.mulVec R)) / bondLength (R + ε.mulVec R)) • (R + ε.mulVec R) with hf
  have hodd : ∀ R, f (-R) = -f R := by
    intro R
    have hv : -R + ε.mulVec (-R) = -(R + ε.mulVec R) := by
      rw [Matrix.mulVec_neg, neg_add]
    have hlen : ∀ v : Fin 3 → ℝ, bondLength (-v) = bondLength v := by
      intro v; simp [bondLength]
    simp only [hf, hv, hlen, smul_neg]
  have hsum : ∑ R ∈ S, f R = ∑ R ∈ S, f (-R) :=
    Finset.sum_nbij' (fun R => -R) (fun R => -R) (fun R hR => hNeg R hR) (fun R hR => hNeg R hR)
      (fun R _ => neg_neg R) (fun R _ => neg_neg R) (fun R _ => by simp)
  simp only [hodd, Finset.sum_neg_distrib] at hsum
  funext m
  have hm := congrFun hsum m
  simp only [Pi.neg_apply, Pi.zero_apply] at hm ⊢
  linarith

/-- **Full index symmetry.** The pair-potential stiffness is invariant under every permutation of
its four Cartesian indices, not only under the minor and major symmetries of a general
elastic tensor. -/
theorem pairStiffness_perm (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (_hΩ : 0 < Ω) (p : Equiv.Perm (Fin 4)) (a : Fin 4 → Fin 3) :
    pairStiffness S φ₁ φ₂ Ω (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3))
      = pairStiffness S φ₁ φ₂ Ω (a 0) (a 1) (a 2) (a 3) := by
  unfold pairStiffness
  congr 1
  refine Finset.sum_congr rfl fun R _ => ?_
  have hprod : R (a (p 0)) * R (a (p 1)) * R (a (p 2)) * R (a (p 3))
      = R (a 0) * R (a 1) * R (a 2) * R (a 3) := by
    have h := Equiv.prod_comp p (fun m => R (a m))
    simp only [Fin.prod_univ_four] at h
    exact h
  rw [hprod]

/-- **The six Cauchy relations** in Voigt notation (indices printed 0-based, Voigt pair order
`xx, yy, zz, yz, xz, xy`): `C₂₃ = C₄₄`, `C₃₁ = C₅₅`, `C₁₂ = C₆₆`, `C₁₄ = C₅₆`,
`C₂₅ = C₆₄`, `C₃₆ = C₄₅`, for every finite neighbour set. -/
theorem cauchy_relations (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (_hΩ : 0 < Ω) :
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 1 2 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 3 3 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 2 0 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 4 4 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 0 1 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 5 5 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 0 3 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 4 5 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 1 4 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 5 3 ∧
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 2 5 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 3 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [toVoigt, voigtPair] <;> simp <;>
    (unfold pairStiffness; congr 1; exact Finset.sum_congr rfl fun R _ => by ring)

/-- A neighbour set invariant under the signed coordinate permutations (the cube group with
inversion) gives a stiffness invariant in the sense of EA-02. -/
theorem pairStiffness_cubicInvariant (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (_hΩ : 0 < Ω) (hCubic : CubicStar S) : CubicInvariant (pairStiffness S φ₁ φ₂ Ω) := by
  intro p s hs a b c d
  unfold pairStiffness
  set g : (Fin 3 → ℝ) → ℝ := fun R =>
    (φ₂ (bondLength R) - φ₁ (bondLength R) / bondLength R) * (R a * R b * R c * R d)
      / bondLength R ^ 2 with hg
  have hsum : ∑ R ∈ S, g (fun x => s x * R (p x)) = ∑ R ∈ S, g R := by
    refine Finset.sum_nbij' (fun R x => s x * R (p x)) (fun R x => s (p⁻¹ x) * R (p⁻¹ x))
      (fun R hR => hCubic p s hs R hR)
      (fun R hR => hCubic p⁻¹ (fun x => s (p⁻¹ x)) (fun i => hs _) R hR)
      (fun R _ => ?_) (fun R _ => ?_) (fun R _ => rfl)
    · funext x
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [← mul_assoc, ← sq, hs, one_mul]
    · funext x
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [← mul_assoc, ← sq, hs, one_mul]
  rw [← hsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [hg, bondLength_signedPerm p s hs R]
  ring

/-- **Cubic lattice.** For a cubic neighbour set the pair-potential stiffness is the cubic tensor
of EA-02 with `C₄₄ = C₁₂`; only two constants `C₁₁ = C₀₀₀₀` and `C₁₂ = C₀₀₁₁` remain. -/
theorem pairStiffness_eq_cubic (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hCubic : CubicStar S) :
    pairStiffness S φ₁ φ₂ Ω = cubic (pairStiffness S φ₁ φ₂ Ω 0 0 0 0)
      (pairStiffness S φ₁ φ₂ Ω 0 0 1 1) (pairStiffness S φ₁ φ₂ Ω 0 0 1 1) := by
  have hMinor : ∀ a b c d, pairStiffness S φ₁ φ₂ Ω a b c d = pairStiffness S φ₁ φ₂ Ω b a c d ∧
      pairStiffness S φ₁ φ₂ Ω a b c d = pairStiffness S φ₁ φ₂ Ω a b d c := fun a b c d =>
    ⟨by unfold pairStiffness; congr 1; exact Finset.sum_congr rfl fun R _ => by ring,
     by unfold pairStiffness; congr 1; exact Finset.sum_congr rfl fun R _ => by ring⟩
  have h := (cubicInvariant_iff _ hMinor).mp (pairStiffness_cubicInvariant S φ₁ φ₂ Ω hΩ hCubic)
  have h1212 : pairStiffness S φ₁ φ₂ Ω 1 2 1 2 = pairStiffness S φ₁ φ₂ Ω 0 0 1 1 := by
    have h1122 : pairStiffness S φ₁ φ₂ Ω 1 2 1 2 = pairStiffness S φ₁ φ₂ Ω 1 1 2 2 := by
      unfold pairStiffness; congr 1; exact Finset.sum_congr rfl fun R _ => by ring
    rw [h1122, h]
    simp [cubic, kron]
  rw [h1212] at h
  exact h

/-- **Cauchy relation for a cubic crystal:** `C₁₂ = C₄₄` in Voigt notation. -/
theorem cauchy_c12_eq_c44 (S : Finset (Fin 3 → ℝ)) (φ₁ φ₂ : ℝ → ℝ) (Ω : ℝ)
    (hΩ : 0 < Ω) (hCubic : CubicStar S) :
    toVoigt (pairStiffness S φ₁ φ₂ Ω) 0 1 = toVoigt (pairStiffness S φ₁ φ₂ Ω) 3 3 := by
  simp only [toVoigt, voigtPair]
  simp
  rw [pairStiffness_eq_cubic S φ₁ φ₂ Ω hΩ hCubic]
  simp [cubic, kron]

end Coelestis.Elasticity
