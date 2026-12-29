import Coelestis.Spectroscopy.TRKLocalPotential

/-!
# SP-06 · Many-electron Thomas–Reiche–Kuhn sum rule and a nonlocal-potential counterexample (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/TRKManyElectron.lean`, under the
same names; the setting is documented there.

Proof sketch:
1. `doubleCommutator_kinetic_apply_self`: with `C = ⁅X, P⁆`, the ring identity
   `⁅X, ⁅P², X⁆⁆ = −(2C² + PXC − PCX + XCP − CXP)`; `C` is anti-Hermitian, so its column and row
   `g` are `iħ e_g`, and row `g` of `XC` is `iħ` times row `g` of `X`. The mixed terms cancel and
   `C²` gives `−ħ²`, so the `(g, g)` entry is `2ħ²` (as in `doubleCommutator_apply_self_of_local`).
2. `doubleCommutator_dipole_apply_self`: `U` and `W` commute with `D = Σ_k X k`, so
   `[D,[H,D]] = Σ_j (1/2m) [D,[P_j², D]]`. Since `[D, P_j] = Σ_k [X k, P j]`, the hypotheses give
   `[D, P_j] = iħ` on `|g⟩` and on `D|g⟩ = Σ_l X l|g⟩`; step 1 with `X := D`, `P := P j` gives
   `2ħ²` per particle, and the sum is `N ħ²/m`.
3. `trk_sum_rule_many_electron`: SP-06.4 (`sum_oscillatorStrength_eq`) with `x := D`.
4. `trk_sum_rule_fails_nonlocal`: the phase-rotated three-level oscillator truncation of the
   `TRKLocalPotential` tests (`m = 1`, `ħ = 2`) with `V = X²/2 + 2|1⟩⟨1|`; then
   `H = diag(1, 5, 2)`, `f₁ = (2m/ħ²)(5 − 1)|X₁₀|² = 2`, `f₂ = 0`, and `(V X)₁₀ = 7/2 ≠ 3/2 = (X V)₁₀`.

Catalogue id SP-06.
-/

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kinetic double commutator at the reference state (one coordinate).** For Hermitian `X`, `P`
with `[X, P] = iħ` on `|g⟩` and on `X|g⟩`, `⟨g|[X,[P²,X]]|g⟩ = 2ħ²`. No Hamiltonian is involved. -/
theorem doubleCommutator_kinetic_apply_self (ħ : ℝ) (X P : Matrix ι ι ℂ) (hX : X.IsHermitian)
    (hP : P.IsHermitian) (g : ι)
    (hCCR : ∀ i, ⁅X, P⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ i, (⁅X, P⁆ * X) i g = (Complex.I * ħ) * X i g) :
    ⁅X, ⁅P * P, X⁆⁆ g g = ((2 * ħ ^ 2 : ℝ) : ℂ) := by
  set C : Matrix ι ι ℂ := ⁅X, P⁆ with hCdef
  set c : ℂ := Complex.I * ħ with hcdef
  -- Ring identity.
  have hstep2 : ⁅X, ⁅P * P, X⁆⁆ =
      -(C * C + C * C + P * X * C - P * (C * X) + X * C * P - C * (X * P)) := by
    simp only [hCdef, Ring.lie_def]; noncomm_ring
  -- Row and column facts.
  have hCanti : Cᴴ = -C := by
    rw [hCdef, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.eq, hP.eq,
      neg_sub]
  have hcol : ∀ i, C i g = if i = g then c else 0 := by
    intro i; rw [hCCR i, Matrix.one_apply]; split_ifs <;> simp
  have hrow : ∀ i, C g i = if i = g then c else 0 := by
    intro i
    have h1 : C g i = -(Cᴴ g i) := by rw [hCanti]; simp
    rw [h1, conjTranspose_apply, hcol i]
    split_ifs <;> simp [hcdef, Complex.conj_ofReal]
  have hXC : ∀ i, (X * C) g i = c * X g i := by
    intro i
    have h1 : (X * C) g i = star ((X * C)ᴴ i g) := by simp
    rw [h1, conjTranspose_mul, hCanti, hX.eq, neg_mul, Matrix.neg_apply, hCCRx i,
      ← hX.apply g i]
    simp [hcdef, Complex.conj_ofReal]
  have hsum_col : ∀ (A : Matrix ι ι ℂ), (A * C) g g = A g g * c := by
    intro A; rw [Matrix.mul_apply]; simp [hcol, mul_ite]
  have hsum_row : ∀ (A : Matrix ι ι ℂ), (C * A) g g = c * A g g := by
    intro A; rw [Matrix.mul_apply]; simp [hrow, ite_mul]
  have hPCX : (P * (C * X)) g g = c * (P * X) g g := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (C * X) i g = (⁅X, P⁆ * X) i g from rfl, hCCRx i]; ring
  have hXCP : (X * C * P) g g = c * (X * P) g g := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hXC i]; ring
  have hCC : (C * C) g g = c * c := by rw [hsum_col, hrow]; simp
  have hc2 : c * c = -((ħ : ℂ) ^ 2) := by
    rw [hcdef]; ring_nf; rw [Complex.I_sq]; ring
  rw [hstep2, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply,
    hCC, hsum_col, hPCX, hXCP, hsum_row, hc2]
  push_cast
  ring

/-- **Many-electron double commutator of the total dipole.** For `N = card κ` particles with
Hermitian coordinates `X k` and momenta `P k`, potentials `U` (local one-body) and `W` (two-body,
position-dependent) commuting with every `X k`, `H = diagonal e = Σ_k P_k²/(2m) + U + W` and the
canonical commutators `[X k, P j] = iħ δ_kj` on `|g⟩` and on every `X l |g⟩`, the total dipole
`D = Σ_k X k` satisfies `⟨g|[D,[H,D]]|g⟩ = N ħ²/m`. -/
theorem doubleCommutator_dipole_apply_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m ħ : ℝ) (hm : m ≠ 0) (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ) (U W : Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (P k * P k) + U + W) (g : ι)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g) :
    ⁅∑ k, X k, ⁅diagonal (fun n => (e n : ℂ)), ∑ k, X k⁆⁆ g g =
      ((Fintype.card κ * (ħ ^ 2 / m) : ℝ) : ℂ) := by
  set D : Matrix ι ι ℂ := ∑ k, X k with hD
  clear_value D
  have hDherm : D.IsHermitian := by
    rw [IsHermitian, hD, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => hX k
  -- Potentials commuting with every position drop out.
  have hcomm : ∀ A : Matrix ι ι ℂ, (∀ k, A * X k = X k * A) → ⁅A, D⁆ = 0 := by
    intro A hA
    rw [Ring.lie_def, hD, Finset.mul_sum, Finset.sum_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => hA k
  have hinner : ⁅diagonal (fun n => (e n : ℂ)), D⁆ =
      ∑ j, ((1 / (2 * m) : ℝ) : ℂ) • ⁅P j * P j, D⁆ := by
    have hU0 : U * D - D * U = 0 := by rw [← Ring.lie_def]; exact hcomm U hU
    have hW0 : W * D - D * W = 0 := by rw [← Ring.lie_def]; exact hcomm W hW
    have hsplit : ∀ S : Matrix ι ι ℂ, (S + U + W) * D - D * (S + U + W) =
        (S * D - D * S) + (U * D - D * U) + (W * D - D * W) := fun S => by noncomm_ring
    rw [hHam, Ring.lie_def (∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (P k * P k) + U + W) D, hsplit, hU0,
      hW0, add_zero, add_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ring.lie_def (P j * P j) D, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hstep1 : ⁅D, ⁅diagonal (fun n => (e n : ℂ)), D⁆⁆ =
      ∑ j, ((1 / (2 * m) : ℝ) : ℂ) • ⁅D, ⁅P j * P j, D⁆⁆ := by
    rw [hinner, Ring.lie_def D, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ring.lie_def D ⁅P j * P j, D⁆, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  -- The canonical commutator of `D` with each momentum on `|g⟩` and `D|g⟩`.
  have hsumlie : ∀ j, ⁅D, P j⁆ = ∑ k, ⁅X k, P j⁆ := by
    intro j
    rw [hD, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (Ring.lie_def (X k) (P j)).symm
  have hCj : ∀ j i, ⁅D, P j⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g := by
    intro j i
    rw [hsumlie j, Matrix.sum_apply]
    simp only [hCCR]
    rw [← Finset.sum_mul]
    simp [Finset.sum_ite_eq']
  have hCxj : ∀ j i, (⁅D, P j⁆ * D) i g = (Complex.I * ħ) * D i g := by
    intro j i
    rw [hsumlie j, hD, Finset.sum_mul]
    simp only [Finset.mul_sum, Matrix.sum_apply, hCCRx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
    simp [Finset.sum_ite_eq']
  have hterm : ∀ j, ⁅D, ⁅P j * P j, D⁆⁆ g g = ((2 * ħ ^ 2 : ℝ) : ℂ) := fun j =>
    doubleCommutator_kinetic_apply_self ħ D (P j) hDherm (hP j) g (hCj j) (hCxj j)
  have hj : ∀ j, (((1 / (2 * m) : ℝ) : ℂ) • ⁅D, ⁅P j * P j, D⁆⁆) g g =
      ((ħ ^ 2 / m : ℝ) : ℂ) := by
    intro j
    rw [Matrix.smul_apply, hterm j, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [hstep1, Matrix.sum_apply]
  simp only [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

/-- **Many-electron Thomas–Reiche–Kuhn sum rule (finite basis).** Under the hypotheses of
`doubleCommutator_dipole_apply_self` and `ħ ≠ 0`, the oscillator strengths of the total dipole
`D = Σ_k X k` from the reference level `g` sum to the number of particles:
`Σ_{n≠g} f_n(D) = N`. -/
theorem trk_sum_rule_many_electron {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ)
    (U W : Matrix ι ι ℂ) (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (P k * P k) + U + W) (g : ι)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e (∑ k, X k) g n = Fintype.card κ := by
  have hDherm : (∑ k, X k).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => hX k
  rw [sum_oscillatorStrength_eq m ħ e _ hDherm g,
    doubleCommutator_dipole_apply_self m ħ hm e X P U W hX hP hU hW hHam g hCCR hCCRx,
    Complex.ofReal_re]
  field_simp

/-! ### Nonlocal counterexample

Phase-rotated three-level oscillator truncation (`m = ω = 1`, `ħ = 2`) as in the
`TRKLocalPotential` tests, with the local potential `X²/2` replaced by `X²/2 + 2|1⟩⟨1|`. -/

/-- Truncated position. -/
private def nlX : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1 - Complex.I; 0, 1 + Complex.I, 0]

/-- Truncated momentum. -/
private def nlP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0; Complex.I, 0, -1 - Complex.I; 0, -1 + Complex.I, 0]

/-- Local harmonic potential `X²/2` plus the separable (nonlocal) term `2|1⟩⟨1|`. -/
private noncomputable def nlV : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (nlX * nlX) + !![0, 0, 0; 0, 2, 0; 0, 0, 0]

/-- Energies of `H = P²/2 + V`. -/
private def nlE : Fin 3 → ℝ := ![1, 5, 2]

/-- **The TRK sum rule fails for a nonlocal potential.** On three levels, with `m = 1`, `ħ = 2`,
there are Hermitian `X`, `P`, `V` with `H = diagonal e = P²/(2m) + V`, a non-degenerate ground
state `0`, and the canonical commutator `[X, P] = iħ` on `|0⟩` and `X|0⟩`, every hypothesis of
`trk_sum_rule_of_local` except locality `V X = X V`, for which `Σ_{n≠0} f_n = 2 ≠ 1 = N`. -/
theorem trk_sum_rule_fails_nonlocal :
    ∃ (e : Fin 3 → ℝ) (X P V : Matrix (Fin 3) (Fin 3) ℂ), X.IsHermitian ∧ P.IsHermitian ∧
      V.IsHermitian ∧ V * X ≠ X * V ∧
      diagonal (fun n => (e n : ℂ)) = ((1 / (2 * 1) : ℝ) : ℂ) • (P * P) + V ∧
      IsSimpleGround e 0 ∧
      (∀ i, ⁅X, P⁆ i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0) ∧
      (∀ i, (⁅X, P⁆ * X) i 0 = (Complex.I * ((2 : ℝ) : ℂ)) * X i 0) ∧
      ∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 2 e X 0 n = 2 := by
  have hComm : ⁅nlX, nlP⁆ =
      diagonal ![2 * Complex.I, 2 * Complex.I, -4 * Complex.I] := by
    rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nlP, nlX, diagonal, Complex.ext_iff] <;> norm_num
  refine ⟨nlE, nlX, nlP, nlV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nlX, conjTranspose_apply, Complex.ext_iff]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nlP, conjTranspose_apply, Complex.ext_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nlV, nlX, conjTranspose_apply, Complex.ext_iff]
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    simp [nlV, nlX, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff] at h10
    norm_num at h10
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nlV, nlP, nlX, nlE, diagonal, Complex.ext_iff] <;> norm_num
  · intro n hn
    fin_cases n
    · exact absurd rfl hn
    · norm_num [nlE]
    · norm_num [nlE]
  · intro i; rw [hComm, Matrix.one_apply]; fin_cases i <;> simp [diagonal, mul_comm]
  · intro i; rw [hComm]
    fin_cases i <;> simp [nlX, diagonal, Matrix.mul_apply, mul_comm]
  · have huniv : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [oscillatorStrength, nlE, nlX, Complex.normSq_apply]
    norm_num

end Coelestis.Spectroscopy
