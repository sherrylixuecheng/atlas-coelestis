import Coelestis.QuantumDynamics.DiracFrenkel
import Coelestis.ManyBody.SlaterIdempotent
import QM.ManyBody.HartreeFockAufbau
import QM.ManyBody.QuasiFree
import QM.ManyBody.Wavefunction.Brillouin

/-!
# QD-06 · Time-dependent Hartree–Fock as Dirac–Frenkel on the Slater manifold (proof)

Proofs of the statements in `CoelestisStatements/QuantumDynamics/TDHartreeFock.lean`, under the
same names; see that file for the theory, the setting, the conventions and what is not covered.
The second-quantization layer is the vendored `lean_dft` library (`QM.ManyBody`); the Dirac–Frenkel
layer is QD-04 (`Coelestis.QuantumDynamics.DiracFrenkel`) and QD-05.

**Proof sketch.**

* QD-06.1/06.2 (tangent space). A one-body operator acts on a creation string as a derivation,
  `X̂ c†(φ₀) ⋯ c†(φ_{N-1})|vac⟩ = Σ_k c†(φ₀) ⋯ c†(X φ_k) ⋯ |vac⟩` (from `[X̂, c†(φ)] = c†(X φ)`,
  proved here from the CAR). The derivative of a string is the Leibniz sum (lean_dft's
  `hasDerivAt_strV`); with orthonormal orbitals it equals `X̂` applied to the string for
  `X = Σ_k φ̇_k φ_k†`, and the phase derivative is `N⁻¹ N̂` applied to the state. Conversely the
  orbitals `φ_k + t X φ_k` have velocity `X̂ Ψ`.
* QD-06.3. By QD-04.1 the Dirac–Frenkel velocity is `−i P_T H Ψ`. Since `P_T` is self-adjoint and
  fixes `c_i† c_j Ψ` and `c_j† c_i Ψ = (c_i† c_j)† Ψ`, the overlaps defining `rdm1Velocity` do not
  see the projection.
* QD-06.4. For Hermitian `H`, the exact density-matrix velocity is `i ⟨Ψ, [H, c_i† c_j] Ψ⟩`. The
  commutators `[c_p† c_q, c_x† c_y]` and `[c_p† c_q† c_l c_k, c_x† c_y]` are computed from the CAR
  (the three-body terms cancel), giving the first BBGKY equation in terms of `γ` and the two-body
  matrix `D`. At a determinant `D_{ij,kl} = γ_ik γ_jl − γ_il γ_jk` (Wick, via lean_dft's
  `wick_of_proj`), and a direct index computation turns the result into `−i [F(γ), γᵀ]` with
  lean_dft's `fockMat`.
* QD-06.5 differentiates `⟨Ψ, c_j† c_i Ψ⟩` along the solution and applies QD-06.3 and QD-06.4.
* QD-06.6. Energy conservation is QD-04.4; on a determinant `⟨Ψ, H Ψ⟩ = E_HF(γ)` (lean_dft's
  `energy_eq_rdm` with Wick). Idempotency and rank come from MB-07.1
  (`Coelestis.ManyBody.rdm1_idempotent_of_slater`).
* QD-06.7/06.8. From `P δ + δ P = δ` and `P² = P` one gets `P δ P = 0`, and `X = δ P − P δ` works.
* QD-06.9. `dE_HF/dt = Re Σ_ab F_ab γ̇_ab` (lean_dft's `linear_eq_fockMat`), and with
  `γ̇ᵀ = −i [F, γᵀ]` this is `Re (−i tr (F [F, γᵀ])) = 0`; likewise `tr [F, γᵀ] = 0`.

Catalogue id QD-06 (propositions QD-06.1–QD-06.9).
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace
open Matrix QM.ManyBody Set

variable {M : ℕ}

/-- An `N`-electron Slater determinant in MB-07's form: `Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1})|vac⟩` with
orthonormal orbitals `φ_a` and a phase `|c| = 1`. -/
def IsSlaterDet (N : ℕ) (Ψ : Fock M) : Prop :=
  ∃ Φ : Fin N → Fin M → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ = c • WithLp.toLp 2 (strV Φ)

/-- The tangent space of the Slater manifold at `Ψ`: the complex span of the one-body excitations
`c_i† c_j Ψ`. -/
noncomputable def slaterTangent (Ψ : Fock M) : Submodule ℂ (Fock M) :=
  Submodule.span ℂ (Set.range fun p : Fin M × Fin M => creOp p.1 (annOp p.2 Ψ))

/-- The Hamiltonian `ham h V` as a linear operator on the Fock space. -/
noncomputable def hamLin (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : Fock M →ₗ[ℂ] Fock M :=
  ((toFockCLM (ham h V) : Fock M →L[ℂ] Fock M) : Fock M →ₗ[ℂ] Fock M)

/-- The velocity of the density matrix `γ_ij = ⟨Ψ, c_i† c_j Ψ⟩` when the state moves with velocity
`v`: `γ̇_ij = ⟨v, c_i† c_j Ψ⟩ + ⟨Ψ, c_i† c_j v⟩`. -/
noncomputable def rdm1Velocity (Ψ v : Fock M) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => ⟪v, creOp i (annOp j Ψ)⟫_ℂ + ⟪Ψ, creOp i (annOp j v)⟫_ℂ

/-- **TDHF equation.** On `[a, b]` the transpose `P = γᵀ` (the projector onto the occupied
orbitals in lean_dft's convention) has entrywise derivative `Ṗ = −i (F(γ) P − P F(γ))`, i.e.
`i Ṗ = [F, P]`. -/
def IsTDHFSolution (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : ℝ) (γ : ℝ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => (γ s)ᵀ i j)
    ((-(Complex.I • (fockMat h V (γ t) * (γ t)ᵀ - (γ t)ᵀ * fockMat h V (γ t)))) i j) (Icc a b) t

/-! ### Second-quantized algebra -/

section Algebra
open Finset

/-- The expectation value `⟨Ψ, X Ψ⟩` of a Fock-space matrix. -/
private noncomputable def ev (Ψ : Fock M) (X : FockOp M) : ℂ := inner ℂ Ψ (toFockCLM X Ψ)

private lemma ev_add (Ψ : Fock M) (X Y : FockOp M) : ev Ψ (X + Y) = ev Ψ X + ev Ψ Y := by
  simp [ev, map_add, inner_add_right]
private lemma ev_sub (Ψ : Fock M) (X Y : FockOp M) : ev Ψ (X - Y) = ev Ψ X - ev Ψ Y := by
  simp [ev, map_sub, inner_sub_right]
private lemma ev_smul (Ψ : Fock M) (c : ℂ) (X : FockOp M) : ev Ψ (c • X) = c * ev Ψ X := by
  simp [ev, map_smul, inner_smul_right]
private lemma ev_sum {ι : Type*} (s : Finset ι) (Ψ : Fock M) (X : ι → FockOp M) :
    ev Ψ (∑ i ∈ s, X i) = ∑ i ∈ s, ev Ψ (X i) := by
  simp [ev, map_sum, inner_sum]
private lemma ev_ite (Ψ : Fock M) (P : Prop) [Decidable P] (X : FockOp M) :
    ev Ψ (if P then X else 0) = if P then ev Ψ X else 0 := by
  split_ifs <;> simp [ev]
private lemma ev_hop (Ψ : Fock M) (i j : Fin M) : ev Ψ (cre i * ann j) = rdm1 Ψ i j := by
  simp only [ev, map_mul]; rfl
private lemma ev_pair (Ψ : Fock M) (a b c d : Fin M) :
    ev Ψ (cre a * cre b * ann d * ann c) = rdm2 Ψ (a, b) (c, d) := by
  simp only [ev, map_mul, rdm2, creOp, annOp]; rfl

private lemma cre_mul_cre_mul_cre (a b c : Fin M) :
    cre a * cre b * cre c = cre c * cre a * cre b := by
  rw [mul_assoc, cre_mul_cre_eq b c, mul_neg, ← mul_assoc, cre_mul_cre_eq a c, neg_mul, neg_neg]

private lemma hop_comm (p q i j : Fin M) :
    cre p * ann q * (cre i * ann j) - cre i * ann j * (cre p * ann q) =
      (if q = i then cre p * ann j else 0) - (if j = p then cre i * ann q else 0) := by
  have h1 : cre p * ann q * (cre i * ann j) = cre p * (ann q * cre i) * ann j := by noncomm_ring
  have h2 : cre i * ann j * (cre p * ann q) = cre i * (ann j * cre p) * ann q := by noncomm_ring
  have h3 : cre p * (cre i * ann q) * ann j = cre i * (cre p * ann j) * ann q := by
    rw [← mul_assoc, cre_mul_cre_eq p i, mul_assoc, mul_assoc, ann_mul_ann_eq q j]
    noncomm_ring
  rw [h1, h2, ann_mul_cre_eq, ann_mul_cre_eq, mul_sub, sub_mul, mul_sub, sub_mul, h3]
  split_ifs <;> noncomm_ring

private lemma twoBody_comm (p q k l x y : Fin M) :
    cre p * cre q * ann l * ann k * (cre x * ann y) -
      cre x * ann y * (cre p * cre q * ann l * ann k) =
      (if k = x then cre p * cre q * ann l * ann y else 0)
      - (if l = x then cre p * cre q * ann k * ann y else 0)
      - (if y = p then cre x * cre q * ann l * ann k else 0)
      + (if y = q then cre x * cre p * ann l * ann k else 0) := by
  have h1 : cre p * cre q * ann l * ann k * (cre x * ann y) =
      cre p * cre q * ann l * (ann k * cre x) * ann y := by noncomm_ring
  have h2 : cre x * ann y * (cre p * cre q * ann l * ann k) =
      cre x * (ann y * cre p) * cre q * ann l * ann k := by noncomm_ring
  rw [h1, h2, ann_mul_cre_eq, ann_mul_cre_eq]
  have h3 : cre p * cre q * ann l * (cre x * ann k) * ann y =
      cre p * cre q * (ann l * cre x) * ann k * ann y := by noncomm_ring
  have h4 : cre x * (cre p * ann y) * cre q * ann l * ann k =
      cre x * cre p * (ann y * cre q) * ann l * ann k := by noncomm_ring
  simp only [mul_sub, sub_mul]
  rw [h3, h4, ann_mul_cre_eq, ann_mul_cre_eq]
  have h5 : cre p * cre q * (cre x * ann l) * ann k * ann y =
      cre x * cre p * (cre q * ann y) * ann l * ann k := by
    have e1 : cre p * cre q * cre x = cre x * cre p * cre q := cre_mul_cre_mul_cre p q x
    have e2 : ann y * ann l * ann k = ann l * ann k * ann y := ann_mul_ann_mul_ann y l k
    calc cre p * cre q * (cre x * ann l) * ann k * ann y
        = (cre p * cre q * cre x) * (ann l * ann k * ann y) := by noncomm_ring
      _ = (cre x * cre p * cre q) * (ann y * ann l * ann k) := by rw [e1, e2]
      _ = _ := by noncomm_ring
  simp only [mul_sub, sub_mul]
  rw [h5]
  split_ifs <;> noncomm_ring


private lemma comm_sum {ι : Type*} (s : Finset ι) (X : ι → FockOp M) (E : FockOp M) :
    (∑ i ∈ s, X i) * E - E * (∑ i ∈ s, X i) = ∑ i ∈ s, (X i * E - E * X i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma comm_smul (c : ℂ) (X E : FockOp M) :
    (c • X) * E - E * (c • X) = c • (X * E - E * X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- BBGKY -/
private lemma ev_ham_comm (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (Ψ : Fock M) (x y : Fin M) :
    ev Ψ (ham h V * (cre x * ann y) - cre x * ann y * ham h V) =
      (∑ p, h p x * rdm1 Ψ p y - ∑ q, h y q * rdm1 Ψ x q) +
      2⁻¹ * ((∑ p, ∑ q, ∑ l, V (p, q) (x, l) * rdm2 Ψ (p, q) (y, l))
        - (∑ p, ∑ q, ∑ k, V (p, q) (k, x) * rdm2 Ψ (p, q) (y, k))
        - (∑ q, ∑ k, ∑ l, V (y, q) (k, l) * rdm2 Ψ (x, q) (k, l))
        + (∑ p, ∑ k, ∑ l, V (p, y) (k, l) * rdm2 Ψ (x, p) (k, l))) := by
  have hsplit : ham h V * (cre x * ann y) - cre x * ann y * ham h V =
      (oneBody h * (cre x * ann y) - cre x * ann y * oneBody h) +
      (twoBody V * (cre x * ann y) - cre x * ann y * twoBody V) := by
    rw [ham]; noncomm_ring
  rw [hsplit, ev_add]
  congr 1
  · rw [oneBody]
    simp only [comm_sum, comm_smul, hop_comm, ev_sum, ev_smul, ev_sub, ev_ite, ev_hop]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun p q => if y = p then h p q * rdm1 Ψ x q else 0)]
    simp [Finset.sum_ite_eq]
  · rw [twoBody, comm_smul, ev_smul]
    congr 1
    simp only [comm_sum, comm_smul, twoBody_comm, ev_sum, ev_smul, ev_sub, ev_add, ev_ite, ev_pair]
    simp only [mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]


end Algebra

section Identity
open Finset

section Sum3
variable {α : Type*} [Fintype α] (f : α → α → α → ℂ)
private lemma s3_0 : ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ b, ∑ c, f a b c := rfl
private lemma s3_1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
private lemma s3_2 : ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
private lemma s3_3 : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [s3_1]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
private lemma s3_4 : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [s3_2, Finset.sum_comm]
private lemma s3_5 : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [s3_3, Finset.sum_comm]
end Sum3

/-- Close `∑∑∑ f = ∑∑∑ g` where `g` is `f` with the summation order permuted and the summand
rearranged by `ring`. -/
local macro "sum3" : tactic => `(tactic| first
  | (refine (s3_0 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_); ring1)
  | (refine (s3_1 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_); ring1)
  | (refine (s3_2 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_); ring1)
  | (refine (s3_3 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_); ring1)
  | (refine (s3_4 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_); ring1)
  | (refine (s3_5 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_); ring1))

private lemma wick_fock_identity (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (γ : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M) :
    -((∑ p, h p x * γ p y - ∑ q, h y q * γ x q) +
      2⁻¹ * ((∑ p, ∑ q, ∑ l, V (p, q) (x, l) * (γ p y * γ q l - γ p l * γ q y))
        - (∑ p, ∑ q, ∑ k, V (p, q) (k, x) * (γ p y * γ q k - γ p k * γ q y))
        - (∑ q, ∑ k, ∑ l, V (y, q) (k, l) * (γ x k * γ q l - γ x l * γ q k))
        + (∑ p, ∑ k, ∑ l, V (p, y) (k, l) * (γ x k * γ p l - γ x l * γ p k)))) =
      (fockMat h V γ * γᵀ - γᵀ * fockMat h V γ) y x := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, fockMat, of_apply, add_mul,
    mul_add, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum]
  have h0 : ∑ x_1, γ x_1 y * h x_1 x = ∑ p, h p x * γ p y :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have R1 : ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_2, y) (i, x_1) * γ x_2 i) * γ x x_1 =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_1, y) (x_2, i) * (γ x i * γ x_1 x_2)) := by sum3
  have R2 : ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (y, x_2) (x_1, i) * γ x_2 i) * γ x x_1 =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (y, x_1) (x_2, i) * (γ x x_2 * γ x_1 i)) := by sum3
  have R3 : ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_2, y) (x_1, i) * γ x_2 i) * γ x x_1 =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_1, y) (x_2, i) * (γ x x_2 * γ x_1 i)) := by sum3
  have R4 : ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (y, x_2) (i, x_1) * γ x_2 i) * γ x x_1 =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (y, x_1) (x_2, i) * (γ x i * γ x_1 x_2)) := by sum3
  have S1 : ∑ x_1, ∑ x_2, ∑ i, γ x_1 y * (2⁻¹ * (V (x_2, x_1) (i, x) * γ x_2 i)) =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_1, x_2) (i, x) * (γ x_1 i * γ x_2 y)) := by sum3
  have S2 : ∑ x_1, ∑ x_2, ∑ i, γ x_1 y * (2⁻¹ * (V (x_1, x_2) (x, i) * γ x_2 i)) =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_1, x_2) (x, i) * (γ x_1 y * γ x_2 i)) := by sum3
  have S3 : ∑ x_1, ∑ x_2, ∑ i, γ x_1 y * (2⁻¹ * (V (x_2, x_1) (x, i) * γ x_2 i)) =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_1, x_2) (x, i) * (γ x_1 i * γ x_2 y)) := by sum3
  have S4 : ∑ x_1, ∑ x_2, ∑ i, γ x_1 y * (2⁻¹ * (V (x_1, x_2) (i, x) * γ x_2 i)) =
      ∑ x_1, ∑ x_2, ∑ i, 2⁻¹ * (V (x_1, x_2) (i, x) * (γ x_1 y * γ x_2 i)) := by sum3
  rw [h0, R1, R2, R3, R4, S1, S2, S3, S4]
  ring
end Identity

/-! ### Determinants: phase, Wick's theorem, adjoints -/

section Determinants

private lemma ev_phase {c : ℂ} (hc : ‖c‖ = 1) (Ψ : Fock M) (X : FockOp M) :
    ev (c • Ψ) X = ev Ψ X := by
  simp only [ev, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj', hc]
  simp

private lemma ev_strV_wick {N : ℕ} {Φ : Fin N → Fin M → ℂ}
    (hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) {n : ℕ} (i j : Fin n → Fin M) :
    ev (WithLp.toLp 2 (strV Φ)) (creStr i * annStr j) =
      (Matrix.of fun a b => orbProj Φ (j b) (i a)).det := by
  rw [ev, inner_toFockCLM, wick_of_proj (orbProj_h1 (Φ := Φ)) (orbProj_h2 hOrth),
    strV_norm hOrth, one_mul]

private lemma rdm1_det {N : ℕ} {Ψ : Fock M} (hΨ : IsSlaterDet N Ψ) :
    ∃ Φ : Fin N → Fin M → ℂ, ∀ a b, rdm1 Ψ a b = orbProj Φ b a := by
  obtain ⟨Φ, hOrth, c, hc, rfl⟩ := hΨ
  refine ⟨Φ, fun a b => ?_⟩
  have h := ev_strV_wick hOrth ![a] ![b]
  simp only [creStr, annStr, mul_one, one_mul, det_unique, of_apply, Fin.default_eq_zero,
    Matrix.cons_val_fin_one] at h
  rw [← ev_hop, ev_phase hc, h]

/-- **Wick's theorem for a determinant**: `D_{ij,kl} = γ_ik γ_jl − γ_il γ_jk`. -/
private lemma rdm2_det {N : ℕ} {Ψ : Fock M} (hΨ : IsSlaterDet N Ψ) (i j k l : Fin M) :
    rdm2 Ψ (i, j) (k, l) = rdm1 Ψ i k * rdm1 Ψ j l - rdm1 Ψ i l * rdm1 Ψ j k := by
  obtain ⟨Φ, hOrth, c, hc, rfl⟩ := hΨ
  have h1 : ∀ a b, rdm1 (c • WithLp.toLp 2 (strV Φ)) a b = orbProj Φ b a := fun a b => by
    have h := ev_strV_wick hOrth ![a] ![b]
    simp only [creStr, annStr, mul_one, one_mul, det_unique, of_apply, Fin.default_eq_zero,
      Matrix.cons_val_fin_one] at h
    rw [← ev_hop, ev_phase hc, h]
  have h := ev_strV_wick hOrth ![i, j] ![k, l]
  rw [det_fin_two] at h
  simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h1, h1, h1, h1, ← ev_pair, ev_phase hc, ← h]
  simp only [creStr, annStr, Fin.tail, mul_one, one_mul, mul_assoc]
  rfl

private lemma inner_toFockCLM_left (A : FockOp M) (u w : Fock M) :
    ⟪toFockCLM A u, w⟫_ℂ = ⟪u, toFockCLM Aᴴ w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_conjTranspose]

private lemma hamLin_isSymmetric {h : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hH : (ham h V).IsHermitian) :
    (hamLin h V).IsSymmetric := fun x y => by
  rw [hamLin, ContinuousLinearMap.coe_coe, inner_toFockCLM_left, hH.eq]

/-- On a determinant the energy is the Hartree–Fock functional of its density matrix. -/
private lemma energy_det (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    {N : ℕ} {Ψ : Fock M} (hΨ : IsSlaterDet N Ψ) :
    (⟪Ψ, hamLin h V Ψ⟫_ℂ).re = hfEnergy h V (rdm1 Ψ) := by
  rw [hamLin, ContinuousLinearMap.coe_coe, energy_eq_rdm, hfEnergy, pairForm]
  simp only [rdm2_det hΨ]

end Determinants

/-! ### Calculus helpers -/

section Calculus

/-- A function with zero derivative within `[a, b]` is constant on `[a, b]`. -/
private lemma const_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : E)) (C := 0) hf
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- `Σ_ab A_ab B_ba = tr (A B)`. -/
private lemma sum_mul_transpose_eq_trace (A B : Matrix (Fin M) (Fin M) ℂ) :
    ∑ a, ∑ b, A a b * B b a = (A * B).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

end Calculus

/-! ### The tangent space: Leibniz rule for creation strings -/

section Tangent

private lemma oneBody_mul_creV (X : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    oneBody X * creV φ = creV (X *ᵥ φ) + creV φ * oneBody X := by
  have h : ∀ i j m, (X i j • (cre i * ann j)) * (φ m • cre m) =
      (X i j * φ m) • (if j = m then cre i else 0) + (φ m • cre m) * (X i j • (cre i * ann j)) := by
    intro i j m
    rw [smul_mul_smul_comm, smul_mul_smul_comm, cre_ann_mul_cre, smul_add, mul_comm (φ m)]
  have e1 : oneBody X * creV φ =
      ∑ i, ∑ j, ∑ m, (X i j • (cre i * ann j)) * (φ m • cre m) := by
    simp only [oneBody, creV, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 : creV φ * oneBody X =
      ∑ i, ∑ j, ∑ m, (φ m • cre m) * (X i j • (cre i * ann j)) := by
    simp only [oneBody, creV, Finset.sum_mul, Finset.mul_sum]
  have e3 : creV (X *ᵥ φ) = ∑ i, ∑ j, ∑ m, (X i j * φ m) • (if j = m then cre i else 0) := by
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, creV, mulVec,
      dotProduct, Finset.sum_smul]
  rw [e1, e2, e3]
  simp only [h, Finset.sum_add_distrib]

private lemma oneBody_mulVec_strV (X : Matrix (Fin M) (Fin M) ℂ) :
    ∀ {N : ℕ} (Φ : Fin N → Fin M → ℂ),
      oneBody X *ᵥ strV Φ = ∑ k, strV (Function.update Φ k (X *ᵥ Φ k)) := by
  intro N
  induction N with
  | zero =>
    intro Φ
    simp only [strV_zero, Finset.univ_eq_empty, Finset.sum_empty, oneBody, sum_mulVec,
      smul_mulVec, ← mulVec_mulVec, ann_mulVec_vac, mulVec_zero, smul_zero, Finset.sum_const_zero]
  | succ N ih =>
    intro Φ
    rw [strV_succ, mulVec_mulVec, oneBody_mul_creV, add_mulVec, ← mulVec_mulVec, ih,
      Fin.sum_univ_succ, mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [strV_succ (Function.update Φ k.succ _), Fin.tail_update_succ,
      Function.update_of_ne (Fin.succ_ne_zero k).symm]
    rfl

private lemma numTot_eq_oneBody : (numTot : FockOp M) = oneBody 1 := by
  simp [numTot, num, oneBody, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]

/-- A one-body operator applied to `Ψ` lies in the span of the excitations `c_i† c_j Ψ`. -/
private lemma oneBody_mem_slaterTangent (X : Matrix (Fin M) (Fin M) ℂ) (Ψ : Fock M) :
    toFockCLM (oneBody X) Ψ ∈ slaterTangent Ψ := by
  simp only [oneBody, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(i, j), ?_⟩
  simp only [creOp, annOp, map_mul]
  rfl

private lemma toFockCLM_smul_toLp (A : FockOp M) (c : ℂ) (v : Finset (Fin M) → ℂ) :
    toFockCLM A (c • WithLp.toLp 2 v) = c • WithLp.toLp 2 (A *ᵥ v) := by
  rw [map_smul, toEuclideanCLM_toLp]

/-- The derivative of a creation string along differentiable orbitals, as a Fock vector. -/
private lemma hasDerivAt_toLp_strV {N : ℕ} {Φ : ℝ → Fin N → Fin M → ℂ} {Φ' : Fin N → Fin M → ℂ}
    {t₀ : ℝ}
    (hΦ : ∀ k j, HasDerivAt (fun t => Φ t k j) (Φ' k j) t₀) :
    HasDerivAt (fun t => WithLp.toLp 2 (strV (Φ t)))
      (WithLp.toLp 2 (∑ k, strV (Function.update (Φ t₀) k (Φ' k)))) t₀ := by
  have hpi : HasDerivAt (fun t => strV (Φ t)) (∑ k, strV (Function.update (Φ t₀) k (Φ' k))) t₀ :=
    hasDerivAt_pi.2 fun x => by simpa [Finset.sum_apply] using hasDerivAt_strV hΦ x
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Finset (Fin M) => ℂ)).symm :
    (Finset (Fin M) → ℂ) →L[ℝ] Fock M).hasFDerivAt.comp_hasDerivAt t₀ hpi

end Tangent

/-- **QD-06.1 (velocities of determinant curves are tangent).** Let `t ↦ c(t)` and the orbitals
`t ↦ φ_k(t)` be differentiable at `t₀`, with `φ_k(t₀)` orthonormal, `c(t₀) ≠ 0` and `N ≥ 1`. If
the curve of determinants `c(t) · c†(φ₀(t)) ⋯ c†(φ_{N-1}(t))|vac⟩` has velocity `v` at `t₀`, then
`v` lies in the span of the one-body excitations of the determinant at `t₀`. -/
theorem velocity_mem_slaterTangent {N : ℕ} (hN : 0 < N) {Φ : ℝ → Fin N → Fin M → ℂ}
    {Φ' : Fin N → Fin M → ℂ} {c : ℝ → ℂ} {c' : ℂ} {t₀ : ℝ}
    (hΦ : ∀ k j, HasDerivAt (fun t => Φ t k j) (Φ' k j) t₀) (hc : HasDerivAt c c' t₀)
    (hc0 : c t₀ ≠ 0) (hOrth : ∀ a b, star (Φ t₀ a) ⬝ᵥ Φ t₀ b = if a = b then 1 else 0) {v : Fock M}
    (hv : HasDerivAt (fun t => c t • WithLp.toLp 2 (strV (Φ t))) v t₀) :
    v ∈ slaterTangent (c t₀ • WithLp.toLp 2 (strV (Φ t₀))) := by
  set X : Matrix (Fin M) (Fin M) ℂ := ∑ k, vecMulVec (Φ' k) (star (Φ t₀ k)) with hX
  have hXΦ : ∀ m, X *ᵥ Φ t₀ m = Φ' m := by
    intro m
    simp only [hX, Matrix.sum_mulVec, vecMulVec_mulVec, hOrth, op_smul_eq_smul, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : ∑ k, strV (Function.update (Φ t₀) k (Φ' k)) = oneBody X *ᵥ strV (Φ t₀) := by
    rw [oneBody_mulVec_strV]
    simp only [hXΦ]
  have hmine := hc.smul (hasDerivAt_toLp_strV hΦ)
  rw [hv.unique hmine, hsum]
  set Ψ := c t₀ • WithLp.toLp 2 (strV (Φ t₀))
  refine Submodule.add_mem _ ?_ ?_
  · rw [← toFockCLM_smul_toLp]
    exact oneBody_mem_slaterTangent X Ψ
  · have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : WithLp.toLp 2 (strV (Φ t₀)) =
        ((N : ℂ)⁻¹ * (c t₀)⁻¹) • toFockCLM (oneBody 1) Ψ := by
      rw [toFockCLM_smul_toLp, ← numTot_eq_oneBody, numTot_mulVec_strV, smul_smul]
      rw [show ((N : ℂ)⁻¹ * (c t₀)⁻¹ * c t₀) • WithLp.toLp 2 ((N : ℂ) • strV (Φ t₀)) =
        ((N : ℂ)⁻¹ * (c t₀)⁻¹ * c t₀ * N) • WithLp.toLp 2 (strV (Φ t₀)) by
          rw [WithLp.toLp_smul, smul_smul]]
      rw [show (N : ℂ)⁻¹ * (c t₀)⁻¹ * c t₀ * N = 1 by field_simp, one_smul]
    rw [h1, smul_smul]
    exact Submodule.smul_mem _ _ (oneBody_mem_slaterTangent 1 Ψ)

/-- **QD-06.2 (every tangent vector is a velocity).** For any orbitals `φ_k` and any `c`, every
`w` in the span of the one-body excitations of `Ψ = c · c†(φ₀) ⋯ c†(φ_{N-1})|vac⟩` is the
velocity at `t = 0` of a curve of determinants `c · c†(φ₀(t)) ⋯ c†(φ_{N-1}(t))|vac⟩` with
differentiable orbitals and `φ_k(0) = φ_k`. -/
theorem exists_curve_of_mem_slaterTangent {N : ℕ} (Φ₀ : Fin N → Fin M → ℂ) (c : ℂ) {w : Fock M}
    (hw : w ∈ slaterTangent (c • WithLp.toLp 2 (strV Φ₀))) :
    ∃ Φ : ℝ → Fin N → Fin M → ℂ, Φ 0 = Φ₀ ∧ (∀ k j, Differentiable ℝ fun t => Φ t k j) ∧
      HasDerivAt (fun t => c • WithLp.toLp 2 (strV (Φ t))) w 0 := by
  set Ψ := c • WithLp.toLp 2 (strV Φ₀)
  obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  set X : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j => coef (i, j)
  have hwX : w = toFockCLM (oneBody X) Ψ := by
    rw [← hcoef, Fintype.sum_prod_type]
    simp only [X, oneBody, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [creOp, annOp, map_mul]
    rfl
  refine ⟨fun t k => Φ₀ k + (t : ℂ) • (X *ᵥ Φ₀ k), by simp, ?_, ?_⟩
  · intro k j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · have hΦ : ∀ k j, HasDerivAt (fun t : ℝ => (Φ₀ k + (t : ℂ) • (X *ᵥ Φ₀ k)) j)
        ((X *ᵥ Φ₀ k) j) 0 := by
      intro k j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((X *ᵥ Φ₀ k) j)).const_add
        (Φ₀ k j)
    have h := (hasDerivAt_toLp_strV hΦ).const_smul c
    convert h using 1
    rw [hwX]
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    rw [← oneBody_mulVec_strV, toFockCLM_smul_toLp]

/-- **QD-06.3 (Dirac–Frenkel reproduces the exact density-matrix velocity).** Let `T` be a complex
subspace containing every one-body excitation `c_i† c_j Ψ`. If `v ∈ T` satisfies the Dirac–Frenkel
condition at `Ψ` (so `v = −i P_T H Ψ`, QD-04.1), then `v` and the exact velocity `−i H Ψ` move the
density matrix in the same way. -/
theorem rdm1Velocity_diracFrenkel (T : Submodule ℂ (Fock M)) (H : Fock M →ₗ[ℂ] Fock M)
    {Ψ v : Fock M} (hT : ∀ i j, creOp i (annOp j Ψ) ∈ T) (hv : v ∈ T)
    (hDF : DiracFrenkel (T.restrictScalars ℝ) H Ψ v) :
    rdm1Velocity Ψ v = rdm1Velocity Ψ (-(Complex.I • H Ψ)) := by
  have hv' := (diracFrenkel_iff_eq_projection T H Ψ v).1 ⟨hv, hDF⟩
  have hP : ∀ x y : Fock M, y ∈ T → ⟪T.starProjection x, y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y hy => by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hy]
  have hP' : ∀ x y : Fock M, y ∈ T → ⟪y, T.starProjection x⟫_ℂ = ⟪y, x⟫_ℂ := fun x y hy => by
    rw [← inner_conj_symm, hP x y hy, inner_conj_symm]
  ext i j
  have key : ∀ u : Fock M, ⟪Ψ, creOp i (annOp j u)⟫_ℂ = ⟪creOp j (annOp i Ψ), u⟫_ℂ := fun u => by
    rw [inner_creOp, inner_annOp]
  simp only [rdm1Velocity, of_apply, key]
  rw [hv', inner_neg_left, inner_neg_left, inner_smul_left, inner_smul_left, hP _ _ (hT i j),
    inner_neg_right, inner_neg_right, inner_smul_right, inner_smul_right, hP' _ _ (hT j i)]

/-- **QD-06.4 (BBGKY at a determinant).** For a Hermitian Hamiltonian `ham h V` and an `N`-electron
determinant `Ψ` with density matrix `γ`, the exact Schrödinger velocity `−i H Ψ` moves `P = γᵀ` by
`Ṗ = −i (F(γ) P − P F(γ))`. -/
theorem exact_rdm1Velocity_slater {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hH : (ham h V).IsHermitian) {Ψ : Fock M}
    (hΨ : IsSlaterDet N Ψ) :
    (rdm1Velocity Ψ (-(Complex.I • hamLin h V Ψ)))ᵀ =
      -(Complex.I • (fockMat h V (rdm1 Ψ) * (rdm1 Ψ)ᵀ - (rdm1 Ψ)ᵀ * fockMat h V (rdm1 Ψ))) := by
  ext i j
  have hE : ∀ u : Fock M, creOp j (annOp i u) = toFockCLM (cre j * ann i) u := fun u => by
    rw [map_mul]; rfl
  have h1 : ⟪-(Complex.I • hamLin h V Ψ), creOp j (annOp i Ψ)⟫_ℂ =
      Complex.I * ev Ψ (ham h V * (cre j * ann i)) := by
    rw [inner_neg_left, inner_smul_left, hE, hamLin, ContinuousLinearMap.coe_coe,
      inner_toFockCLM_left, hH.eq]
    simp [ev, map_mul]
  have h2 : ⟪Ψ, creOp j (annOp i (-(Complex.I • hamLin h V Ψ)))⟫_ℂ =
      -(Complex.I * ev Ψ (cre j * ann i * ham h V)) := by
    rw [hE, map_neg, map_smul, inner_neg_right, inner_smul_right, hamLin,
      ContinuousLinearMap.coe_coe]
    simp [ev, map_mul]
  simp only [transpose_apply, rdm1Velocity, of_apply]
  rw [h1, h2, ← sub_eq_add_neg, ← mul_sub, ← ev_sub, ev_ham_comm]
  simp only [rdm2_det hΨ]
  have hid := wick_fock_identity h V (rdm1 Ψ) j i
  rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (-Complex.I) * hid

/-- **QD-06.5 (TDHF from Dirac–Frenkel).** For a Hermitian Hamiltonian `ham h V`, let `Ψ` be a
Dirac–Frenkel solution on `[a, b]` with tangent spaces `slaterTangent` that is an `N`-electron
determinant at every time. Then its density matrix `γ(t)` solves the TDHF equation
`i Ṗ = [F(γ), P]`, `P = γᵀ`, on `[a, b]`. -/
theorem tdhf_of_diracFrenkel {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hH : (ham h V).IsHermitian) {a b : ℝ}
    {Ψ Ψ' : ℝ → Fock M} (hsol : IsDiracFrenkelSolution slaterTangent (hamLin h V) a b Ψ Ψ')
    (hdet : ∀ t ∈ Icc a b, IsSlaterDet N (Ψ t)) :
    IsTDHFSolution h V a b (fun t => rdm1 (Ψ t)) := by
  intro t ht i j
  obtain ⟨hd, hm, hDF⟩ := hsol t ht
  set E : Fock M →L[ℂ] Fock M := creOp j * annOp i
  have hEd : HasDerivWithinAt (fun s => E (Ψ s)) (E (Ψ' t)) (Icc a b) t :=
    (E.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hder := hd.inner ℂ hEd
  have hT : ∀ i j, creOp i (annOp j (Ψ t)) ∈ slaterTangent (Ψ t) := fun i j =>
    Submodule.subset_span ⟨(i, j), rfl⟩
  have hvel := congrFun (congrFun (rdm1Velocity_diracFrenkel _ _ hT hm hDF) j) i
  have hex := congrFun (congrFun (exact_rdm1Velocity_slater h V hH (hdet t ht)) i) j
  simp only [transpose_apply] at hex
  refine hder.congr_deriv ?_
  rw [← hex, ← hvel]
  simp only [rdm1Velocity, of_apply, E]
  rw [add_comm]
  rfl

/-- **QD-06.6 (conservation along Dirac–Frenkel TDHF).** Under the hypotheses of QD-06.5, for
every `t ∈ [a, b]` the Hartree–Fock energy is conserved, `E_HF(γ(t)) = E_HF(γ(a))`, and `γ(t)` is
a Hermitian idempotent of rank `N`. -/
theorem diracFrenkel_slater_conserved {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hH : (ham h V).IsHermitian) {a b : ℝ}
    {Ψ Ψ' : ℝ → Fock M} (hsol : IsDiracFrenkelSolution slaterTangent (hamLin h V) a b Ψ Ψ')
    (hdet : ∀ t ∈ Icc a b, IsSlaterDet N (Ψ t)) :
    ∀ t ∈ Icc a b, hfEnergy h V (rdm1 (Ψ t)) = hfEnergy h V (rdm1 (Ψ a)) ∧
      (rdm1 (Ψ t))ᴴ = rdm1 (Ψ t) ∧ rdm1 (Ψ t) * rdm1 (Ψ t) = rdm1 (Ψ t) ∧
      (rdm1 (Ψ t)).rank = N := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hE := energy_conserved slaterTangent (hamLin_isSymmetric hH) hsol t ht
  obtain ⟨Φ, hOrth, c, hc, hΨt⟩ := hdet t ht
  obtain ⟨-, -, hIdem, hRank⟩ := Coelestis.ManyBody.rdm1_idempotent_of_slater Φ hOrth c hc hΨt
  refine ⟨?_, rdm1_isHermitian _, hIdem, hRank⟩
  rw [← energy_det h V (hdet t ht), ← energy_det h V (hdet a ha), hE]

/-- **QD-06.7 (tangent space of the projector manifold).** For an idempotent matrix `P`, a matrix
`δ` satisfies `P δ + δ P = δ` (the linearization of `P² = P`) iff `δ = X P − P X` for some `X`. -/
theorem projector_tangent_iff {P δ : Matrix (Fin M) (Fin M) ℂ} (hP : P * P = P) :
    P * δ + δ * P = δ ↔ ∃ X : Matrix (Fin M) (Fin M) ℂ, δ = X * P - P * X := by
  constructor
  · intro h
    have h0 : P * δ * P = 0 := by
      have h1 := congrArg (P * ·) h
      simp only [mul_add, ← mul_assoc, hP] at h1
      exact (add_eq_left).1 h1
    refine ⟨δ * P - P * δ, ?_⟩
    have e : (δ * P - P * δ) * P - P * (δ * P - P * δ) =
        δ * (P * P) - P * δ * P - P * δ * P + (P * P) * δ := by noncomm_ring
    rw [e, hP, h0, sub_zero, sub_zero, add_comm]
    exact h.symm
  · rintro ⟨X, rfl⟩
    have e : P * (X * P - P * X) + (X * P - P * X) * P =
        P * X * P - (P * P) * X + X * (P * P) - P * X * P := by noncomm_ring
    rw [e, hP]
    abel

/-- **QD-06.8 (Hermitian tangent vectors).** For a Hermitian idempotent `P` and a Hermitian `δ` with
`P δ + δ P = δ`, there is an anti-Hermitian `X` (`Xᴴ = −X`) with `δ = X P − P X`. -/
theorem projector_tangent_hermitian {P δ : Matrix (Fin M) (Fin M) ℂ} (hP : P * P = P)
    (hPH : Pᴴ = P) (hδ : δᴴ = δ) (htan : P * δ + δ * P = δ) :
    ∃ X : Matrix (Fin M) (Fin M) ℂ, Xᴴ = -X ∧ δ = X * P - P * X := by
  obtain ⟨X, hX⟩ := (projector_tangent_iff hP).1 htan
  refine ⟨δ * P - P * δ, ?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hPH, hδ, neg_sub]
  · have h0 : P * δ * P = 0 := by
      have h1 := congrArg (P * ·) htan
      simp only [mul_add, ← mul_assoc, hP] at h1
      exact (add_eq_left).1 h1
    have e : (δ * P - P * δ) * P - P * (δ * P - P * δ) =
        δ * (P * P) - P * δ * P - P * δ * P + (P * P) * δ := by noncomm_ring
    rw [e, hP, h0, sub_zero, sub_zero, add_comm]
    exact htan.symm

/-- **QD-06.9 (conservation laws of the TDHF equation).** Every solution `γ` of the TDHF matrix
equation on `[a, b]` conserves the Hartree–Fock energy and the trace (electron number):
`E_HF(γ(t)) = E_HF(γ(a))` and `tr γ(t) = tr γ(a)`. No Hermiticity is assumed. -/
theorem tdhf_conserved (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) {a b : ℝ} {γ : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hsol : IsTDHFSolution h V a b γ) :
    ∀ t ∈ Icc a b, hfEnergy h V (γ t) = hfEnergy h V (γ a) ∧ (γ t).trace = (γ a).trace := by
  -- entrywise derivative of `γ`
  set γ' : ℝ → Matrix (Fin M) (Fin M) ℂ := fun t =>
    (-(Complex.I • (fockMat h V (γ t) * (γ t)ᵀ - (γ t)ᵀ * fockMat h V (γ t))))ᵀ with hγ'
  have hγ : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => γ s i j) (γ' t i j) (Icc a b) t :=
    fun t ht i j => hsol t ht j i
  -- the velocity is traceless and orthogonal to the Fock matrix
  have hF : ∀ t, ∑ i, ∑ j, fockMat h V (γ t) i j * γ' t i j = 0 := by
    intro t
    simp only [hγ', transpose_apply]
    rw [sum_mul_transpose_eq_trace, Matrix.mul_neg, Matrix.mul_smul, trace_neg, trace_smul,
      Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm (fockMat h V (γ t) * (γ t)ᵀ), Matrix.mul_assoc]
    simp
  have htr : ∀ t, (γ' t).trace = 0 := by
    intro t
    rw [hγ', trace_transpose, trace_neg, trace_smul, trace_sub, trace_mul_comm]
    simp
  -- the complex energy `Σ h γ + pairForm γ γ` has zero derivative
  have hg : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun s => ∑ i, ∑ j, h i j * γ s i j + pairForm V (γ s) (γ s)) 0 (Icc a b) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => ∑ i, ∑ j, h i j * γ s i j)
        (∑ i, ∑ j, h i j * γ' t i j) (Icc a b) t :=
      HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        (hγ t ht i j).const_mul (h i j)
    have h2 : HasDerivWithinAt (fun s => pairForm V (γ s) (γ s))
        (2⁻¹ * ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) *
          ((γ' t i k * γ t j l + γ t i k * γ' t j l) -
            (γ' t i l * γ t j k + γ t i l * γ' t j k))) (Icc a b) t := by
      simp only [pairForm]
      refine HasDerivWithinAt.const_mul _ ?_
      refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        HasDerivWithinAt.fun_sum fun k _ => HasDerivWithinAt.fun_sum fun l _ => ?_
      exact (((hγ t ht i k).mul (hγ t ht j l)).sub ((hγ t ht i l).mul (hγ t ht j k))).const_mul _
    have h12 := h1.add h2
    refine h12.congr_deriv ?_
    rw [← hF t, ← linear_eq_fockMat, pairForm, pairForm, add_assoc, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have htrd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (γ s).trace) 0 (Icc a b) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s => ∑ i, γ s i i) (∑ i, γ' t i i) (Icc a b) t :=
      HasDerivWithinAt.fun_sum fun i _ => hγ t ht i i
    rw [← htr t]
    exact h1
  intro t ht
  refine ⟨?_, const_of_deriv_zero htrd t ht⟩
  have := const_of_deriv_zero hg t ht
  simp only [hfEnergy]
  rw [this]

end Coelestis.QuantumDynamics
