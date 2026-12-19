import Coelestis.NuclearPhysics.Isospin
import QM.ManyBody.OneBody
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-!
# NP-19 · Fermi and Gamow–Teller (Ikeda) sum rules (proof)

Proofs of the statements in `CoelestisStatements/NuclearPhysics/IkedaSumRule.lean`, under the same
names. Catalogue id NP-19.

**Proof sketch.**
1. *Strength.* Parseval for the orthonormal basis gives `Σ_f |⟨f|O ψ⟩|² = ‖O ψ‖²`, and the adjoint
   identity gives `‖O ψ‖² = Re ⟨ψ, O† O ψ⟩`; the matrix–operator map `toFockCLM` is a
   star-algebra equivalence, so `toFockCLM (Oᴴ * O) = (toFockCLM O)† (toFockCLM O)`.
2. *One-body commutator.* From the CAR, `c_b c_c† = δ_bc − c_c† c_b`, `c_a† c_c† = −c_c† c_a†` and
   `c_b c_d = −c_d c_b` give `[c_a† c_b, c_c† c_d] = δ_bc c_a† c_d − δ_da c_c† c_b`; summing with
   the coefficients `m_ab n_cd` gives `[A(m), A(n)] = A([m, n])`.
3. *Isospin algebra.* With the single-particle operators `1 ⊗ s ⊗ t`, the Kronecker product rule
   `(1 ⊗ s ⊗ t)(1 ⊗ s' ⊗ t') = 1 ⊗ ss' ⊗ tt'`, `t₋ t₊ − t₊ t₋ = P_n − P_p` and `σ_μ² = 1` give
   `[T₋, T₊] = N̂ − Ẑ` and `Σ_μ [G₋^μ, G₊^μ] = 3 (N̂ − Ẑ)`. Also `T₊† = T₋` and `(G₊^μ)† = G₋^μ`.
4. *Sum rules.* `S(β⁻) − S(β⁺) = Re ⟨ψ, (T₊† T₊ − T₋† T₋) ψ⟩ = Re ⟨ψ, [T₋, T₊] ψ⟩
   = Re ⟨ψ, (N̂ − Ẑ) ψ⟩ = (N − Z) ‖ψ‖² = N − Z`, and the same with the factor `3` for Gamow–Teller.
-/

namespace Coelestis.NuclearPhysics

open Matrix Complex QM.ManyBody
open scoped Kronecker InnerProductSpace

/-- Single-particle labels of a nucleon: orbital `k : Fin K`, spin `s : Fin 2` (`0` = up) and
isospin `τ : Fin 2` (`0` = proton, `1` = neutron, as `protonState`, `neutronState` of NP-03). -/
abbrev NucleonLabel (K : ℕ) := Fin K × Fin 2 × Fin 2

/-- The single-nucleon isospin raising operator `t₊ = T₁ + i T₂ = |p⟩⟨n|`. In the NP-03 convention
(proton `T₃ = +½`) it turns a neutron into a proton: it is the `β⁻` operator. -/
noncomputable def isospinRaise : Matrix (Fin 2) (Fin 2) ℂ := isospinOp 0 + I • isospinOp 1

/-- The single-nucleon isospin lowering operator `t₋ = T₁ − i T₂ = |n⟩⟨p|`, turning a proton into
a neutron: the `β⁺` operator. -/
noncomputable def isospinLower : Matrix (Fin 2) (Fin 2) ℂ := isospinOp 0 - I • isospinOp 1

/-- The projector `|p⟩⟨p|` onto the proton isospin state. -/
def protonProjector : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- The projector `|n⟩⟨n|` onto the neutron isospin state. -/
def neutronProjector : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- The second-quantized one-body operator `Σ_{ab} (1 ⊗ s ⊗ t)_{e a, e b} c_a† c_b` on the
fermionic Fock space of `M` modes, where the modes are labelled by `e : Fin M ≃ NucleonLabel K`
and the single-particle operator is the identity on orbitals, `s` on spin and `t` on isospin. -/
noncomputable def nucleonOneBody {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t : Matrix (Fin 2) (Fin 2) ℂ) : FockOp M :=
  oneBody (((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (s ⊗ₖ t)).submatrix e e)

/-- The Fermi operator `T₊ = Σ_{nucleons} t₊ = Σ_{k,s} c_{k s p}† c_{k s n}` (`β⁻`, n → p). -/
noncomputable def fermiRaise {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 isospinRaise

/-- The Fermi operator `T₋ = Σ_{nucleons} t₋ = Σ_{k,s} c_{k s n}† c_{k s p}` (`β⁺`, p → n). -/
noncomputable def fermiLower {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 isospinLower

/-- The Gamow–Teller operator component `G₊^μ = Σ_{nucleons} σ_μ t₊` (`β⁻`). -/
noncomputable def gamowTellerRaise {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (μ : Fin 3) :
    FockOp M :=
  nucleonOneBody e (pauli μ) isospinRaise

/-- The Gamow–Teller operator component `G₋^μ = Σ_{nucleons} σ_μ t₋` (`β⁺`). -/
noncomputable def gamowTellerLower {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (μ : Fin 3) :
    FockOp M :=
  nucleonOneBody e (pauli μ) isospinLower

/-- The neutron number operator `N̂ = Σ_{k,s} c_{k s n}† c_{k s n}`. -/
noncomputable def neutronNumber {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 neutronProjector

/-- The proton number operator `Ẑ = Σ_{k,s} c_{k s p}† c_{k s p}`. -/
noncomputable def protonNumber {K M : ℕ} (e : Fin M ≃ NucleonLabel K) : FockOp M :=
  nucleonOneBody e 1 protonProjector

/-- The total transition strength `S(O; ψ) = Σ_f |⟨f | O ψ⟩|²` of the operator `O` from the state
`ψ`, summed over the final states `f` of an orthonormal basis `b` of the Fock space. -/
noncomputable def transitionStrength {M : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (O : FockOp M) (ψ : Fock M) : ℝ :=
  ∑ f, ‖⟪b f, toFockCLM O ψ⟫_ℂ‖ ^ 2

/-- **Convention.** `t₊ = |p⟩⟨n|` and `t₋ = |n⟩⟨p|` (proton index `0`, neutron index `1`). -/
theorem isospinRaise_lower_eq :
    isospinRaise = !![0, 1; 0, 0] ∧ isospinLower = !![0, 0; 1, 0] := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [isospinRaise, isospinLower, isospinOp, pauli] <;> ring_nf <;> simp [I_sq] <;> norm_num

/-- **Total strength as an expectation value.** For every orthonormal basis `b` of final states,
`Σ_f |⟨f | O ψ⟩|² = Re ⟨ψ, O† O ψ⟩`. -/
theorem transitionStrength_eq {M : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (O : FockOp M) (ψ : Fock M) :
    transitionStrength b O ψ = (⟪ψ, toFockCLM (Oᴴ * O) ψ⟫_ℂ).re := by
  rw [transitionStrength, b.sum_sq_norm_inner_right, map_mul]
  have hstar : toFockCLM Oᴴ = ContinuousLinearMap.adjoint (toFockCLM O) := by
    rw [← Matrix.star_eq_conjTranspose, map_star]; rfl
  rw [hstar]
  change _ = (⟪ψ, ContinuousLinearMap.adjoint (toFockCLM O) (toFockCLM O ψ)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The CAR commutator of two hopping terms:
`[c_a† c_b, c_c† c_d] = δ_bc c_a† c_d − δ_da c_c† c_b`. -/
theorem hop_commutator {M : ℕ} (a b c d : Fin M) :
    cre a * ann b * (cre c * ann d) - cre c * ann d * (cre a * ann b) =
      (if b = c then (1 : ℂ) else 0) • (cre a * ann d) -
        (if d = a then (1 : ℂ) else 0) • (cre c * ann b) := by
  have h1 : ann b * cre c = (if b = c then (1 : FockOp M) else 0) - cre c * ann b :=
    eq_sub_of_add_eq (ann_mul_cre_add b c)
  have h2 : ann d * cre a = (if d = a then (1 : FockOp M) else 0) - cre a * ann d :=
    eq_sub_of_add_eq (ann_mul_cre_add d a)
  have h3 : cre a * cre c = -(cre c * cre a) := cre_mul_cre_eq a c
  have h4 : ann b * ann d = -(ann d * ann b) := ann_mul_ann_eq b d
  have e1 : cre a * ann b * (cre c * ann d) =
      cre a * (if b = c then (1 : FockOp M) else 0) * ann d -
        cre c * cre a * (ann d * ann b) := by
    calc cre a * ann b * (cre c * ann d) = cre a * (ann b * cre c) * ann d := by noncomm_ring
      _ = cre a * (if b = c then (1 : FockOp M) else 0) * ann d -
            cre a * cre c * (ann b * ann d) := by rw [h1]; noncomm_ring
      _ = _ := by rw [h3, h4]; noncomm_ring
  have e2 : cre c * ann d * (cre a * ann b) =
      cre c * (if d = a then (1 : FockOp M) else 0) * ann b -
        cre c * cre a * (ann d * ann b) := by
    calc cre c * ann d * (cre a * ann b) = cre c * (ann d * cre a) * ann b := by noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  rw [e1, e2]
  split_ifs <;> simp only [one_smul, zero_smul, sub_zero, zero_sub, mul_one, mul_zero, zero_mul] <;> abel

/-- `A(m − n) = A(m) − A(n)` for one-body operators. -/
theorem oneBody_sub {M : ℕ} (m n : Matrix (Fin M) (Fin M) ℂ) :
    oneBody (m - n) = oneBody m - oneBody n := by
  simp only [oneBody, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Expansion of a product of two one-body operators into hopping products. -/
theorem oneBody_mul_oneBody {M : ℕ} (m n : Matrix (Fin M) (Fin M) ℂ) :
    oneBody m * oneBody n =
      ∑ a, ∑ b, ∑ c, ∑ d, (m a b * n c d) • (cre a * ann b * (cre c * ann d)) := by
  rw [oneBody, oneBody, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_mul_smul_comm]

/-- **One-body commutator from the CAR.** `[A(m), A(n)] = A([m, n])` for the second-quantized
one-body operators `A(m) = Σ_{ab} m_ab c_a† c_b`. -/
theorem oneBody_commutator {M : ℕ} (m n : Matrix (Fin M) (Fin M) ℂ) :
    oneBody m * oneBody n - oneBody n * oneBody m = oneBody (m * n - n * m) := by
  have hswap : oneBody n * oneBody m =
      ∑ a, ∑ b, ∑ c, ∑ d, (m a b * n c d) • (cre c * ann d * (cre a * ann b)) := by
    rw [oneBody_mul_oneBody]
    calc (∑ c, ∑ d, ∑ a, ∑ b, (n c d * m a b) • (cre c * ann d * (cre a * ann b)))
        = ∑ c, ∑ a, ∑ d, ∑ b, (n c d * m a b) • (cre c * ann d * (cre a * ann b)) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ d, (n c d * m a b) • (cre c * ann d * (cre a * ann b)) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ d, (n c d * m a b) • (cre c * ann d * (cre a * ann b)) :=
          Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ d, (n c d * m a b) • (cre c * ann d * (cre a * ann b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by simp only [mul_comm (n _ _)]
  have hterm : ∀ a b c d : Fin M,
      (m a b * n c d) • (cre a * ann b * (cre c * ann d)) -
        (m a b * n c d) • (cre c * ann d * (cre a * ann b)) =
      (if b = c then m a b * n c d else 0) • (cre a * ann d) -
        (if d = a then m a b * n c d else 0) • (cre c * ann b) := by
    intro a b c d
    rw [← smul_sub, hop_commutator, smul_sub, smul_smul, smul_smul, mul_ite, mul_ite,
      mul_one, mul_zero]
  rw [oneBody_mul_oneBody, hswap, oneBody_sub]
  simp only [← Finset.sum_sub_distrib, hterm]
  simp only [Finset.sum_sub_distrib]
  congr 1
  · -- the `δ_bc` terms give `A(m n)`
    have hc : ∀ a b : Fin M, (∑ c, ∑ d, (if b = c then m a b * n c d else 0) • (cre a * ann d)) =
        ∑ d, (m a b * n b d) • (cre a * ann d) := by
      intro a b
      rw [Finset.sum_eq_single b]
      · simp only [ite_true]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    simp only [hc, oneBody, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · -- the `δ_da` terms give `A(n m)`
    have hd : ∀ a b c : Fin M, (∑ d, (if d = a then m a b * n c d else 0) • (cre c * ann b)) =
        (n c a * m a b) • (cre c * ann b) := by
      intro a b c
      rw [Finset.sum_eq_single a]
      · simp only [ite_true, mul_comm]
      · intro d _ hd; simp [hd]
      · simp
    simp only [hd, oneBody, Matrix.mul_apply, Finset.sum_smul]
    calc (∑ a, ∑ b, ∑ c, (n c a * m a b) • (cre c * ann b))
        = ∑ a, ∑ c, ∑ b, (n c a * m a b) • (cre c * ann b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, (n c a * m a b) • (cre c * ann b) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- `A(m)ᴴ = A(mᴴ)`: the adjoint of a one-body operator. -/
theorem conjTranspose_oneBody' {M : ℕ} (m : Matrix (Fin M) (Fin M) ℂ) :
    (oneBody m)ᴴ = oneBody mᴴ := by
  simp only [oneBody, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, ann,
    conjTranspose_conjTranspose, conjTranspose_apply]
  rw [Finset.sum_comm]

/-- Linearity of `nucleonOneBody` in the isospin factor. -/
theorem nucleonOneBody_sub_right {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t t' : Matrix (Fin 2) (Fin 2) ℂ) :
    nucleonOneBody e s (t - t') = nucleonOneBody e s t - nucleonOneBody e s t' := by
  rw [nucleonOneBody, nucleonOneBody, nucleonOneBody, ← oneBody_sub]
  congr 1
  ext i j
  simp [kroneckerMap_apply, mul_sub]

/-- Commutator of two operators of the form `Σ 1 ⊗ s ⊗ t`:
`[A(1 ⊗ s ⊗ t), A(1 ⊗ s' ⊗ t')] = A(1 ⊗ ss' ⊗ tt') − A(1 ⊗ s's ⊗ t't)`. -/
theorem nucleonOneBody_commutator {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t s' t' : Matrix (Fin 2) (Fin 2) ℂ) :
    nucleonOneBody e s t * nucleonOneBody e s' t' - nucleonOneBody e s' t' * nucleonOneBody e s t =
      nucleonOneBody e (s * s') (t * t') - nucleonOneBody e (s' * s) (t' * t) := by
  rw [nucleonOneBody, nucleonOneBody, nucleonOneBody, nucleonOneBody, oneBody_commutator,
    ← oneBody_sub, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul]

/-- The adjoint of `Σ 1 ⊗ s ⊗ t` is `Σ 1 ⊗ sᴴ ⊗ tᴴ`. -/
theorem nucleonOneBody_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K)
    (s t : Matrix (Fin 2) (Fin 2) ℂ) :
    (nucleonOneBody e s t)ᴴ = nucleonOneBody e sᴴ tᴴ := by
  rw [nucleonOneBody, nucleonOneBody, conjTranspose_oneBody', conjTranspose_submatrix]
  congr 2
  ext ⟨k, σ, τ⟩ ⟨k', σ', τ'⟩
  simp only [conjTranspose_apply, kroneckerMap_apply, star_mul']
  rcases eq_or_ne k k' with rfl | hk
  · simp
  · simp [one_apply_ne hk, one_apply_ne hk.symm]

/-- The Pauli matrices are Hermitian. -/
theorem pauli_conjTranspose (μ : Fin 3) : (pauli μ)ᴴ = pauli μ := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli]

/-- The Pauli matrices square to the identity. -/
theorem pauli_mul_self (μ : Fin 3) : pauli μ * pauli μ = 1 := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- `t₊† = t₋`. -/
theorem isospinRaise_conjTranspose : isospinRaiseᴴ = isospinLower := by
  rw [isospinRaise_lower_eq.1, isospinRaise_lower_eq.2]
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- `t₋† = t₊`. -/
theorem isospinLower_conjTranspose : isospinLowerᴴ = isospinRaise := by
  rw [← isospinRaise_conjTranspose, conjTranspose_conjTranspose]

/-- Single-nucleon isospin commutator `[t₋, t₊] = P_n − P_p`. -/
theorem isospinLower_raise_commutator :
    isospinLower * isospinRaise - isospinRaise * isospinLower =
      neutronProjector - protonProjector := by
  rw [isospinRaise_lower_eq.1, isospinRaise_lower_eq.2]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [neutronProjector, protonProjector]

/-- `T₊† = T₋`. -/
theorem fermiRaise_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    (fermiRaise e)ᴴ = fermiLower e := by
  rw [fermiRaise, fermiLower, nucleonOneBody_conjTranspose, conjTranspose_one,
    isospinRaise_conjTranspose]

/-- `T₋† = T₊`. -/
theorem fermiLower_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    (fermiLower e)ᴴ = fermiRaise e := by
  rw [← fermiRaise_conjTranspose, conjTranspose_conjTranspose]

/-- `(G₊^μ)† = G₋^μ`. -/
theorem gamowTellerRaise_conjTranspose {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (μ : Fin 3) :
    (gamowTellerRaise e μ)ᴴ = gamowTellerLower e μ := by
  rw [gamowTellerRaise, gamowTellerLower, nucleonOneBody_conjTranspose, pauli_conjTranspose,
    isospinRaise_conjTranspose]

/-- **Fermi commutator.** `[T₋, T₊] = N̂ − Ẑ` on the Fock space. -/
theorem fermi_commutator {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    fermiLower e * fermiRaise e - fermiRaise e * fermiLower e =
      neutronNumber e - protonNumber e := by
  rw [fermiLower, fermiRaise, nucleonOneBody_commutator, one_mul, ← nucleonOneBody_sub_right,
    isospinLower_raise_commutator, nucleonOneBody_sub_right]
  rfl

/-- **Gamow–Teller commutator.** `Σ_μ [G₋^μ, G₊^μ] = 3 (N̂ − Ẑ)` on the Fock space. -/
theorem gamowTeller_commutator {K M : ℕ} (e : Fin M ≃ NucleonLabel K) :
    ∑ μ, (gamowTellerLower e μ * gamowTellerRaise e μ -
        gamowTellerRaise e μ * gamowTellerLower e μ) =
      (3 : ℂ) • (neutronNumber e - protonNumber e) := by
  have hμ : ∀ μ : Fin 3, gamowTellerLower e μ * gamowTellerRaise e μ -
      gamowTellerRaise e μ * gamowTellerLower e μ = neutronNumber e - protonNumber e := by
    intro μ
    rw [gamowTellerLower, gamowTellerRaise, nucleonOneBody_commutator, pauli_mul_self,
      ← nucleonOneBody_sub_right, isospinLower_raise_commutator, nucleonOneBody_sub_right]
    rfl
  simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

/-- `S(O; ψ) − S(O'; ψ) = Re ⟨ψ, (O†O − O'†O') ψ⟩`. -/
theorem transitionStrength_sub {M : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (O O' : FockOp M) (ψ : Fock M) :
    transitionStrength b O ψ - transitionStrength b O' ψ =
      (⟪ψ, toFockCLM (Oᴴ * O - O'ᴴ * O') ψ⟫_ℂ).re := by
  rw [transitionStrength_eq, transitionStrength_eq, map_sub, sub_apply,
    inner_sub_right, Complex.sub_re]

/-- Expectation of `N̂ − Ẑ` in a normalized state with `N` neutrons and `Z` protons. -/
theorem expect_neutron_sub_proton {K M : ℕ} (e : Fin M ≃ NucleonLabel K) (ψ : Fock M)
    (N Z : ℕ) (hNorm : ‖ψ‖ = 1)
    (hNeutron : toFockCLM (neutronNumber e) ψ = (N : ℂ) • ψ)
    (hProton : toFockCLM (protonNumber e) ψ = (Z : ℂ) • ψ) :
    ⟪ψ, toFockCLM (neutronNumber e - protonNumber e) ψ⟫_ℂ = (N : ℂ) - Z := by
  rw [map_sub, sub_apply, hNeutron, hProton, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hNorm]
  simp

/-- **Fermi sum rule.** For a normalized state `ψ` with `N` neutrons and `Z` protons
(eigenvector of `N̂` and `Ẑ`), the total `β⁻` (n → p, operator `T₊`) and `β⁺` (p → n,
operator `T₋`) Fermi strengths, summed over any orthonormal basis of final states, satisfy
`S_F(β⁻) − S_F(β⁺) = N − Z`. -/
theorem fermi_sum_rule {K M : ℕ} (e : Fin M ≃ NucleonLabel K) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (ψ : Fock M) (N Z : ℕ) (hNorm : ‖ψ‖ = 1)
    (hNeutron : toFockCLM (neutronNumber e) ψ = (N : ℂ) • ψ)
    (hProton : toFockCLM (protonNumber e) ψ = (Z : ℂ) • ψ) :
    transitionStrength b (fermiRaise e) ψ - transitionStrength b (fermiLower e) ψ =
      (N : ℝ) - Z := by
  rw [transitionStrength_sub, fermiRaise_conjTranspose, fermiLower_conjTranspose, fermi_commutator,
    expect_neutron_sub_proton e ψ N Z hNorm hNeutron hProton]
  simp

/-- **Ikeda (Gamow–Teller) sum rule.** For a normalized state `ψ` with `N` neutrons and `Z`
protons, the total Gamow–Teller strengths of the operators `Σ_{nucleons} σ_μ t_±`, summed over the
three spin components `μ` and over any orthonormal basis of final states, satisfy
`S_GT(β⁻) − S_GT(β⁺) = 3 (N − Z)`. -/
theorem ikeda_sum_rule {K M : ℕ} (e : Fin M ≃ NucleonLabel K) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Fock M)) (ψ : Fock M) (N Z : ℕ) (hNorm : ‖ψ‖ = 1)
    (hNeutron : toFockCLM (neutronNumber e) ψ = (N : ℂ) • ψ)
    (hProton : toFockCLM (protonNumber e) ψ = (Z : ℂ) • ψ) :
    ∑ μ, transitionStrength b (gamowTellerRaise e μ) ψ -
        ∑ μ, transitionStrength b (gamowTellerLower e μ) ψ = 3 * ((N : ℝ) - Z) := by
  rw [← Finset.sum_sub_distrib]
  simp only [transitionStrength_sub]
  have hμ : ∀ μ : Fin 3, (gamowTellerRaise e μ)ᴴ * gamowTellerRaise e μ -
      (gamowTellerLower e μ)ᴴ * gamowTellerLower e μ =
      gamowTellerLower e μ * gamowTellerRaise e μ -
        gamowTellerRaise e μ * gamowTellerLower e μ := by
    intro μ
    have hLower : (gamowTellerLower e μ)ᴴ = gamowTellerRaise e μ := by
      rw [← gamowTellerRaise_conjTranspose, conjTranspose_conjTranspose]
    rw [gamowTellerRaise_conjTranspose, hLower]
  simp only [hμ]
  rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← map_sum,
    gamowTeller_commutator, map_smul, smul_apply, inner_smul_right,
    expect_neutron_sub_proton e ψ N Z hNorm hNeutron hProton]
  simp

/-- A one-body operator acts on the one-particle state `c_a† |0⟩` as its matrix. -/
theorem oneBody_single {M : ℕ} (m : Matrix (Fin M) (Fin M) ℂ) (a : Fin M) :
    toFockCLM (oneBody m) (EuclideanSpace.single ({a} : Finset (Fin M)) (1 : ℂ)) =
      ∑ b, m b a • EuclideanSpace.single ({b} : Finset (Fin M)) (1 : ℂ) := by
  have hslater : ∀ i : Fin M, slaterVec ![i] = Pi.single ({i} : Finset (Fin M)) (1 : ℂ) := by
    intro i
    rw [slaterVec_succ, slaterVec_zero, cre_mulVec_single]
    simp [jwSign, below]
  have hupd : ∀ i : Fin M, Function.update ![a] (0 : Fin 1) i = ![i] := by
    intro i; funext k; fin_cases k; simp
  have hmv : oneBody m *ᵥ Pi.single ({a} : Finset (Fin M)) (1 : ℂ) =
      ∑ b, m b a • Pi.single ({b} : Finset (Fin M)) (1 : ℂ) := by
    rw [← hslater, oneBody_mulVec_slaterVec]
    simp [hupd, hslater]
  change WithLp.toLp 2 (oneBody m *ᵥ Pi.single ({a} : Finset (Fin M)) (1 : ℂ)) = _
  rw [hmv]
  ext u
  simp [Pi.single_apply]

end Coelestis.NuclearPhysics
