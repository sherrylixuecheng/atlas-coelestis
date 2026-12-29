import CoelestisStatements.Thermodynamics.CoolingTranslationWeight

/-!
# TH-35 · Integer-ladder weight with exact energy conservation

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: energy conservation `[U, H_S + H_B + H_W] = 0`
(arXiv v4 eq. (4)), the displacement cap `|y − y′| > w_max ⇒ ⟨y|U|y′⟩ = 0` (arXiv v4 eq. (5)),
translation invariance `[U, Π] = 0` of the weight (arXiv v4 eq. (6)), an arbitrary weight state
(assumption (iv)) and Supplementary Result 1 (mixture of unitaries).

Round 10 (`CoolingTranslationWeight`) used a finite cyclic weight, which cannot carry exact
energy conservation with nonzero work (`mo_cyclic_weight_conservation`). This module uses the
paper's ladder in its integer (`ℤ`) form, with weight energy `n · ε_W` at position `n`, and keeps
eqs. (4)–(6) exactly.

**Model.** The joint operator on `(system × bath) × ℤ` is `U = Σ_{d ∈ D} V_d ⊗ Δ_d`
(`moLadderOp`), with `D` a finite set of displacements and `Δ_d : |n⟩ ↦ |n + d⟩`.
`mo_ladder_of_translation` shows that every translation-invariant operator whose matrix elements
vanish outside the displacements `D` (eq. (5) on the lattice) has this form, and
`mo_ladder_conservation` that exact conservation of `H_SB + n ε_W` (eq. (4), in matrix-element
form) gives `V_d y x ≠ 0 → E(y) − E(x) = −d ε_W`. Unitarity of `U` (`U†U = 1`) is stated through
the explicit block conditions `Σ_{d' − d = e} V_d† V_{d'} = δ_{e0} 1` (`hUnit`). The weight state is
a finite matrix `ρ_W` on positions `pos : K ↪ ℤ` (finitely supported; pure and coherent states
allowed). The output is computed on a finite window `S ⊆ ℤ` that contains every reachable position
(`hS`); `mo_ladder_outside_window` shows that `U` maps nothing outside `S`, so the window trace is
the full partial trace.

**Results.**
* `mo_ladder_block_unitary`: `u_θ = Σ_d e^{iθd} V_d` is unitary for every real `θ`.
* `mo_ladder_prob_complex`: `p(θ) = Σ_{k,k'} ρ_{kk'} e^{iθ(pos k − pos k')} ≥ 0` for every `θ`.
* `mo_ladder_mixture` (finite form of Suppl. Result 1): with `θ_j = 2πj/N` and `N` larger than
  every position difference, `Tr_W(U (M ⊗ ρ_W) U†) = Σ_j (p(θ_j)/N) u_{θ_j} M u_{θ_j}†`, and
  `Σ_j p(θ_j)/N = 1` (`mo_ladder_prob_sum`). This is the exact `N`-point quadrature of
  `∫_0^{2π} p(θ) u_θ M u_θ† dθ/2π`: the integrand is a trigonometric polynomial of degree below `N`,
  which `mo_ph_orth` integrates exactly. The integral itself is not formalised.
* The work cap `w ≥ −d ε_W` for `d ∈ D` passes to each `u_θ`, so the round-10 reduction applies:
  `mo_ladder_excited_population_floor`, `mo_ladder_final_temperature_lower_bound`,
  `mo_ladder_radiation_eventual_time_bound`.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section LadderWeight

variable {Y K : Type*} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- Ladder operator `U = Σ_{d ∈ D} V_d ⊗ Δ_d` on `Y × ℤ`. -/
def moLadderOp (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) : Matrix (Y × ℤ) (Y × ℤ) ℂ :=
  Matrix.of fun p q => ∑ d ∈ D, if p.2 = q.2 + d then V d p.1 q.1 else 0

/-- Restriction of `U` to output positions in the window `S` and input positions `pos k`. -/
def moLadderRestrict (U : Matrix (Y × ℤ) (Y × ℤ) ℂ) (S : Finset ℤ) (pos : K → ℤ) :
    Matrix (Y × S) (Y × K) ℂ :=
  Matrix.of fun p q => U (p.1, (p.2 : ℤ)) (q.1, pos q.2)

/-- Shift `Δ_d` restricted to the window: `|pos k⟩ ↦ |pos k + d⟩`. -/
def moLadderEmbed (S : Finset ℤ) (pos : K → ℤ) (d : ℤ) : Matrix S K ℂ :=
  Matrix.of fun n k => if (n : ℤ) = pos k + d then 1 else 0

/-- Phase `e^{iθm}`. -/
noncomputable def moPh (θ : ℝ) (m : ℤ) : ℂ := Complex.exp (θ * m * Complex.I)

/-- Quadrature node `θ_j = 2πj/N`. -/
noncomputable def moTheta (N : ℕ) (j : Fin N) : ℝ := 2 * Real.pi * j / N

/-- Momentum block `u_θ = Σ_{d ∈ D} e^{iθd} V_d`. -/
noncomputable def moLadderBlock (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (θ : ℝ) : Matrix Y Y ℂ :=
  ∑ d ∈ D, moPh θ d • V d

/-- Momentum density of the weight state, `p(θ) = Σ_{k,k'} ρ_{kk'} e^{iθ(pos k − pos k')}`. -/
noncomputable def moLadderProb (pos : K → ℤ) (ρW : Matrix K K ℂ) (θ : ℝ) : ℝ :=
  (∑ k, ∑ k', ρW k k' * moPh θ (pos k - pos k')).re

theorem mo_ph_add (θ : ℝ) (a b : ℤ) : moPh θ (a + b) = moPh θ a * moPh θ b := by
  sorry

theorem mo_ph_star (θ : ℝ) (m : ℤ) : star (moPh θ m) = moPh θ (-m) := by
  sorry

/-- Exactness of the `N`-point average: `Σ_j e^{iθ_j m} = N δ_{m0}` for `|m| < N`. -/
theorem mo_ph_orth {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : |m| < N) :
    ∑ j : Fin N, moPh (moTheta N j) m = if m = 0 then (N : ℂ) else 0 := by
  sorry

/-- Each momentum block is unitary, for every `θ`, under the block form of `U†U = 1`. -/
theorem mo_ladder_block_unitary (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0) (θ : ℝ) :
    moLadderBlock D V θ ∈ Matrix.unitaryGroup Y ℂ := by
  sorry

omit [Fintype Y] [DecidableEq Y] in
/-- A nonzero entry of `u_θ` comes from a nonzero entry of some `V_d`, `d ∈ D`. -/
theorem mo_ladder_block_support (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (θ : ℝ) {y x : Y}
    (h : moLadderBlock D V θ y x ≠ 0) : ∃ d ∈ D, V d y x ≠ 0 := by
  sorry

omit [Fintype Y] [DecidableEq Y] in
/-- Translation invariance and finite displacement support (arXiv v4 eqs. (5)–(6) on `ℤ`) give
the ladder form `U = Σ_{d ∈ D} V_d ⊗ Δ_d` with `V_d y x = U_{(y,d),(x,0)}`. -/
theorem mo_ladder_of_translation (D : Finset ℤ) {U : Matrix (Y × ℤ) (Y × ℤ) ℂ}
    (hTI : ∀ y n x m a, U (y, n + a) (x, m + a) = U (y, n) (x, m))
    (hDisp : ∀ y n x m, U (y, n) (x, m) ≠ 0 → n - m ∈ D) :
    U = moLadderOp D (fun d => Matrix.of fun y x => U (y, d) (x, 0)) := by
  sorry

omit [Fintype Y] [DecidableEq Y] in
/-- Exact conservation of `H_Y + n ε_W` on the ladder (arXiv v4 eq. (4), matrix-element form)
forces `V_d y x ≠ 0 → H y − H x = −d ε_W` for `d ∈ D`. -/
theorem mo_ladder_conservation (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (H : Y → ℝ) (εW : ℝ)
    (hCons : ∀ y n x m, moLadderOp D V (y, n) (x, m) ≠ 0 → H y + n * εW = H x + m * εW) :
    ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → H y - H x = -(d * εW) := by
  sorry

omit [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] in
/-- Nothing is mapped outside the window: `U_{(y,n),(x,pos k)} = 0` for `n ∉ S`. -/
theorem mo_ladder_outside_window (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ)
    (pos : K → ℤ) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) {n : ℤ} (hn : n ∉ S) (y x : Y) (k : K) :
    moLadderOp D V (y, n) (x, pos k) = 0 := by
  sorry

omit [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] in
theorem mo_ladder_restrict_eq (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ)
    (pos : K → ℤ) :
    moLadderRestrict (moLadderOp D V) S pos = ∑ d ∈ D, V d ⊗ₖ moLadderEmbed S pos d := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq K] in
theorem mo_partial_trace_sum {ι' : Type*} (s : Finset ι') (X : ι' → Matrix (Y × K) (Y × K) ℂ) :
    moPartialTrace (∑ i ∈ s, X i) = ∑ i ∈ s, moPartialTrace (X i) := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq K] in
theorem mo_partial_trace_kron (A : Matrix Y Y ℂ) (B : Matrix K K ℂ) :
    moPartialTrace (A ⊗ₖ B) = Matrix.trace B • A := by
  sorry

omit [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] in
theorem mo_ladder_embed_gram (D : Finset ℤ) (S : Finset ℤ) (pos : K → ℤ)
    (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) {d d' : ℤ} (hd' : d' ∈ D) (k' k : K) :
    ((moLadderEmbed S pos d')ᴴ * moLadderEmbed S pos d) k' k =
      if pos k + d = pos k' + d' then 1 else 0 := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq K] in
theorem mo_ladder_embed_trace (D : Finset ℤ) (S : Finset ℤ) (pos : K → ℤ)
    (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) {d d' : ℤ} (hd' : d' ∈ D) (ρW : Matrix K K ℂ) :
    Matrix.trace (moLadderEmbed S pos d * ρW * (moLadderEmbed S pos d')ᴴ) =
      ∑ k, ∑ k', if pos k + d = pos k' + d' then ρW k k' else 0 := by
  sorry

omit [DecidableEq Y] [DecidableEq K] in
/-- Kernel form of the reduced map: `Tr_W(U (M ⊗ ρ_W) U†) = Σ_{d,d'} c_{dd'} V_d M V_{d'}†`. -/
theorem mo_ladder_reduced_kernel (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ)
    (pos : K → ℤ) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) (ρW : Matrix K K ℂ) (M : Matrix Y Y ℂ) :
    moPartialTrace (moLadderRestrict (moLadderOp D V) S pos * (M ⊗ₖ ρW) *
        (moLadderRestrict (moLadderOp D V) S pos)ᴴ) =
      ∑ d ∈ D, ∑ d' ∈ D, (∑ k, ∑ k', if pos k + d = pos k' + d' then ρW k k' else 0) •
        (V d * M * (V d')ᴴ) := by
  sorry

omit [DecidableEq Y] in
theorem mo_ladder_block_conj (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (θ : ℝ) (M : Matrix Y Y ℂ) :
    moLadderBlock D V θ * M * (moLadderBlock D V θ)ᴴ =
      ∑ d ∈ D, ∑ d' ∈ D, (moPh θ d * star (moPh θ d')) • (V d * M * (V d')ᴴ) := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq K] in
/-- `p(θ) ≥ 0` for every `θ`, and the defining sum is real. -/
theorem mo_ladder_prob_complex (pos : K → ℤ) {ρW : Matrix K K ℂ} (hρ : ρW.PosSemidef) (θ : ℝ) :
    0 ≤ moLadderProb pos ρW θ ∧
      ((moLadderProb pos ρW θ : ℝ) : ℂ) = ∑ k, ∑ k', ρW k k' * moPh θ (pos k - pos k') := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq K] in
/-- Coefficient identity behind the exact quadrature. -/
theorem mo_ladder_coeff (pos : K → ℤ) {ρW : Matrix K K ℂ} (hρ : ρW.PosSemidef) {N : ℕ}
    (hN0 : 0 < N) (d d' : ℤ) (hN : ∀ k k', |pos k + d - (pos k' + d')| < N) :
    ∑ j : Fin N, ((moLadderProb pos ρW (moTheta N j) / N : ℝ) : ℂ) *
        (moPh (moTheta N j) d * star (moPh (moTheta N j) d')) =
      ∑ k, ∑ k', if pos k + d = pos k' + d' then ρW k k' else 0 := by
  sorry

omit [Fintype Y] [DecidableEq Y] in
/-- The quadrature weights `p(θ_j)/N` sum to `Tr ρ_W`. -/
theorem mo_ladder_prob_sum (pos : K → ℤ) (hinj : Function.Injective pos) {ρW : Matrix K K ℂ}
    (hρ : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1) {N : ℕ} (hN0 : 0 < N)
    (hNw : ∀ k k', |pos k - pos k'| < N) :
    ∑ j : Fin N, moLadderProb pos ρW (moTheta N j) / N = 1 := by
  sorry

omit [DecidableEq Y] [DecidableEq K] in
/-- **Mixture of unitaries on the integer ladder** (finite form of Suppl. Result 1, exact
`N`-point quadrature): `Tr_W(U (M ⊗ ρ_W) U†) = Σ_j (p(θ_j)/N) u_{θ_j} M u_{θ_j}†`. -/
theorem mo_ladder_mixture (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ) (pos : K → ℤ)
    (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) {ρW : Matrix K K ℂ} (hρ : ρW.PosSemidef) {N : ℕ}
    (hN0 : 0 < N) (hN : ∀ k k', ∀ d ∈ D, ∀ d' ∈ D, |pos k + d - (pos k' + d')| < N)
    (M : Matrix Y Y ℂ) :
    moPartialTrace (moLadderRestrict (moLadderOp D V) S pos * (M ⊗ₖ ρW) *
        (moLadderRestrict (moLadderOp D V) S pos)ᴴ) =
      ∑ j : Fin N, ((moLadderProb pos ρW (moTheta N j) / N : ℝ) : ℂ) •
        (moLadderBlock D V (moTheta N j) * M * (moLadderBlock D V (moTheta N j))ᴴ) := by
  sorry

end LadderWeight

section LadderFloor

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Transition matrix `Σ_j q_j |u_j|²` of a finite mixture of unitaries. -/
noncomputable def moMixTransition {J : Type*} [Fintype J] (q : J → ℝ)
    (u : J → Matrix (σ × ι) (σ × ι) ℂ) : Matrix (σ × ι) (σ × ι) ℝ :=
  ∑ j, q j • moUnitaryTransition (u j)

/-- Reduction of a finite mixture of work-capped unitaries to the diagonal problem. -/
theorem mo_mixture_reduction [Nonempty ι] {J : Type*} [Fintype J] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (q : J → ℝ) (u : J → Matrix (σ × ι) (σ × ι) ℂ)
    {β w lamMin : ℝ} (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hq : ∀ j, 0 ≤ q j) (hsum : ∑ j, q j = 1) (hu : ∀ j, u j ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hcap : ∀ j y x, u j y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    (∀ y x, 0 ≤ moMixTransition q u y x) ∧ (∀ y, ∑ x, moMixTransition q u y x = 1) ∧
      (∀ x, ∑ y, moMixTransition q u y x = 1) ∧
      (∀ y x, moMixTransition q u y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) ∧
      moFinalExcited β (fun _ => lamMin) E G (moMixTransition q u) ≤
        moQuantumExcited G (∑ j, ((q j : ℝ) : ℂ) •
          (u j * (ρS ⊗ₖ moBathGibbs β E) * (u j)ᴴ)) := by
  sorry

/-- IVT step for a finite mixture: a final Gibbs population at `T'` gives `T'' ∈ (0, T']` at
which the mixed diagonal problem ends exactly Gibbs. -/
theorem mo_mixture_gibbs_reduction [Nonempty ι] {J : Type*} [Fintype J] (ε : σ → ℝ)
    (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (q : J → ℝ)
    (u : J → Matrix (σ × ι) (σ × ι) ℂ) {β Δ w lamMin T' : ℝ} (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 < lamMin) (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hq : ∀ j, 0 ≤ q j) (hsum : ∑ j, q j = 1) (hu : ∀ j, u j ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hcap : ∀ j y x, u j y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hFinal : moQuantumExcited G (∑ j, ((q j : ℝ) : ℂ) •
      (u j * (ρS ⊗ₖ moBathGibbs β E) * (u j)ᴴ)) = moGibbsExcited ε G T') :
    ∃ T'', 0 < T'' ∧ T'' ≤ T' ∧
      moFinalExcited β (fun _ => lamMin) E G (moMixTransition q u) = moGibbsExcited ε G T'' := by
  sorry

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The ladder protocol as a mixture: weights `p(θ_j)/N`, blocks `u_{θ_j}`, unitary, capped,
and the final system–bath state is their mixture. -/
theorem mo_ladder_mixture_data (ε : σ → ℝ) (E : ι → ℝ) (ρS : Matrix σ σ ℂ) (β : ℝ)
    (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ) (εW w : ℝ) (S : Finset ℤ) (pos : K → ℤ)
    (ρW : Matrix K K ℂ) (N : ℕ)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w) (hinj : Function.Injective pos) (hρW : ρW.PosSemidef)
    (hTr : Matrix.trace ρW = 1) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) (hN0 : 0 < N)
    (hN : ∀ k k', ∀ d ∈ D, ∀ d' ∈ D, |pos k + d - (pos k' + d')| < N)
    (hNw : ∀ k k', |pos k - pos k'| < N) :
    (∀ j : Fin N, 0 ≤ moLadderProb pos ρW (moTheta N j) / N) ∧
      (∑ j : Fin N, moLadderProb pos ρW (moTheta N j) / N = 1) ∧
      (∀ j : Fin N, moLadderBlock D V (moTheta N j) ∈ Matrix.unitaryGroup (σ × ι) ℂ) ∧
      (∀ (j : Fin N) y x, moLadderBlock D V (moTheta N j) y x ≠ 0 →
        moJointEnergy ε E y - moJointEnergy ε E x ≤ w) ∧
      moPartialTrace (moLadderRestrict (moLadderOp D V) S pos *
          ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * (moLadderRestrict (moLadderOp D V) S pos)ᴴ) =
        ∑ j : Fin N, ((moLadderProb pos ρW (moTheta N j) / N : ℝ) : ℂ) •
          (moLadderBlock D V (moTheta N j) * (ρS ⊗ₖ moBathGibbs β E) *
            (moLadderBlock D V (moTheta N j))ᴴ) := by
  sorry

/-- **Counting floor for the integer-ladder weight** with exact energy conservation, in an
arbitrary finitely supported (possibly pure or coherent) state. -/
theorem mo_ladder_excited_population_floor [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (S : Finset ℤ) (pos : K → ℤ) (ρW : Matrix K K ℂ) (N : ℕ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w) (hinj : Function.Injective pos) (hρW : ρW.PosSemidef)
    (hTr : Matrix.trace ρW = 1) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) (hN0 : 0 < N)
    (hN : ∀ k k', ∀ d ∈ D, ∀ d' ∈ D, |pos k + d - (pos k' + d')| < N)
    (hNw : ∀ k k', |pos k - pos k'| < N)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moPartialTrace (moLadderRestrict (moLadderOp D V) S pos *
        ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * (moLadderRestrict (moLadderOp D V) S pos)ᴴ)) := by
  sorry

/-- Final-temperature bound for the integer-ladder weight in an arbitrary state. -/
theorem mo_ladder_final_temperature_lower_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (S : Finset ℤ) (pos : K → ℤ) (ρW : Matrix K K ℂ) (N : ℕ)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w) (hinj : Function.Injective pos) (hρW : ρW.PosSemidef)
    (hTr : Matrix.trace ρW = 1) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) (hN0 : 0 < N)
    (hN : ∀ k k', ∀ d ∈ D, ∀ d' ∈ D, |pos k + d - (pos k' + d')| < N)
    (hNw : ∀ k k', |pos k - pos k'| < N)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G (moPartialTrace (moLadderRestrict (moLadderOp D V) S pos *
        ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * (moLadderRestrict (moLadderOp D V) S pos)ᴴ)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' := by
  sorry

/-- Eventual radiation time law (arXiv v4 eq. (14) form) for the integer-ladder weight with
exact energy conservation, in an arbitrary finitely supported state. -/
theorem mo_ladder_radiation_eventual_time_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (S : Finset ℤ) (pos : K → ℤ) (ρW : Matrix K K ℂ) (N : ℕ)
    {β Δ J w lamMin T' α Vol ν κ E₀ t v u c V₀ u₀ : ℝ} (Dim : ℕ) (hD : 1 ≤ Dim)
    (hνD : ν = (Dim : ℝ) / (Dim + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w) (hinj : Function.Injective pos) (hρW : ρW.PosSemidef)
    (hTr : Matrix.trace ρW = 1) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) (hN0 : 0 < N)
    (hN : ∀ k k', ∀ d ∈ D, ∀ d' ∈ D, |pos k + d - (pos k' + d')| < N)
    (hNw : ∀ k k', |pos k - pos k'| < N)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G (moPartialTrace (moLadderRestrict (moLadderOp D V) S pos *
        ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * (moLadderRestrict (moLadderOp D V) S pos)ᴴ)) =
      moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α Vol ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α Vol ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α Vol ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : Vol ≤ (v * t) ^ Dim) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * Vol)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ Vol) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ Dim *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((Dim : ℝ) + 1)) *
      t ^ (-(2 * (Dim : ℝ) + 1)) ≤ T' := by
  sorry

end LadderFloor

end Coelestis.Thermodynamics
