import Coelestis.Thermodynamics.CoolingUnitaryCoherentFloor

/-!
# TH-35 · Full-rank ancillas, the weight register and the eigenbasis-ranked floor

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: energy conservation (arXiv v4 eq. (4)), the
work cap (arXiv v4 eq. (5)), the weight's translation invariance (arXiv v4 eq. (6)), the
spectral decomposition of `ρ_S` (arXiv v4 eq. (20)), the shift `ξ` (arXiv v4 eq. (47)) and the
probability-ranked subspace `Q_X` (arXiv v4 eqs. (80)–(85)).

Round 8 (`CoolingUnitaryCoherentFloor`) proved the counting floor for unitary protocols on
coherent system states `ρ_S ≥ λ_min • 1`, and showed (`mo_pure_ancilla_reset`) that a pure
zero-energy ancilla defeats every floor. This module adds three things.

**1. Full-rank ancillas (Stinespring dilations).** `mo_kronecker_loewner`:
`λ • 1 ≤ ρ_S` and `μ • 1 ≤ ρ_A` with `λ, μ ≥ 0` give `(λ μ) • 1 ≤ ρ_S ⊗ ρ_A` (Loewner order).
A register `R` (ancilla or weight) with energies `ε_R ∈ [lo, hi]` and state `ρ_R ≥ μ • 1`, and a
unitary on system ⊗ register ⊗ bath whose matrix elements raise the total energy
`ε(s) + ε_R(r) + E(b)` (`moRegisterEnergy`) by at most `w`:
* `mo_register_work_cap`: the system–bath energy then rises by at most `w + (hi - lo)`;
* `mo_stinespring_excited_population_floor`: the final excited system population is at least
  `|R| · moExcitedFloor β E G (λ_min μ) J (w + (hi - lo)) X`;
* `mo_stinespring_final_temperature_lower_bound`, `mo_stinespring_radiation_eventual_time_bound`:
  the temperature bound and the arXiv v4 eq. (14) time law for these CPTP maps.
For a maximally mixed ancilla `μ = 1/|R|`, so `|R| μ = 1` and the floor equals round 8's.

**2. The weight register (arXiv v4 eq. (4) with an explicit work source).** The work source is a
register `W` with energies in `[lo, hi]`. Energy conservation is `[U, H_S + H_W + H_B] = 0`
(`hComm`, diagonal total Hamiltonian). `mo_energy_conserving_of_commute` turns it into
`U y x ≠ 0 → E_tot(y) = E_tot(x)`; `mo_weight_reduction` gives the round-8 work cap on
system + bath with `w = hi - lo`, the width of the weight's energy range; and
`mo_weight_excited_population_floor` is the floor for a full-rank weight state `ρ_W ≥ μ • 1`.
`mo_pure_weight_reset` shows that full rank cannot be dropped: a weight that is a copy of the
system (energy range `[min ε, max ε]`) in a pure state, swapped with the system, conserves the
total energy exactly and leaves zero excited population. The paper excludes this through the
translation invariance of the weight (arXiv v4 eq. (6)), which is not modelled here.

**3. Eigenbasis ranking (the paper's shift for coherent `ρ_S`).** For Hermitian `ρ_S` with
eigenvalues `λ_s ∈ [λ_min, λ_max]` (Mathlib's spectral theorem, `eigenvectorUnitary`):
* `mo_eigen_state_eq`: `ρ_S ⊗ γ_B = (V ⊗ 1) diag(λ_s e^{-βE_b}/Z_B) (V ⊗ 1)†`;
* `mo_eigen_ranked_excited_population_floor`: the final excited population is at least
  `λ_min e^{-βX}/Z_B · (|Q_X| - g N(X + ξ))`, `ξ = J + T ln(λ_max/λ_min) + w`, with `Q_X`
  ranked by the eigenvalues of `ρ_S` (round 5's `moRankedSet`);
* `mo_eigen_ranked_excited_floor`, `mo_eigen_ranked_final_temperature_lower_bound`: the `d N(X)`
  form and the temperature bound with that shift.
* `mo_eigenvalues_ge_of_loewner`, `mo_eigenvalues_le_of_loewner`: Loewner bounds give eigenvalue
  bounds, so round 8's hypothesis `λ_min • 1 ≤ ρ_S` feeds this route.

Proof sketch. (1) `ρ_S ⊗ ρ_A - λμ 1 = (ρ_S - λ1) ⊗ ρ_A + λ (1 ⊗ (ρ_A - μ1))`, a sum of Kronecker
products of PSD matrices; the register is then part of the system (`σ × R`, ground set
`G × R`, register energy moved into the cap). (3) With `W = U (V ⊗ 1)`, the final excited
population is `Σ λ_s γ_b |W_yx|²`; `|W|²` is doubly stochastic, and `W_yx ≠ 0` with `y` in the
ground space forces some `U_{y,(s',b)} ≠ 0`, hence `E_y ≤ E_b + J + w`; the round-5 capacity
argument (TH-39.2) then runs with this cap. Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section KroneckerLoewner

variable {σ R : Type*} [Fintype σ] [Fintype R] [DecidableEq σ] [DecidableEq R]

omit [Fintype σ] [Fintype R] in
/-- Full-rank Kronecker bound: `λ • 1 ≤ ρ_S`, `μ • 1 ≤ ρ_A`, `λ, μ ≥ 0` give
`(λ μ) • 1 ≤ ρ_S ⊗ ρ_A` in the Loewner order. -/
theorem mo_kronecker_loewner {ρS : Matrix σ σ ℂ} {ρA : Matrix R R ℂ} {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hS : (lam : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS) (hA : (μ : ℂ) • (1 : Matrix R R ℂ) ≤ ρA) :
    ((lam * μ : ℝ) : ℂ) • (1 : Matrix (σ × R) (σ × R) ℂ) ≤ ρS ⊗ₖ ρA := by
  have h1 : (ρS - (lam : ℂ) • 1).PosSemidef := Matrix.le_iff.1 hS
  have h2 : (ρA - (μ : ℂ) • 1).PosSemidef := Matrix.le_iff.1 hA
  have hlamC : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.2 hlam
  have hμC : (0 : ℂ) ≤ (μ : ℂ) := Complex.zero_le_real.2 hμ
  have hApsd : ρA.PosSemidef := by
    have := h2.add (Matrix.PosSemidef.one.smul hμC)
    rwa [sub_add_cancel] at this
  have hsplit : ρS ⊗ₖ ρA - ((lam * μ : ℝ) : ℂ) • (1 : Matrix (σ × R) (σ × R) ℂ) =
      (ρS - (lam : ℂ) • 1) ⊗ₖ ρA + (lam : ℂ) • ((1 : Matrix σ σ ℂ) ⊗ₖ (ρA - (μ : ℂ) • 1)) := by
    rw [← Matrix.one_kronecker_one]
    ext ⟨s, r⟩ ⟨s', r'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [Matrix.le_iff, hsplit]
  exact (h1.kronecker hApsd).add ((Matrix.PosSemidef.one.kronecker h2).smul hlamC)

end KroneckerLoewner

section Register

variable {σ R ι : Type*} [Fintype σ] [Fintype R] [Fintype ι] [DecidableEq σ] [DecidableEq R]
  [DecidableEq ι]

/-- Total energy `ε(s) + ε_R(r) + E(b)` of system, register and bath on the basis `((s, r), b)`. -/
def moRegisterEnergy (ε : σ → ℝ) (εR : R → ℝ) (E : ι → ℝ) (x : (σ × R) × ι) : ℝ :=
  ε x.1.1 + εR x.1.2 + E x.2

omit [Fintype σ] [Fintype R] [Fintype ι] [DecidableEq σ] [DecidableEq R] [DecidableEq ι] in
/-- A cap `w` on the total energy change, with register energies in `[lo, hi]`, is a cap
`w + (hi - lo)` on the system–bath energy change (register energy dropped). -/
theorem mo_register_work_cap {ε : σ → ℝ} {εR : R → ℝ} {E : ι → ℝ} {w lo hi : ℝ}
    {U : Matrix ((σ × R) × ι) ((σ × R) × ι) ℂ}
    (hlo : ∀ r, lo ≤ εR r) (hhi : ∀ r, εR r ≤ hi)
    (hWork : ∀ y x, U y x ≠ 0 → moRegisterEnergy ε εR E y - moRegisterEnergy ε εR E x ≤ w) :
    ∀ y x, U y x ≠ 0 → moJointEnergy (fun p : σ × R => ε p.1) E y -
      moJointEnergy (fun p : σ × R => ε p.1) E x ≤ w + (hi - lo) := by
  intro y x hyx
  have h := hWork y x hyx
  unfold moRegisterEnergy at h
  unfold moJointEnergy
  linarith [hlo y.1.2, hhi x.1.2]

/-- Energy conservation `[U, H] = 0` for a diagonal Hamiltonian `H`: nonzero matrix elements
connect only basis states of equal energy (arXiv v4 eq. (4)). -/
theorem mo_energy_conserving_of_commute {α : Type*} [Fintype α] [DecidableEq α] (H : α → ℝ)
    {U : Matrix α α ℂ}
    (hComm : U * Matrix.diagonal (fun x => (H x : ℂ)) = Matrix.diagonal (fun x => (H x : ℂ)) * U) :
    ∀ y x, U y x ≠ 0 → H y = H x := by
  intro y x hyx
  have h := congrFun (congrFun hComm y) x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have h' : (H x : ℂ) = H y := mul_left_cancel₀ hyx (h.trans (mul_comm _ _))
  exact_mod_cast h'.symm

/-- The Gibbs excited population of `σ × R` with register energy `0` and ground set `G × R` is
that of `σ`. -/
theorem mo_gibbs_excited_register [Nonempty R] (ε : σ → ℝ) (G : Finset σ) (T : ℝ) :
    moGibbsExcited (fun p : σ × R => ε p.1) (G ×ˢ (univ : Finset R)) T =
      moGibbsExcited ε G T := by
  unfold moGibbsExcited
  have hfilter : univ.filter (fun p : σ × R => p ∉ G ×ˢ (univ : Finset R)) =
      (univ.filter fun s : σ => s ∉ G) ×ˢ (univ : Finset R) := by
    ext p
    simp
  have hr : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [hfilter, Finset.sum_product, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hr.ne']

omit [DecidableEq σ] [DecidableEq R] [DecidableEq ι] in
theorem mo_register_excited_floor_eq (β : ℝ) (E : ι → ℝ) (G : Finset σ) (lam J w X : ℝ) :
    moExcitedFloor β E (G ×ˢ (univ : Finset R)) lam J w X =
      (Fintype.card R : ℝ) * moExcitedFloor β E G lam J w X := by
  simp only [moExcitedFloor, Fintype.card_prod, Finset.card_product, Finset.card_univ]
  push_cast
  ring

/-- Counting floor for a Stinespring dilation: system ⊗ register (state `ρ_R ≥ μ • 1`, energies
in `[lo, hi]`) ⊗ bath, any unitary with total-energy cap `w`. -/
theorem mo_stinespring_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (εR : R → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (ρA : Matrix R R ℂ) (U : Matrix ((σ × R) × ι) ((σ × R) × ι) ℂ)
    {β J w lo hi X lamMin μ : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin) (hμ : 0 ≤ μ)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hAnc : (μ : ℂ) • (1 : Matrix R R ℂ) ≤ ρA)
    (hU : U ∈ Matrix.unitaryGroup ((σ × R) × ι) ℂ)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hlo : ∀ r, lo ≤ εR r) (hhi : ∀ r, εR r ≤ hi)
    (hWork : ∀ y x, U y x ≠ 0 → moRegisterEnergy ε εR E y - moRegisterEnergy ε εR E x ≤ w) :
    (Fintype.card R : ℝ) * moExcitedFloor β E G (lamMin * μ) J (w + (hi - lo)) X ≤
      moQuantumExcited (G ×ˢ (univ : Finset R)) (U * ((ρS ⊗ₖ ρA) ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  rw [← mo_register_excited_floor_eq (R := R)]
  exact mo_unitary_excited_population_floor (fun p : σ × R => ε p.1) E (G ×ˢ univ) (ρS ⊗ₖ ρA) U
    hβ (mul_nonneg hlamMin hμ) (mo_kronecker_loewner hlamMin hμ hLoewner hAnc) hU
    (fun p hp => hGround p.1 (mem_product.1 hp).1) (fun p => hTop p.1)
    (mo_register_work_cap hlo hhi hWork)

/-- Final-temperature bound for a Stinespring dilation with a full-rank register. -/
theorem mo_stinespring_final_temperature_lower_bound [Nonempty ι] [Nonempty R]
    (ε : σ → ℝ) (εR : R → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (ρA : Matrix R R ℂ) (U : Matrix ((σ × R) × ι) ((σ × R) × ι) ℂ)
    {β Δ J w lo hi X lamMin μ T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 ≤ lamMin) (hμ : 0 ≤ μ)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hAnc : (μ : ℂ) • (1 : Matrix R R ℂ) ≤ ρA)
    (hU : U ∈ Matrix.unitaryGroup ((σ × R) × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J) (hlo : ∀ r, lo ≤ εR r) (hhi : ∀ r, εR r ≤ hi)
    (hWork : ∀ y x, U y x ≠ 0 → moRegisterEnergy ε εR E y - moRegisterEnergy ε εR E x ≤ w)
    (hFinal : moQuantumExcited (G ×ˢ (univ : Finset R))
      (U * ((ρS ⊗ₖ ρA) ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G (lamMin * μ) J (w + (hi - lo)) X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card *
      ((Fintype.card R : ℝ) * moExcitedFloor β E G (lamMin * μ) J (w + (hi - lo)) X))) ≤ T' := by
  have hr : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have h := mo_unitary_final_temperature_lower_bound (fun p : σ × R => ε p.1) E (G ×ˢ univ)
    (ρS ⊗ₖ ρA) U (X := X) hβ hΔ hT' (mul_nonneg hlamMin hμ)
    (mo_kronecker_loewner hlamMin hμ hLoewner hAnc) hU (hGne.product univ_nonempty)
    (fun p hp => hGround p.1 (mem_product.1 hp).1)
    (fun p hp => hGap p.1 fun h => hp (mem_product.2 ⟨h, mem_univ _⟩)) (fun p => hTop p.1)
    (mo_register_work_cap hlo hhi hWork) (hFinal.trans (mo_gibbs_excited_register ε G T').symm)
    (by rw [mo_register_excited_floor_eq]; positivity)
  rw [mo_register_excited_floor_eq, Fintype.card_prod, card_product, card_univ] at h
  convert h using 3
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

/-- Eventual radiation time law (arXiv v4 eq. (14) form) for a Stinespring dilation with a
full-rank register `ρ_R ≥ μ • 1`, `μ > 0`; the shift is `J + (w + (hi - lo))`. -/
theorem mo_stinespring_radiation_eventual_time_bound [Nonempty ι] [Nonempty R]
    (ε : σ → ℝ) (εR : R → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (ρA : Matrix R R ℂ) (U : Matrix ((σ × R) × ι) ((σ × R) × ι) ℂ)
    {β Δ J w lo hi lamMin μ T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hμ : 0 < μ)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hAnc : (μ : ℂ) • (1 : Matrix R R ℂ) ≤ ρA)
    (hU : U ∈ Matrix.unitaryGroup ((σ × R) × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J) (hlo : ∀ r, lo ≤ εR r) (hhi : ∀ r, εR r ≤ hi)
    (hWork : ∀ y x, U y x ≠ 0 → moRegisterEnergy ε εR E y - moRegisterEnergy ε εR E x ≤ w)
    (hFinal : moQuantumExcited (G ×ˢ (univ : Finset R))
      (U * ((ρS ⊗ₖ ρA) ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + (w + (hi - lo))) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + (w + (hi - lo)))
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + (w + (hi - lo)))) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + (w + (hi - lo))))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w + (hi - lo) ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + (w + (hi - lo)))
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c (G.card * Fintype.card R) (lamMin * μ) V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  have hr : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hgcard : (((G ×ˢ (univ : Finset R)).card : ℕ) : ℝ) = G.card * Fintype.card R := by
    rw [card_product, card_univ]
    push_cast
    ring
  have hdcard : ((Fintype.card (σ × R) : ℕ) : ℝ) = Fintype.card σ * Fintype.card R := by
    rw [Fintype.card_prod]
    push_cast
    ring
  have hratio : 2 * ((Fintype.card (σ × R) : ℕ) : ℝ) /
      (3 * (((G ×ˢ (univ : Finset R)).card : ℕ) : ℝ) * κ) =
      2 * Fintype.card σ / (3 * G.card * κ) := by
    rw [hgcard, hdcard]
    have hk : (3 : ℝ) * G.card * κ * Fintype.card R ≠ 0 := by
      have hg : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
      positivity
    field_simp
  have h := mo_unitary_radiation_eventual_time_bound (fun p : σ × R => ε p.1) E (G ×ˢ univ)
    (ρS ⊗ₖ ρA) U (lamMin := lamMin * μ) D hD hνD hβ hΔ hT' (mul_pos hlamMin hμ)
    (mo_kronecker_loewner hlamMin.le hμ.le hLoewner hAnc) hU (hGne.product univ_nonempty)
    (fun p hp => hGround p.1 (mem_product.1 hp).1)
    (fun p hp => hGap p.1 fun h => hp (mem_product.2 ⟨h, mem_univ _⟩)) (fun p => hTop p.1)
    (mo_register_work_cap hlo hhi hWork) (hFinal.trans (mo_gibbs_excited_register ε G T').symm)
    hα hJw hκ (by rw [hgcard, hdcard]; nlinarith [mul_lt_mul_of_pos_right hdg hr])
    (by rw [hratio]; exact hE₀) hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀
    hGrow (by rw [hratio, hgcard]; exact ht₀)
  rwa [hratio] at h

/-- The weight register reduces to the round-8 work cap: energy conservation
`[U, H_S + H_W + H_B] = 0` and weight energies in `[lo, hi]` cap the system–bath energy change
by `hi - lo`, the width of the weight's energy range. -/
theorem mo_weight_reduction {ε : σ → ℝ} {εW : R → ℝ} {E : ι → ℝ} {lo hi : ℝ}
    {U : Matrix ((σ × R) × ι) ((σ × R) × ι) ℂ}
    (hlo : ∀ r, lo ≤ εW r) (hhi : ∀ r, εW r ≤ hi)
    (hComm : U * Matrix.diagonal (fun x => (moRegisterEnergy ε εW E x : ℂ)) =
      Matrix.diagonal (fun x => (moRegisterEnergy ε εW E x : ℂ)) * U) :
    ∀ y x, U y x ≠ 0 → moJointEnergy (fun p : σ × R => ε p.1) E y -
      moJointEnergy (fun p : σ × R => ε p.1) E x ≤ hi - lo := by
  have h := mo_register_work_cap (w := 0) hlo hhi fun y x hyx => by
    rw [mo_energy_conserving_of_commute _ hComm y x hyx, sub_self]
  simpa using h

/-- Counting floor with an explicit work source: an energy-conserving unitary on
system ⊗ weight ⊗ bath, weight energies in `[lo, hi]`, weight state `ρ_W ≥ μ • 1`. -/
theorem mo_weight_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (εW : R → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (ρW : Matrix R R ℂ) (U : Matrix ((σ × R) × ι) ((σ × R) × ι) ℂ)
    {β J lo hi X lamMin μ : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin) (hμ : 0 ≤ μ)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hWeight : (μ : ℂ) • (1 : Matrix R R ℂ) ≤ ρW)
    (hU : U ∈ Matrix.unitaryGroup ((σ × R) × ι) ℂ)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hlo : ∀ r, lo ≤ εW r) (hhi : ∀ r, εW r ≤ hi)
    (hComm : U * Matrix.diagonal (fun x => (moRegisterEnergy ε εW E x : ℂ)) =
      Matrix.diagonal (fun x => (moRegisterEnergy ε εW E x : ℂ)) * U) :
    (Fintype.card R : ℝ) * moExcitedFloor β E G (lamMin * μ) J (hi - lo) X ≤
      moQuantumExcited (G ×ˢ (univ : Finset R)) (U * ((ρS ⊗ₖ ρW) ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  have h := mo_stinespring_excited_population_floor ε εW E G ρS ρW U (w := 0) (X := X) hβ hlamMin
    hμ hLoewner hWeight hU hGround hTop hlo hhi fun y x hyx => by
      rw [mo_energy_conserving_of_commute _ hComm y x hyx, sub_self]
  rwa [zero_add] at h

/-- Full rank of the weight state cannot be dropped. A weight that is a copy of the system
(energies `ε`, range `[min ε, max ε]`) in the pure state `|g₀⟩⟨g₀|`, swapped with the system,
commutes with `H_S + H_W + H_B` (exact energy conservation) and leaves zero excited population
for every `ρ_S`, bath and `β`. -/
theorem mo_pure_weight_reset (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) {g₀ : σ} (hg₀ : g₀ ∈ G) (ρS : Matrix σ σ ℂ) (β : ℝ) :
    moPermUnitary (moAncillaSwap σ ι) ∈ Matrix.unitaryGroup ((σ × σ) × ι) ℂ ∧
      moPermUnitary (moAncillaSwap σ ι) *
          Matrix.diagonal (fun x => (moRegisterEnergy ε ε E x : ℂ)) =
        Matrix.diagonal (fun x => (moRegisterEnergy ε ε E x : ℂ)) *
          moPermUnitary (moAncillaSwap σ ι) ∧
      moQuantumExcited (G ×ˢ (univ : Finset σ))
        (moPermUnitary (moAncillaSwap σ ι) *
          ((ρS ⊗ₖ Matrix.diagonal fun a => if a = g₀ then (1 : ℂ) else 0) ⊗ₖ moBathGibbs β E) *
          (moPermUnitary (moAncillaSwap σ ι))ᴴ) = 0 := by
  refine ⟨mo_perm_unitary_mem _, ?_, ?_⟩
  · ext y x
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : y = moAncillaSwap σ ι x
    · have hE : moRegisterEnergy ε ε E y = moRegisterEnergy ε ε E x := by
        subst h
        simp only [moRegisterEnergy, moAncillaSwap, Equiv.prodCongr_apply, Equiv.prodComm_apply,
          Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap, Equiv.coe_refl, id_eq]
        ring
      rw [hE, mul_comm]
    · simp [moPermUnitary, h]
  · rw [mo_quantum_excited_eq_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyG : y.1.1 ∉ G := by simpa using (mem_filter.1 hy).2
    have hne : y.1.1 ≠ g₀ := fun h => hyG (h ▸ hg₀)
    rw [mo_perm_conj_diag]
    simp [moAncillaSwap, Matrix.kroneckerMap_apply, hne]

end Register

section EigenRanked

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Spectral theorem in matrix form: `V† ρ_S V = diag(λ_s)`, `V = eigenvectorUnitary`. -/
theorem mo_eigen_diagonalize {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian) :
    star (hρ.eigenvectorUnitary : Matrix σ σ ℂ) * ρS * (hρ.eigenvectorUnitary : Matrix σ σ ℂ) =
      Matrix.diagonal (fun s => (hρ.eigenvalues s : ℂ)) := by
  have h := hρ.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at h
  convert h using 1 <;> simp [Function.comp_def]

/-- Round 8's Loewner hypothesis bounds the eigenvalues from below. -/
theorem mo_eigenvalues_ge_of_loewner {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian) {lam : ℝ}
    (hL : (lam : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS) (s : σ) : lam ≤ hρ.eigenvalues s := by
  set V : Matrix σ σ ℂ := (↑hρ.eigenvectorUnitary : Matrix σ σ ℂ) with hV
  have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem hρ.eigenvectorUnitary.2
  have hP := (Matrix.le_iff.1 hL).mul_mul_conjTranspose_same (star V)
  have heq : star V * (ρS - (lam : ℂ) • 1) * (star V)ᴴ =
      Matrix.diagonal (fun s => (hρ.eigenvalues s : ℂ)) - (lam : ℂ) • 1 := by
    rw [← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_sub, Matrix.sub_mul,
      mo_eigen_diagonalize, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV]
  have hd := hP.diag_nonneg (i := s)
  rw [heq] at hd
  have hd' : (0 : ℂ) ≤ ((hρ.eigenvalues s - lam : ℝ) : ℂ) := by
    simpa [Matrix.sub_apply] using hd
  linarith [Complex.zero_le_real.1 hd']

/-- Round 8-style upper Loewner bound bounds the eigenvalues from above. -/
theorem mo_eigenvalues_le_of_loewner {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian) {lam : ℝ}
    (hL : ρS ≤ (lam : ℂ) • (1 : Matrix σ σ ℂ)) (s : σ) : hρ.eigenvalues s ≤ lam := by
  set V : Matrix σ σ ℂ := (↑hρ.eigenvectorUnitary : Matrix σ σ ℂ) with hV
  have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem hρ.eigenvectorUnitary.2
  have hP := (Matrix.le_iff.1 hL).mul_mul_conjTranspose_same (star V)
  have heq : star V * ((lam : ℂ) • 1 - ρS) * (star V)ᴴ =
      (lam : ℂ) • 1 - Matrix.diagonal (fun s => (hρ.eigenvalues s : ℂ)) := by
    rw [← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_sub, Matrix.sub_mul,
      mo_eigen_diagonalize, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV]
  have hd := hP.diag_nonneg (i := s)
  rw [heq] at hd
  have hd' : (0 : ℂ) ≤ ((lam - hρ.eigenvalues s : ℝ) : ℂ) := by
    simpa [Matrix.sub_apply] using hd
  linarith [Complex.zero_le_real.1 hd']

/-- The initial state in the eigenbasis of `ρ_S`:
`ρ_S ⊗ γ_B = (V ⊗ 1) diag(λ_s e^{-βE_b}/Z_B) (V ⊗ 1)†`. -/
theorem mo_eigen_state_eq {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian) (β : ℝ) (E : ι → ℝ) :
    ρS ⊗ₖ moBathGibbs β E =
      ((hρ.eigenvectorUnitary : Matrix σ σ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        Matrix.diagonal (fun x => ((moInitial β hρ.eigenvalues E x : ℝ) : ℂ)) *
        ((hρ.eigenvectorUnitary : Matrix σ σ ℂ) ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ := by
  set V : Matrix σ σ ℂ := (↑hρ.eigenvectorUnitary : Matrix σ σ ℂ) with hV
  have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem hρ.eigenvectorUnitary.2
  have hVV' : V * star V = 1 := Unitary.mul_star_self_of_mem hρ.eigenvectorUnitary.2
  have hρV : ρS = V * Matrix.diagonal (fun s => (hρ.eigenvalues s : ℂ)) * star V := by
    rw [← mo_eigen_diagonalize hρ, ← hV]
    calc ρS = (V * star V) * ρS * (V * star V) := by rw [hVV', Matrix.one_mul, Matrix.mul_one]
      _ = V * (star V * ρS * V) * star V := by simp only [Matrix.mul_assoc]
  have hdiag : Matrix.diagonal (fun s => (hρ.eigenvalues s : ℂ)) ⊗ₖ moBathGibbs β E =
      Matrix.diagonal (fun x => ((moInitial β hρ.eigenvalues E x : ℝ) : ℂ)) := by
    rw [moBathGibbs, Matrix.diagonal_kronecker_diagonal]
    congr 1
    ext x
    simp [moInitial]
  have hγ : moBathGibbs β E = 1 * moBathGibbs β E * 1 := by
    rw [Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← hdiag,
    ← Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hρV, hγ, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

/-- Excited population of `W diag(d) W†`: `Σ_{y ∉ G} Σ_x d_x |W_yx|²`. -/
theorem mo_quantum_excited_diag_conj (G : Finset σ) (W : Matrix (σ × ι) (σ × ι) ℂ)
    (d : σ × ι → ℝ) :
    moQuantumExcited G (W * Matrix.diagonal (fun x => (d x : ℂ)) * Wᴴ) =
      ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), ∑ x, d x * moUnitaryTransition W y x := by
  rw [mo_quantum_excited_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have key : W y x * (d x : ℂ) * star (W y x) =
      ((d x * Complex.normSq (W y x) : ℝ) : ℂ) := by
    rw [mul_right_comm, show W y x * star (W y x) = (Complex.normSq (W y x) : ℂ) from
      Complex.mul_conj _]
    push_cast
    ring
  rw [key, Complex.ofReal_re]
  rfl

omit [DecidableEq σ] in
/-- The work cap survives the change to the eigenbasis of `ρ_S` for outputs in the ground
space: `(U (V ⊗ 1))_yx ≠ 0` with `y.1 ∈ G` forces `E_y ≤ E_x + J + w`. -/
theorem mo_eigen_frame_cap (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {U : Matrix (σ × ι) (σ × ι) ℂ} (V : Matrix σ σ ℂ) {J w : ℝ}
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    ∀ y x, (U * (V ⊗ₖ (1 : Matrix ι ι ℂ))) y x ≠ 0 → y.1 ∈ G → E y.2 ≤ E x.2 + J + w := by
  intro y x hyx hyG
  by_contra hlt
  apply hyx
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.2 = x.2
  · have hU0 : U y k = 0 := by
      by_contra hne
      have h := hWork y k hne
      unfold moJointEnergy at h
      rw [hGround _ hyG, hk] at h
      exact hlt (by linarith [hTop k.1])
    simp [hU0]
  · simp [Matrix.kroneckerMap_apply, hk]

/-- Round 5's probability-ranked capacity argument under a cap stated only for outputs in the
ground space: `P_yx ≠ 0`, `y.1 ∈ G` imply `E_y ≤ E_x + J + w`. -/
theorem mo_ranked_floor_of_ground_cap [Nonempty ι] (E : ι → ℝ) (lam : σ → ℝ) (G : Finset σ)
    (P : Matrix (σ × ι) (σ × ι) ℝ) {β J w X lamMin lamMax : ℝ}
    (hβ : 0 < β) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hlamMax : ∀ s, lam s ≤ lamMax)
    (hn : ∀ y x, 0 ≤ P y x) (hrow : ∀ y, ∑ x, P y x = 1) (hcol : ∀ x, ∑ y, P y x = 1)
    (hCap : ∀ y x, P y x ≠ 0 → y.1 ∈ G → E y.2 ≤ E x.2 + J + w) :
    lamMin * Real.exp (-β * X) / moBathPartition β E *
        (((moRankedSet β lam E lamMin X).card : ℝ) -
          (G.card : ℝ) * moBathCount E (X + (J + Real.log (lamMax / lamMin) / β) + w)) ≤
      moFinalExcited β lam E G P := by
  have hZ := moBathPartition_pos β E
  set Q := moRankedSet β lam E lamMin X with hQ
  set ξX := X + (J + Real.log (lamMax / lamMin) / β) + w with hξX
  let Gs : Finset (σ × ι) := G ×ˢ univ.filter (fun b => E b ≤ ξX)
  have hinit : ∀ x, 0 ≤ moInitial β lam E x := fun x =>
    mul_nonneg (hlamMin.le.trans (hlam _)) (div_nonneg (Real.exp_pos _).le hZ.le)
  let p' : σ × ι → ℝ := fun x => if x ∈ Q then moInitial β lam E x else 0
  have hp' : ∀ x, 0 ≤ p' x := fun x => by
    simp only [p']
    split_ifs
    exacts [hinit x, le_rfl]
  have hp'le : ∀ x, p' x ≤ moInitial β lam E x := fun x => by
    simp only [p']
    split_ifs
    exacts [le_rfl, hinit x]
  have hm : 0 ≤ lamMin * Real.exp (-β * X) / moBathPartition β E := by positivity
  have hc : ∀ i ∈ Q, ∑ j, P j i = 1 := fun i _ => hcol i
  have hr : ∀ j ∈ Gs, ∑ i ∈ Q, P j i ≤ 1 := fun j _ =>
    (hrow j) ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ Q) (fun i _ _ => hn j i)
  have hs : ∀ i ∈ Q, lamMin * Real.exp (-β * X) / moBathPartition β E ≤ p' i := by
    intro i hi
    simp only [p', hi, ite_true]
    exact (mem_filter.1 hi).2
  have hfloor := cooling_support_population_floor Q Gs P p' hn hp' hc hr hm hs
  have hcardG : (Gs.card : ℝ) = G.card * moBathCount E ξX := by
    simp [Gs, Finset.card_product, moBathCount]
  rw [hcardG] at hfloor
  refine hfloor.trans ?_
  have hvanish : ∀ j ∈ Gsᶜ, j.1 ∈ G → ∑ i, p' i * P j i = 0 := by
    intro j hj hjG
    apply Finset.sum_eq_zero
    intro i _
    by_cases hiQ : i ∈ Q
    · have hzero : P j i = 0 := by
        by_contra hne
        have hW := hCap j i hne hjG
        have hEi := mo_ranked_bath_energy_le hβ hlamMin hlam hlamMax hiQ
        have hjE : ¬ E j.2 ≤ ξX := by
          intro h
          exact (mem_compl.1 hj) (mem_product.2 ⟨hjG, by simp [h]⟩)
        exact hjE (by rw [hξX]; linarith)
      simp [hzero]
    · simp [p', hiQ]
  calc ∑ j ∈ Gsᶜ, ∑ i, p' i * P j i
      = ∑ j ∈ Gsᶜ.filter (fun j : σ × ι => j.1 ∉ G), ∑ i, p' i * P j i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        split_ifs with h
        · exact hvanish j hj h
        · rfl
    _ ≤ ∑ j ∈ univ.filter (fun j : σ × ι => j.1 ∉ G), ∑ i, p' i * P j i :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
          (fun j _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (hp' i) (hn j i))
    _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hp'le i) (hn j i)

/-- The paper's probability-ranked floor for coherent initial states: with `λ_s` the eigenvalues
of `ρ_S`, `λ_min ≤ λ_s ≤ λ_max`, the final excited population of any unitary protocol with work
cap `w` is at least `λ_min e^{-βX}/Z_B · (|Q_X| - g N(X + ξ))`,
`ξ = J + T ln(λ_max/λ_min) + w` (arXiv v4 eqs. (47), (80)–(85)). -/
theorem mo_eigen_ranked_excited_population_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian)
    (U : Matrix (σ × ι) (σ × ι) ℂ) {β J w X lamMin lamMax : ℝ}
    (hβ : 0 < β) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ hρ.eigenvalues s)
    (hlamMax : ∀ s, hρ.eigenvalues s ≤ lamMax) (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    lamMin * Real.exp (-β * X) / moBathPartition β E *
        (((moRankedSet β hρ.eigenvalues E lamMin X).card : ℝ) -
          (G.card : ℝ) * moBathCount E (X + (J + Real.log (lamMax / lamMin) / β) + w)) ≤
      moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  set V : Matrix σ σ ℂ := (↑hρ.eigenvectorUnitary : Matrix σ σ ℂ) with hV
  set W := U * (V ⊗ₖ (1 : Matrix ι ι ℂ)) with hW
  have hWmem : W ∈ Matrix.unitaryGroup (σ × ι) ℂ :=
    Submonoid.mul_mem _ hU (Matrix.kronecker_mem_unitary hρ.eigenvectorUnitary.2 (one_mem _))
  have hconj : U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ =
      W * Matrix.diagonal (fun x => ((moInitial β hρ.eigenvalues E x : ℝ) : ℂ)) * Wᴴ := by
    rw [mo_eigen_state_eq hρ β E, ← hV, hW, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨hn, hrow, hcol⟩ := mo_unitary_transition_stochastic hWmem
  rw [hconj, mo_quantum_excited_diag_conj]
  exact mo_ranked_floor_of_ground_cap E hρ.eigenvalues G (moUnitaryTransition W) hβ hlamMin hlam
    hlamMax hn hrow hcol fun y x hyx hyG =>
      mo_eigen_frame_cap ε E G V hGround hTop hWork y x
        (fun h0 => hyx (by simp [moUnitaryTransition, hW, h0])) hyG

/-- The `d N(X)` form with the paper's shift for coherent initial states: `moExcitedFloor` with
`J` replaced by `J + T ln(λ_max/λ_min)`, `λ` the eigenvalues of `ρ_S`. -/
theorem mo_eigen_ranked_excited_floor [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian)
    (U : Matrix (σ × ι) (σ × ι) ℂ) {β J w X lamMin lamMax : ℝ}
    (hβ : 0 < β) (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ hρ.eigenvalues s)
    (hlamMax : ∀ s, hρ.eigenvalues s ≤ lamMax) (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w) :
    moExcitedFloor β E G lamMin (J + Real.log (lamMax / lamMin) / β) w X ≤
      moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) := by
  have hZ := moBathPartition_pos β E
  refine le_trans ?_ (mo_eigen_ranked_excited_population_floor ε E G hρ U (X := X) hβ hlamMin hlam
    hlamMax hU hGround hTop hWork)
  unfold moExcitedFloor
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mo_ranked_card_ge hβ.le hlamMin.le hlam) _)
    (by positivity)

/-- Final-temperature bound with the paper's shift for coherent initial states. -/
theorem mo_eigen_ranked_final_temperature_lower_bound [Nonempty ι]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) {ρS : Matrix σ σ ℂ} (hρ : ρS.IsHermitian)
    (U : Matrix (σ × ι) (σ × ι) ℂ) {β Δ J w X lamMin lamMax T' : ℝ}
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hlam : ∀ s, lamMin ≤ hρ.eigenvalues s) (hlamMax : ∀ s, hρ.eigenvalues s ≤ lamMax)
    (hU : U ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x ≤ w)
    (hFinal : moQuantumExcited G (U * (ρS ⊗ₖ moBathGibbs β E) * Uᴴ) = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin (J + Real.log (lamMax / lamMin) / β) w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) /
      (G.card * moExcitedFloor β E G lamMin (J + Real.log (lamMax / lamMin) / β) w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_eigen_ranked_excited_floor ε E G hρ U hβ hlamMin hlam hlamMax hU hGround hTop
      hWork).trans hFinal.le)).2

end EigenRanked

end Coelestis.Thermodynamics
