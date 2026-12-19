import Coelestis.CondensedMatter.OneHoleSaturatedSpinSector
import Coelestis.CondensedMatter.OneHoleCARProjection

/-!
# CD-11 · Nagaoka's theorem for one hole at U = ∞ (Tasaki form)

Theory: the Hubbard model with infinite on-site repulsion and exactly one
hole. Its Hamiltonian is the hopping operator projected to states without
double occupancy. With the hopping sign of Tasaki's formulation, the ground
state in each fixed-magnetization sector is unique and has maximal total spin.

Setting: finitely many sites `Fin sites`, spin orbitals `Fin modes`, and a
labelling `e : Fin modes ≃ Fin sites × Bool` (site, spin bit; `true` is the
spin counted by `oneHoleDownCount`). The orbitals are ordered site by site
(`horder`). The fermion operators are the finite CAR matrices of lean_dft
(`cre`, `ann`). The hopping operator is

  `hubbardHopping e T = ∑_{p,q : site p ≠ site q, spin p = spin q} T (site p) (site q) c†_p c_q`,

and `nagaokaHamiltonian e T = P (hubbardHopping e T) P` with `P` the
projection to occupations with one electron on every site but one
(`oneHoleCARProjector`). One-hole configurations `⟨i, σ⟩` (hole at `i`, spin
bits on the other sites) give occupation sets `oneHoleOccupation e ⟨i, σ⟩`.
A real amplitude `v` on the sector with `r` spins `true` gives the CAR vector
`nagaokaState e v`, with basis phase `(-1)^i` at hole `i`.

What this module proves:
* `nagaoka_hamiltonian_entry` (the missing lemma): summing the single-term
  projection `oneHoleCAR_projected_hop_entry` over all hops, the matrix of the
  projected Hubbard hopping between one-hole configurations, in the gauge
  `(-1)^hole`, is minus the configuration hopping matrix
  `oneHoleConfigWeight T` used by the saturation theorem.
* `nagaoka_state_energy`, `nagaoka_state_norm_sq`: the CAR expectation of the
  projected Hamiltonian in `nagaokaState e v` is `−∑ₓ∑ᵧ W(x,y) vₓ vᵧ`, and the
  CAR norm is `∑ₓ vₓ²`.
* `nagaoka_one_hole_ground_state` (headline): assume `T` symmetric,
  nonnegative, zero on the diagonal, the site graph `T > 0` connected, and the
  fixed-population configuration graph connected (Tasaki's connectivity
  condition, kept as a hypothesis). Then there are `k` and a positive site
  vector `p` with `T p = k p` such that for every real amplitude `v` on the
  sector, the CAR energy `E = ⟨ψ, P H P ψ⟩` of `ψ = nagaokaState e v` is real,
  `E ≥ −k ‖ψ‖²`, equality holds exactly when `v` is a real multiple of the lift
  of `p` (so the real ground state of the sector is unique up to a factor),
  and every minimizer has total spin `S(S+1)` with `S = N/2` on each spin
  fiber (`N` occupied sites), i.e. maximal total spin.

Assumptions (explicit hypotheses): `horder` (site-major orbital order);
`T i j = T j i`, `0 ≤ T i j`, `T i i = 0`; connectivity of the site graph and
of the configuration graph in the sector; the sector is nonempty. The sign
convention is Tasaki's `H = +∑ T c†c` with `T ≥ 0` (equivalently `t ≤ 0` in
`−t ∑ c†c`); the one-hole sign reduction needs no bipartiteness.

Proof sketch: expand `P H P` into single hop terms and apply
`oneHoleCAR_projected_hop_entry`; for a pair of configurations, the only hop
that survives moves the electron of the target hole site into the source hole
with its spin, which is `oneHoleSpinHop`. Its coefficient is `−T`. The energy
and norm identities are reindexing of finite sums using injectivity of the
occupation map. The headline is `oneHole_connected_sector_saturated_spin`
rewritten through these identities.

Catalogue: CD-11 (crosslisted CD-49.1). Drafts used: OneHoleCARProjection,
OneHoleSaturatedSpinSector, OneHoleSectorGroundRay and their imports.

Not covered: complex amplitudes (uniqueness is stated among real amplitudes in
the hole gauge, i.e. up to a real factor); identification of the fiber spin
operator `totalSpinSq` with the CAR total-spin operator; vectors outside the
one-hole, fixed-population subspace; the connectivity condition for specific
lattices (only `OneHoleCompleteGraph` proves it, for complete graphs); and the
thermodynamic or many-hole statements.
-/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.CondensedMatter

open QM.ManyBody

variable {sites modes : ℕ}

/-- The site of a spin orbital. -/
def nagaokaSite (e : Fin modes ≃ Fin sites × Bool) (m : Fin modes) : Fin sites := (e m).1

/-- The Hubbard hopping operator in Tasaki form:
`∑ T (site p) (site q) c†_p c_q` over distinct sites and equal spins. -/
noncomputable def hubbardHopping (e : Fin modes ≃ Fin sites × Bool)
    (T : Fin sites → Fin sites → ℝ) : FockOp modes := by
  classical
  exact ∑ p, ∑ q, (if (e p).1 ≠ (e q).1 ∧ (e p).2 = (e q).2 then (T (e p).1 (e q).1 : ℂ)
    else 0) • (cre p * ann q)

/-- The U = ∞ one-hole Hamiltonian: hopping projected to one-hole states. -/
noncomputable def nagaokaHamiltonian (e : Fin modes ≃ Fin sites × Bool)
    (T : Fin sites → Fin sites → ℝ) : FockOp modes :=
  oneHoleCARProjector (nagaokaSite e) * hubbardHopping e T * oneHoleCARProjector (nagaokaSite e)

/-- The occupied spin orbitals of a one-hole configuration. -/
noncomputable def oneHoleOccupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) : Finset (Fin modes) := by
  classical
  exact Finset.univ.filter (fun m => ∃ h : (e m).1 ≠ x.1, x.2 ⟨(e m).1, h⟩ = (e m).2)

/-- The CAR vector of a real sector amplitude, with phase `(-1)^hole`. -/
noncomputable def nagaokaState (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) : Finset (Fin modes) → ℂ := by
  classical
  exact fun s => ∑ x, if oneHoleOccupation e ⟨x.1, x.2.val⟩ = s then
    (-1 : ℂ) ^ (x.1 : ℕ) * (v x : ℂ) else 0

theorem mem_oneHoleOccupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) (m : Fin modes) :
    m ∈ oneHoleOccupation e x ↔ ∃ h : (e m).1 ≠ x.1, x.2 ⟨(e m).1, h⟩ = (e m).2 := by
  classical
  unfold oneHoleOccupation
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem symm_mem_oneHoleOccupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) (k : Fin sites) (hk : k ≠ x.1) :
    e.symm (k, x.2 ⟨k, hk⟩) ∈ oneHoleOccupation e x := by
  rw [mem_oneHoleOccupation]
  refine ⟨by simpa using hk, ?_⟩
  simp

/-- A configuration has no double occupancy and exactly the hole `x.1`. -/
theorem oneHoleOccupation_occupation (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) :
    OneHoleCAROccupation (nagaokaSite e) x.1 (oneHoleOccupation e x) := by
  classical
  constructor
  · intro a ha b hb hab
    rw [Finset.mem_coe, mem_oneHoleOccupation] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    change (e a).1 = (e b).1 at hab
    have hsub : (⟨(e a).1, ha1⟩ : {j : Fin sites // j ≠ x.1}) = ⟨(e b).1, hb1⟩ :=
      Subtype.ext hab
    apply e.injective
    apply Prod.ext hab
    rw [← ha2, ← hb2, hsub]
  · ext k
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨h, _⟩ := (mem_oneHoleOccupation e x m).1 hm
      exact h
    · intro hk
      exact ⟨_, symm_mem_oneHoleOccupation e x k hk, by simp [nagaokaSite]⟩

private theorem oneHoleCAR_hole_unique {site : Fin modes → Fin sites} {a b : Fin sites}
    {s : Finset (Fin modes)} (ha : OneHoleCAROccupation site a s)
    (hb : OneHoleCAROccupation site b s) : a = b := by
  by_contra hne
  have hmem : a ∈ s.image site := by
    rw [hb.2]
    simp [hne]
  rw [ha.2] at hmem
  simp at hmem

/-- Distinct configurations have distinct occupation sets. -/
theorem oneHoleOccupation_injective (e : Fin modes ≃ Fin sites × Bool) :
    Function.Injective (oneHoleOccupation e) := by
  rintro ⟨i, σ⟩ ⟨j, τ⟩ h
  have h2 : OneHoleCAROccupation (nagaokaSite e) j (oneHoleOccupation e ⟨i, σ⟩) := by
    rw [h]
    exact oneHoleOccupation_occupation e ⟨j, τ⟩
  have hij : i = j := oneHoleCAR_hole_unique (oneHoleOccupation_occupation e ⟨i, σ⟩) h2
  subst hij
  have hστ : σ = τ := by
    funext k
    have hm := symm_mem_oneHoleOccupation e ⟨i, σ⟩ k.1 k.2
    rw [h, mem_oneHoleOccupation] at hm
    obtain ⟨_, hk⟩ := hm
    simpa using hk.symm
  rw [hστ]

private theorem oneHoleSpinHop_apply {ι : Type*} [DecidableEq ι] (i j : ι)
    (σ : oneHoleSpinConfig i) (k : ι) (hk : k ≠ j) (hk' : Equiv.swap i j k ≠ i) :
    oneHoleSpinHop i j σ ⟨k, hk⟩ = σ ⟨Equiv.swap i j k, hk'⟩ := by
  simp only [oneHoleSpinHop, oneHoleOccupiedSwap, Function.comp_apply]
  congr 1

/-- Moving the electron at site `j` into the hole with its spin gives the
occupation of the hopped configuration. -/
theorem oneHoleOccupation_hop (e : Fin modes ≃ Fin sites × Bool)
    (x : (i : Fin sites) × oneHoleSpinConfig i) (j : Fin sites) (hj : j ≠ x.1) :
    insert (e.symm (x.1, x.2 ⟨j, hj⟩))
        ((oneHoleOccupation e x).erase (e.symm (j, x.2 ⟨j, hj⟩))) =
      oneHoleOccupation e ⟨j, oneHoleSpinHop x.1 j x.2⟩ := by
  classical
  obtain ⟨i, σ⟩ := x
  change j ≠ i at hj
  ext m
  obtain ⟨⟨k, b⟩, rfl⟩ := e.symm.surjective m
  simp only [Finset.mem_insert, Finset.mem_erase, mem_oneHoleOccupation,
    Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ne_eq]
  by_cases hki : k = i
  · subst hki
    have hsw : Equiv.swap k j k = j := Equiv.swap_apply_left k j
    have hkj : k ≠ j := fun h => hj h.symm
    have hval : oneHoleSpinHop k j σ ⟨k, hkj⟩ = σ ⟨j, hj⟩ := by
      rw [oneHoleSpinHop_apply k j σ k hkj (by rw [hsw]; exact hj)]
      congr 1
      exact Subtype.ext hsw
    constructor
    · intro h
      rcases h with ⟨-, hb⟩ | ⟨-, hne, -⟩
      · exact ⟨hkj, hval.trans hb.symm⟩
      · exact (hne rfl).elim
    · rintro ⟨_hk, hb⟩
      exact Or.inl ⟨rfl, hb.symm.trans hval⟩
  · by_cases hkj : k = j
    · subst hkj
      constructor
      · intro h
        rcases h with ⟨hk, -⟩ | ⟨hne, _hk, hb⟩
        · exact (hki hk).elim
        · exact (hne ⟨rfl, hb.symm⟩).elim
      · rintro ⟨h, -⟩
        exact (h rfl).elim
    · have hsw : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
      have hval : oneHoleSpinHop i j σ ⟨k, hkj⟩ = σ ⟨k, hki⟩ := by
        rw [oneHoleSpinHop_apply i j σ k hkj (by rw [hsw]; exact hki)]
        congr 1
        exact Subtype.ext hsw
      constructor
      · intro h
        rcases h with ⟨hk, -⟩ | ⟨-, _hk, hb⟩
        · exact (hki hk).elim
        · exact ⟨hkj, hval.trans hb⟩
      · rintro ⟨_hk, hb⟩
        exact Or.inr ⟨fun h => hkj h.1, hki, hval.symm.trans hb⟩

private theorem gauge_sq (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Projected hopping in the hole gauge.** Between one-hole
configurations, the U = ∞ Hubbard Hamiltonian in the gauge `(-1)^hole` is
minus the configuration hopping matrix of the saturation theorem. -/
theorem nagaoka_hamiltonian_entry (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) (x y : (i : Fin sites) × oneHoleSpinConfig i) :
    (-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) *
        nagaokaHamiltonian e T (oneHoleOccupation e y) (oneHoleOccupation e x) =
      -(oneHoleConfigWeight T x y : ℂ) := by
  classical
  let site := nagaokaSite e
  let s := oneHoleOccupation e x
  let u := oneHoleOccupation e y
  have hs : OneHoleCAROccupation site x.1 s := oneHoleOccupation_occupation e x
  have hu : OneHoleCAROccupation site y.1 u := oneHoleOccupation_occupation e y
  have horder' : ∀ a b, site a < site b → a < b := horder
  let coef : Fin modes → Fin modes → ℂ := fun p q =>
    if (e p).1 ≠ (e q).1 ∧ (e p).2 = (e q).2 then (T (e p).1 (e q).1 : ℂ) else 0
  let P := oneHoleCARProjector site
  -- condition under which a single hop survives
  let C : Fin modes → Fin modes → Prop := fun p q =>
    site p ≠ site q ∧ (e p).2 = (e q).2 ∧ q ∈ s ∧ site p = x.1 ∧ u = insert p (s.erase q)
  have hexp : nagaokaHamiltonian e T u s = ∑ p, ∑ q, coef p q * (P * (cre p * ann q) * P) u s := by
    change (P * hubbardHopping e T * P) u s = _
    unfold hubbardHopping
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  -- the hole of a surviving target
  have hhole (p q : Fin modes) (hq : q ∈ s) (hp : site p = x.1)
      (hu' : u = insert p (s.erase q)) : site q = y.1 := by
    have hmove := oneHoleCAR_move_occupation site x.1 s p q hs hq hp
    rw [← hu'] at hmove
    exact oneHoleCAR_hole_unique hmove hu
  have hterm (p q : Fin modes) :
      (-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) * (coef p q * (P * (cre p * ann q) * P) u s) =
        if C p q then -(T x.1 y.1 : ℂ) else 0 := by
    by_cases hcoef : (e p).1 ≠ (e q).1 ∧ (e p).2 = (e q).2
    · have hoff : site p ≠ site q := hcoef.1
      have hentry := oneHoleCAR_projected_hop_entry site horder' x.1 s u p q hs hoff
      have hG := gauge_sq (site q : ℕ)
      have hX : (P * (cre p * ann q) * P) u s =
          ((-1 : ℂ) ^ (site q : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ)) *
            (if q ∈ s ∧ site p = x.1 ∧ u = insert p (s.erase q) then -1 else 0) := by
        have hG' := gauge_sq (x.1 : ℕ)
        linear_combination ((-1 : ℂ) ^ (site q : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ)) * hentry -
          (P * (cre p * ann q) * P) u s *
            ((-1 : ℂ) ^ (x.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) * hG + hG')
      simp only [coef, if_pos hcoef]
      by_cases hc : q ∈ s ∧ site p = x.1 ∧ u = insert p (s.erase q)
      · obtain ⟨hq, hp, hu'⟩ := hc
        have hqy := hhole p q hq hp hu'
        have hC : C p q := ⟨hoff, hcoef.2, hq, hp, hu'⟩
        rw [if_pos hC, hX, if_pos ⟨hq, hp, hu'⟩]
        change (-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) *
          ((T (site p) (site q) : ℂ) * (((-1 : ℂ) ^ (site q : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ)) * -1)) =
            -(T x.1 y.1 : ℂ)
        rw [hp, hqy]
        have hy := gauge_sq (y.1 : ℕ)
        have hx := gauge_sq (x.1 : ℕ)
        linear_combination (-(T x.1 y.1 : ℂ)) * ((-1 : ℂ) ^ (x.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) * hy +
          hx)
      · have hC : ¬ C p q := fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        rw [if_neg hC, hX, if_neg hc]
        ring
    · have hC : ¬ C p q := fun h => hcoef ⟨h.1, h.2.1⟩
      simp only [coef, if_neg hcoef, if_neg hC]
      ring
  rw [hexp, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  simp_rw [hterm]
  by_cases hxy : x.1 = y.1
  · -- no surviving hop when the hole does not move
    have hnone (p q : Fin modes) : ¬ C p q := by
      rintro ⟨hoff, -, hq, hp, hu'⟩
      exact hoff (hp.trans (hxy.trans (hhole p q hq hp hu').symm))
    simp only [hnone, if_false, Finset.sum_const_zero]
    have hW : oneHoleConfigWeight T x y = 0 := by
      unfold oneHoleConfigWeight
      split
      · rw [hxy]
        exact hdiag y.1
      · rfl
    rw [hW]
    simp
  · let a : Bool := x.2 ⟨y.1, fun h => hxy h.symm⟩
    let p₀ := e.symm (x.1, a)
    let q₀ := e.symm (y.1, a)
    have hq₀ : q₀ ∈ s := symm_mem_oneHoleOccupation e x y.1 (fun h => hxy h.symm)
    have hmove : insert p₀ (s.erase q₀) =
        oneHoleOccupation e ⟨y.1, oneHoleSpinHop x.1 y.1 x.2⟩ :=
      oneHoleOccupation_hop e x y.1 (fun h => hxy h.symm)
    have hyiff : u = oneHoleOccupation e ⟨y.1, oneHoleSpinHop x.1 y.1 x.2⟩ ↔
        y.2 = oneHoleSpinHop x.1 y.1 x.2 := by
      constructor
      · intro h
        have := oneHoleOccupation_injective e h
        exact eq_of_heq (Sigma.ext_iff.mp this).2
      · intro h
        change oneHoleOccupation e y = _
        rw [← h]
    have hCiff (p q : Fin modes) :
        C p q ↔ (p = p₀ ∧ q = q₀ ∧ y.2 = oneHoleSpinHop x.1 y.1 x.2) := by
      constructor
      · rintro ⟨hoff, hspin, hq, hp, hu'⟩
        have hqy := hhole p q hq hp hu'
        obtain ⟨hqx, hqs⟩ := (mem_oneHoleOccupation e x q).1 hq
        have hqe : e q = (y.1, a) := by
          apply Prod.ext hqy
          rw [← hqs]
          exact congrArg x.2 (Subtype.ext hqy)
        have hsq : (e q).2 = a := by rw [hqe]
        have hpe : e p = (x.1, a) := Prod.ext hp (hspin.trans hsq)
        have hpp : p = p₀ := e.eq_symm_apply.mpr hpe
        have hqq : q = q₀ := e.eq_symm_apply.mpr hqe
        subst hpp hqq
        exact ⟨rfl, rfl, hyiff.1 (hu'.trans hmove)⟩
      · rintro ⟨rfl, rfl, hy⟩
        refine ⟨?_, ?_, hq₀, ?_, ?_⟩
        · change (e (e.symm (x.1, a))).1 ≠ (e (e.symm (y.1, a))).1
          simpa using hxy
        · change (e (e.symm (x.1, a))).2 = (e (e.symm (y.1, a))).2
          simp
        · change (e (e.symm (x.1, a))).1 = x.1
          simp
        · rw [hmove]
          exact hyiff.2 hy
    have hsum : (∑ p, ∑ q, if C p q then -(T x.1 y.1 : ℂ) else 0) =
        ∑ p, ∑ q, if q = q₀ then (if p = p₀ then
          (if y.2 = oneHoleSpinHop x.1 y.1 x.2 then -(T x.1 y.1 : ℂ) else 0) else 0) else 0 := by
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      rw [if_congr (hCiff p q) rfl rfl]
      by_cases hp : p = p₀ <;> by_cases hq : q = q₀ <;> simp [hp, hq]
    rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold oneHoleConfigWeight
    split_ifs <;> simp

private theorem sum_pushforward {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [NonUnitalNonAssocSemiring R] (o : α → β) (c : α → R) (G : β → R) :
    ∑ s, (∑ x, if o x = s then c x else 0) * G s = ∑ x, c x * G (o x) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- **Energy of a sector state.** The CAR expectation of the projected
Hamiltonian is minus the configuration quadratic form. -/
theorem nagaoka_state_energy (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) {r : ℕ} (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    star (nagaokaState e v) ⬝ᵥ (nagaokaHamiltonian e T *ᵥ nagaokaState e v) =
      -((∑ x, ∑ y, oneHoleSectorWeight T x y * v x * v y : ℝ) : ℂ) := by
  classical
  let o : OneHoleDownSector (ι := Fin sites) r → Finset (Fin modes) :=
    fun x => oneHoleOccupation e ⟨x.1, x.2.val⟩
  let c : OneHoleDownSector (ι := Fin sites) r → ℂ := fun x => (-1 : ℂ) ^ (x.1 : ℕ) * (v x : ℂ)
  have hψ : nagaokaState e v = fun s => ∑ x, if o x = s then c x else 0 := by
    funext s
    unfold nagaokaState
    congr 1
  have hstar : star (nagaokaState e v) = fun s => ∑ x, if o x = s then c x else 0 := by
    rw [hψ]
    funext s
    simp only [Pi.star_apply, star_sum]
    congr 1
    funext x
    split_ifs
    · simp [c, star_pow, Complex.conj_ofReal]
    · simp
  have hH (t : Finset (Fin modes)) :
      (nagaokaHamiltonian e T *ᵥ nagaokaState e v) t =
        ∑ x, c x * nagaokaHamiltonian e T t (o x) := by
    rw [Matrix.mulVec, dotProduct, hψ]
    simp_rw [mul_comm (nagaokaHamiltonian e T t _)]
    exact sum_pushforward o c (fun s => nagaokaHamiltonian e T t s)
  rw [dotProduct, hstar]
  simp_rw [hH]
  rw [sum_pushforward o c (fun t => ∑ x, c x * nagaokaHamiltonian e T t (o x))]
  have hent (x y : OneHoleDownSector (ι := Fin sites) r) :
      c y * (c x * nagaokaHamiltonian e T (o y) (o x)) =
        -((oneHoleSectorWeight T x y * v x * v y : ℝ) : ℂ) := by
    have h := nagaoka_hamiltonian_entry e horder T hdiag ⟨x.1, x.2.val⟩ ⟨y.1, y.2.val⟩
    change (-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) * nagaokaHamiltonian e T (o y) (o x) =
      -(oneHoleSectorWeight T x y : ℂ) at h
    simp only [c]
    push_cast
    linear_combination ((v x : ℂ) * (v y : ℂ)) * h
  simp_rw [Finset.mul_sum, hent]
  rw [Finset.sum_comm]
  push_cast
  simp only [Finset.sum_neg_distrib]

/-- **Norm of a sector state.** The CAR norm is the norm of the amplitude. -/
theorem nagaoka_state_norm_sq (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    ∑ s, ‖nagaokaState e v s‖ ^ 2 = ∑ x, v x ^ 2 := by
  classical
  let o : OneHoleDownSector (ι := Fin sites) r → Finset (Fin modes) :=
    fun x => oneHoleOccupation e ⟨x.1, x.2.val⟩
  have ho : Function.Injective o := by
    intro x y h
    have h' := oneHoleOccupation_injective e h
    rcases x with ⟨i, σ, hσ⟩
    rcases y with ⟨j, τ, hτ⟩
    simp only [Sigma.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    have : σ = τ := eq_of_heq h2
    subst this
    rfl
  have hpt (s : Finset (Fin modes)) :
      ‖nagaokaState e v s‖ ^ 2 = ∑ x, if o x = s then v x ^ 2 else 0 := by
    unfold nagaokaState
    by_cases hex : ∃ x, o x = s
    · obtain ⟨x₀, hx₀⟩ := hex
      have hone (f : OneHoleDownSector (ι := Fin sites) r → ℂ) :
          (∑ x, if o x = s then f x else 0) = f x₀ := by
        rw [Finset.sum_eq_single x₀]
        · rw [if_pos hx₀]
        · intro x _ hx
          rw [if_neg (fun h => hx (ho (h.trans hx₀.symm)))]
        · simp
      have hone' : (∑ x, if o x = s then v x ^ 2 else 0) = v x₀ ^ 2 := by
        rw [Finset.sum_eq_single x₀]
        · rw [if_pos hx₀]
        · intro x _ hx
          rw [if_neg (fun h => hx (ho (h.trans hx₀.symm)))]
        · simp
      change ‖∑ x, if o x = s then (-1 : ℂ) ^ (x.1 : ℕ) * (v x : ℂ) else 0‖ ^ 2 = _
      rw [hone, hone', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · push Not at hex
      change ‖∑ x, if o x = s then (-1 : ℂ) ^ (x.1 : ℕ) * (v x : ℂ) else 0‖ ^ 2 = _
      simp [hex]
  simp_rw [hpt]
  simpa using sum_pushforward o (fun x => v x ^ 2) (fun _ => (1 : ℝ))

/-- **Nagaoka's theorem, one hole at U = ∞ (Tasaki form).** In a connected
fixed-population sector, the real ground state of the projected Hubbard
hopping is unique up to a factor, has energy `−k‖ψ‖²` with `k` the Perron
eigenvalue of `T`, and has maximal total spin on every spin fiber. -/
theorem nagaoka_one_hole_ground_state (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hsym : ∀ i j, T i j = T j i) (hnonneg : ∀ i j, 0 ≤ T i j) (hdiag : ∀ i, T i i = 0)
    [Nonempty (Fin sites)] (N r : ℕ) [Nonempty (OneHoleDownSector (ι := Fin sites) r)]
    (enum : ∀ i : Fin sites, Fin N ≃ {j : Fin sites // j ≠ i})
    (hsite : ∀ i j, Relation.ReflTransGen (fun a b => 0 < T a b) i j)
    (hconn : ∀ x y : OneHoleDownSector (ι := Fin sites) r,
      Relation.ReflTransGen
        (fun a b : OneHoleDownSector (ι := Fin sites) r =>
          0 < T a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y) :
    ∃ (k : ℝ) (p : Fin sites → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, T i j * p j = k * p i) ∧
      ∀ v : OneHoleDownSector (ι := Fin sites) r → ℝ,
        let ψ := nagaokaState e v
        let E := star ψ ⬝ᵥ (nagaokaHamiltonian e T *ᵥ ψ)
        let n := ∑ s, ‖ψ s‖ ^ 2
        E.im = 0 ∧ -k * n ≤ E.re ∧
          (E.re = -k * n ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) ∧
          (E.re = -k * n → ∀ i,
            totalSpinSq (oneHoleFiberAmplitude v i (enum i)) =
              (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • oneHoleFiberAmplitude v i (enum i)) := by
  obtain ⟨k, p, hp, he, hg⟩ :=
    oneHole_connected_sector_saturated_spin N r T enum hsym hnonneg hsite hconn
  refine ⟨k, p, hp, he, fun v => ?_⟩
  intro ψ E n
  have hE : E = -((∑ x, ∑ y, oneHoleSectorWeight T x y * v x * v y : ℝ) : ℂ) :=
    nagaoka_state_energy e horder T hdiag v
  have hn : n = ∑ x, v x ^ 2 := nagaoka_state_norm_sq e v
  have hre : E.re = -(∑ x, ∑ y, oneHoleSectorWeight T x y * v x * v y) := by
    rw [hE, Complex.neg_re, Complex.ofReal_re]
  have hq := hg v
  simp only at hq
  obtain ⟨hle, hiff, hspin⟩ := hq
  have heq : E.re = -k * n ↔
      (∑ x, ∑ y, oneHoleSectorWeight T x y * v x * v y) = k * ∑ x, v x ^ 2 := by
    rw [hre, hn]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, heq.trans hiff, fun h => hspin (heq.1 h)⟩
  · rw [hE, Complex.neg_im, Complex.ofReal_im, neg_zero]
  · rw [hre, hn]
    linarith

end Coelestis.CondensedMatter
