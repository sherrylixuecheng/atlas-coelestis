import Mathlib
import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Basic

/-!
# CM-26 · Toda lattice: Lax pair and Liouville integrability (finite nonperiodic chain) (proof)

**Setting.** `n` particles of unit mass on a line with positions `qᵢ` and momenta `pᵢ`
(`i = 0, …, n − 1`), coupled only to their nearest neighbours by the exponential (Toda)
interaction, with free ends (nonperiodic, open chain) and all coupling constants normalised
to `1`:

  `H(q, p) = Σᵢ pᵢ²/2 + Σ_{i=0}^{n−2} exp(qᵢ − qᵢ₊₁)`.

Hamilton's equations are `q̇ᵢ = pᵢ`, `ṗᵢ = Fᵢ` with the force
`Fᵢ = exp(qᵢ₋₁ − qᵢ) − exp(qᵢ − qᵢ₊₁)` (absent terms at the two ends are zero).

**Flaschka variables.** We use `aᵢ = ½ exp((qᵢ − qᵢ₊₁)/2)` (`i ≤ n − 2`) and `bᵢ = −pᵢ/2`. The
Lax matrix `L = todaLax q p` is the real symmetric tridiagonal matrix with diagonal `bᵢ` and
off-diagonal entries `L_{i,i+1} = L_{i+1,i} = aᵢ`; `B = todaLaxB q` is the antisymmetric
tridiagonal matrix with `B_{i,i+1} = aᵢ = −B_{i+1,i}`. Other normalisations in the literature
differ from this one by signs and constant factors; the statements below are for this one.

**Results.**
* `todaHamiltonian_eq_trace`: `H = 2 tr L²`.
* `todaPhaseHamiltonian_hasGradientAt`: the gradients of `H` are `∂H/∂p = p` and
  `∂H/∂q = −F`, so `q̇ = p, ṗ = F` are exactly Hamilton's equations for `H`.
* `toda_lax_equation` (Lax pair): along any differentiable solution of `q̇ = p, ṗ = F`,
  `dL/dt = B L − L B`.
* `toda_trace_pow_const`: hence every `tr L(t)^k`, `k ∈ ℕ`, is constant in time.
* `todaTrace_poissonBracket` (involution): for all `m, k` and constants `c, c'`, the canonical
  Poisson bracket (Physlib's `ClassicalMechanics.poissonBracket` on
  `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, points read as `(p, q)`) of
  `c · tr L^(m+1)` and `c' · tr L^(k+1)` vanishes at every phase-space point.
* `todaTrace_gradients_linearIndependent` (functional independence): at every phase-space
  point the phase-space gradients of `c₀ tr L, c₁ tr L², …, c_{n−1} tr Lⁿ` (all `cₖ ≠ 0`) are
  linearly independent.
* `toda_liouvilleIntegrable`: for `n ≥ 2` the Toda Hamiltonian is Liouville integrable on the
  whole phase space in the sense of PhyslibAlpha's `LiouvilleIntegrableOn` (open dense domain,
  smooth integrals, the Hamiltonian among them, pairwise involution, independent gradients),
  with integrals `tr L^(k+1)` for `k ≠ 1` and `H = 2 tr L²` for `k = 1`.

**Not covered.** The periodic Toda lattice. The eigenvalue formulation: conservation of the
spectrum of `L` is only obtained through the conserved power sums `tr Lᵏ` (the passage to the
characteristic polynomial by Newton's identities is not formalised). Existence or uniqueness of
solutions, the converse of the Lax equation (it fixes only the differences `q̇ᵢ − q̇ᵢ₊₁`),
action–angle variables, the Liouville–Arnold theorem itself, Moser's scattering analysis and
Hénon's explicit integrals. For `n = 1` the system is a free particle and `∇H` vanishes at
`p = 0`, so `toda_liouvilleIntegrable` assumes `n ≥ 2`.

**Proof sketch.** Each entry of `L` along a curve has an explicit derivative; the derivative of
`tr L^(k+1)` is `(k+1) tr(Lᵏ L̇)` by the product rule and cyclicity of the trace. Along the
Toda flow `L̇ = [B, L]` entrywise, and `tr(Lᵏ [B, L]) = 0`. For the brackets, the partial
derivatives are `∂L/∂pᵢ = −½ Eᵢᵢ` and `∂L/∂qᵢ = ½ [Eᵢᵢ, B]`, so
`∂ tr L^(k+1)/∂pᵢ = −(k+1)(Lᵏ)ᵢᵢ/2` and `∂ tr L^(k+1)/∂qᵢ = (k+1)[B, Lᵏ]ᵢᵢ/2`; a coordinate-wise
partial-derivative criterion turns these into Fréchet gradients. The bracket reduces to
`Σᵢ (Mᵢᵢ [B, N]ᵢᵢ − Nᵢᵢ [B, M]ᵢᵢ)` with `M, N` powers of `L`. With
`R(N) = N₊ − N₋` (strictly upper minus strictly lower part), `[R(N), L]` has diagonal
`[B, N]ᵢᵢ` and, when `N` commutes with the tridiagonal `L`, off-diagonal entries
`(N_cc − N_rr) B_rc`; then `0 = tr(M [R(N), L])` is exactly the required identity. For
independence, a vanishing combination gives `X = Σ αₖ Lᵏ` (`k < n`) with zero diagonal and
`[B, X]ᵢᵢ = 0`, hence zero first off-diagonal because all `aᵢ > 0`; since `X` commutes with `L`,
induction over the diagonals gives `X = 0`, and the first column of `Lᵏ` (nonzero in row `k`,
zero below it) forces all `αₖ = 0`.

Catalogue: CM-26.
-/

open Matrix

namespace Coelestis.ClassicalMechanics

variable {n : ℕ}

/-- `R(N) = N₊ − N₋`: strictly upper part minus strictly lower part. -/
private def todaUpperMinusLower (N : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c => if r < c then N r c else if c < r then -N r c else 0

variable {L B : Matrix (Fin n) (Fin n) ℝ}

private lemma toda_comm_diag_aux
    (hTri : ∀ r c : Fin n, r.val + 1 < c.val ∨ c.val + 1 < r.val → L r c = 0)
    (hB : ∀ r c : Fin n, B r c =
      if c.val = r.val + 1 then L r c else if r.val = c.val + 1 then -L r c else 0)
    (N : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) :
    (todaUpperMinusLower N * L - L * todaUpperMinusLower N) r r = (B * N - N * B) r r := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hB r l, hB l r]
  simp only [todaUpperMinusLower]
  have hrl : r ≠ l → r.val + 1 ≠ l.val → l.val + 1 ≠ r.val → L r l = 0 ∧ L l r = 0 := by
    intro h1 h2 h3
    have : r.val ≠ l.val := fun h => h1 (Fin.ext h)
    exact ⟨hTri r l (by omega), hTri l r (by omega)⟩
  by_cases h1 : l.val = r.val + 1
  · have h1' : ¬ r.val = l.val + 1 := by omega
    have a : r < l := by rw [Fin.lt_def]; omega
    have b : ¬ l < r := by rw [Fin.lt_def]; omega
    simp only [ite_eq_left h1, ite_eq_right h1', ite_eq_left a, ite_eq_right b]; ring
  by_cases h2 : r.val = l.val + 1
  · have a : l < r := by rw [Fin.lt_def]; omega
    have b : ¬ r < l := by rw [Fin.lt_def]; omega
    simp only [ite_eq_left h2, ite_eq_right h1, ite_eq_left a, ite_eq_right b]; ring
  by_cases h3 : r = l
  · subst h3; simp
  obtain ⟨hz1, hz2⟩ := hrl h3 (by omega) (by omega)
  have h1' : ¬ r.val = l.val + 1 := h2
  simp [hz1, hz2, h1, h2]

private lemma toda_comm_offdiag_aux
    (hTri : ∀ r c : Fin n, r.val + 1 < c.val ∨ c.val + 1 < r.val → L r c = 0)
    (hB : ∀ r c : Fin n, B r c =
      if c.val = r.val + 1 then L r c else if r.val = c.val + 1 then -L r c else 0)
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : N * L = L * N) (r c : Fin n) (hrc : r ≠ c) :
    (todaUpperMinusLower N * L - L * todaUpperMinusLower N) r c = (N c c - N r r) * B r c := by
  have hNrc : (N * L - L * N) r c = 0 := by rw [hN, sub_self]; rfl
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib] at hNrc ⊢
  rcases lt_or_gt_of_ne hrc with hlt | hgt
  · have hBrc : B r c = L r c := by
      rw [hB r c]
      by_cases h : c.val = r.val + 1
      · simp [h]
      · have : ¬ r.val = c.val + 1 := by rw [Fin.lt_def] at hlt; omega
        simp [h, this, hTri r c (by rw [Fin.lt_def] at hlt; omega)]
    have hterm : ∀ l : Fin n, todaUpperMinusLower N r l * L l c - L r l * todaUpperMinusLower N l c =
        (N r l * L l c - L r l * N l c) + (if l = r then -(N r r * L r c) else 0) +
          (if l = c then L r c * N c c else 0) := by
      intro l
      simp only [todaUpperMinusLower]
      rw [Fin.lt_def] at hlt
      rcases lt_trichotomy l.val r.val with h1 | h1 | h1
      · have hl : l ≠ r := fun h => by subst h; omega
        have hl2 : l ≠ c := fun h => by subst h; omega
        have hz : L l c = 0 := hTri l c (by omega)
        have a1 : ¬ r < l := by rw [Fin.lt_def]; omega
        have a2 : l < r := by rw [Fin.lt_def]; omega
        have a3 : l < c := by rw [Fin.lt_def]; omega
        simp [a1, a2, a3, hl, hl2, hz]
      · have hl : l = r := Fin.ext h1
        subst hl
        have hl2 : l ≠ c := fun h => by subst h; omega
        have a3 : l < c := by rw [Fin.lt_def]; omega
        simp [a3, hl2]; ring
      · rcases lt_trichotomy l.val c.val with h2 | h2 | h2
        · have hl : l ≠ r := fun h => by subst h; omega
          have hl2 : l ≠ c := fun h => by subst h; omega
          have a1 : r < l := by rw [Fin.lt_def]; omega
          have a3 : l < c := by rw [Fin.lt_def]; omega
          simp [a1, a3, hl, hl2]
        · have hl : l = c := Fin.ext h2
          subst hl
          have hl2 : l ≠ r := fun h => by subst h; omega
          have a1 : r < l := by rw [Fin.lt_def]; omega
          simp [a1, hl2]
        · have hl : l ≠ r := fun h => by subst h; omega
          have hl2 : l ≠ c := fun h => by subst h; omega
          have hz : L r l = 0 := hTri r l (by omega)
          have a1 : r < l := by rw [Fin.lt_def]; omega
          have a3 : ¬ l < c := by rw [Fin.lt_def]; omega
          have a4 : c < l := by rw [Fin.lt_def]; omega
          simp [a1, a3, a4, hl, hl2, hz]
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hNrc, Finset.sum_ite_eq', Finset.sum_ite_eq', hBrc]
    simp; ring
  · have hBrc : B r c = -L r c := by
      rw [hB r c]
      rw [Fin.lt_def] at hgt
      have h0 : ¬ c.val = r.val + 1 := by omega
      by_cases h : r.val = c.val + 1
      · rw [ite_eq_right h0, ite_eq_left h]
      · simp [h, h0, hTri r c (by omega)]
    have hterm : ∀ l : Fin n, todaUpperMinusLower N r l * L l c - L r l * todaUpperMinusLower N l c =
        -(N r l * L l c - L r l * N l c) + (if l = r then N r r * L r c else 0) -
          (if l = c then L r c * N c c else 0) := by
      intro l
      simp only [todaUpperMinusLower]
      rw [Fin.lt_def] at hgt
      rcases lt_trichotomy l.val c.val with h1 | h1 | h1
      · have hl : l ≠ r := fun h => by subst h; omega
        have hl2 : l ≠ c := fun h => by subst h; omega
        have hz : L r l = 0 := hTri r l (by omega)
        have a1 : ¬ r < l := by rw [Fin.lt_def]; omega
        have a2 : l < r := by rw [Fin.lt_def]; omega
        have a3 : l < c := by rw [Fin.lt_def]; omega
        simp [a1, a2, a3, hl, hl2, hz]
      · have hl : l = c := Fin.ext h1
        subst hl
        have hl2 : l ≠ r := fun h => by subst h; omega
        have a1 : ¬ r < l := by rw [Fin.lt_def]; omega
        have a2 : l < r := by rw [Fin.lt_def]; omega
        simp [a1, a2, hl2]
      · rcases lt_trichotomy l.val r.val with h2 | h2 | h2
        · have hl : l ≠ r := fun h => by subst h; omega
          have hl2 : l ≠ c := fun h => by subst h; omega
          have a1 : ¬ r < l := by rw [Fin.lt_def]; omega
          have a2 : l < r := by rw [Fin.lt_def]; omega
          have a3 : ¬ l < c := by rw [Fin.lt_def]; omega
          have a4 : c < l := by rw [Fin.lt_def]; omega
          simp [a1, a2, a3, a4, hl, hl2]; ring
        · have hl : l = r := Fin.ext h2
          subst hl
          have hl2 : l ≠ c := fun h => by subst h; omega
          have a3 : ¬ l < c := by rw [Fin.lt_def]; omega
          have a4 : c < l := by rw [Fin.lt_def]; omega
          simp [a3, a4, hl2]
        · have hl : l ≠ r := fun h => by subst h; omega
          have hl2 : l ≠ c := fun h => by subst h; omega
          have hz : L l c = 0 := hTri l c (by omega)
          have a1 : r < l := by rw [Fin.lt_def]; omega
          have a3 : ¬ l < c := by rw [Fin.lt_def]; omega
          have a4 : c < l := by rw [Fin.lt_def]; omega
          simp [a1, a3, a4, hl, hl2, hz]
    rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, hNrc, Finset.sum_ite_eq', Finset.sum_ite_eq', hBrc]
    simp; ring


lemma toda_key_trace
    (hTri : ∀ r c : Fin n, r.val + 1 < c.val ∨ c.val + 1 < r.val → L r c = 0)
    (hB : ∀ r c : Fin n, B r c =
      if c.val = r.val + 1 then L r c else if r.val = c.val + 1 then -L r c else 0)
    (M N : Matrix (Fin n) (Fin n) ℝ) (hM : M * L = L * M) (hN : N * L = L * N) :
    ∑ i, (M i i * (B * N - N * B) i i - N i i * (B * M - M * B) i i) = 0 := by
  set R := todaUpperMinusLower N with hR
  have h0 : trace (M * (R * L - L * R)) = 0 := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM, Matrix.mul_assoc L,
      trace_mul_comm (M * R) L, sub_self]
  have hterm : ∀ r c : Fin n, M r c * (R * L - L * R) c r =
      (if c = r then M r r * (B * N - N * B) r r else 0) +
        (M r c * N r r * B c r - N c c * (B c r * M r c)) := by
    intro r c
    by_cases h : c = r
    · subst h
      rw [hR, toda_comm_diag_aux hTri hB N c]; simp; ring
    · rw [hR, toda_comm_offdiag_aux hTri hB N hN c r h]; simp [h]; ring
  have hexp : trace (M * (R * L - L * R)) = ∑ r, M r r * (B * N - N * B) r r +
      (∑ r, N r r * (M * B) r r - ∑ c, N c c * (B * M) c c) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := M)]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => hterm r c]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [h0] at hexp
  have : ∑ i, (M i i * (B * N - N * B) i i - N i i * (B * M - M * B) i i) =
      ∑ r, M r r * (B * N - N * B) r r +
        (∑ r, N r r * (M * B) r r - ∑ c, N c c * (B * M) c c) := by
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  rw [this, ← hexp]

/-! ### Calculus of matrix powers -/

/-- `Σ_{j<k} Aʲ A' A^(k−1−j)`, the derivative of `Aᵏ` in direction `A'`. -/
private noncomputable def todaPowDeriv (A A' : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j ∈ Finset.range k, A ^ j * A' * A ^ (k - 1 - j)

private lemma todaPowDeriv_succ (A A' : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    todaPowDeriv A A' (k + 1) = todaPowDeriv A A' k * A + A ^ k * A' := by
  unfold todaPowDeriv
  rw [Finset.sum_range_succ, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Matrix.mul_assoc _ (A ^ (k - 1 - j)), ← pow_succ]
    congr 2; omega
  · simp

lemma toda_trace_powDeriv (A A' : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    trace (todaPowDeriv A A' (k + 1)) = (k + 1) * trace (A ^ k * A') := by
  unfold todaPowDeriv
  rw [trace_sum]
  have : ∀ j ∈ Finset.range (k + 1),
      trace (A ^ j * A' * A ^ (k + 1 - 1 - j)) = trace (A ^ k * A') := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_add]
    congr 3; omega
  rw [Finset.sum_congr rfl this]; simp

private lemma toda_hasDerivAt_pow_entry (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (hA : ∀ r c, HasDerivAt (fun s => A s r c) (A' r c) t) (k : ℕ) :
    ∀ r c, HasDerivAt (fun s => (A s ^ k) r c) (todaPowDeriv (A t) A' k r c) t := by
  induction k with
  | zero =>
    intro r c
    simpa [todaPowDeriv] using hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℝ) r c)
  | succ k ih =>
    intro r c
    rw [todaPowDeriv_succ]
    have hf : (fun s => (A s ^ (k + 1)) r c) = fun s => ∑ l, (A s ^ k) r l * A s l c := by
      funext s; rw [pow_succ, Matrix.mul_apply]
    rw [hf]
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (ih r l).mul (hA l c))
    convert h using 1
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

lemma toda_hasDerivAt_trace_pow (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (A' : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (hA : ∀ r c, HasDerivAt (fun s => A s r c) (A' r c) t) (k : ℕ) :
    HasDerivAt (fun s => trace (A s ^ (k + 1))) ((k + 1) * trace (A t ^ k * A')) t := by
  rw [← toda_trace_powDeriv]
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun r _ => toda_hasDerivAt_pow_entry A A' t hA (k + 1) r r)
  simpa [Matrix.trace] using h

/-! ### The Toda lattice -/

/-- Flaschka's Lax matrix: diagonal `−pᵢ/2`, off-diagonal `½ exp((qᵢ − qᵢ₊₁)/2)`. -/
noncomputable def todaLax (q p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then -(p i / 2)
    else if j.val = i.val + 1 then Real.exp ((q i - q j) / 2) / 2
    else if i.val = j.val + 1 then Real.exp ((q j - q i) / 2) / 2 else 0

/-- The antisymmetric partner `B` with `B_{i,i+1} = ½ exp((qᵢ − qᵢ₊₁)/2) = −B_{i+1,i}`. -/
noncomputable def todaLaxB (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then Real.exp ((q i - q j) / 2) / 2
    else if i.val = j.val + 1 then -(Real.exp ((q j - q i) / 2) / 2) else 0

/-- Toda Hamiltonian `Σ pᵢ²/2 + Σ_{j = i+1} exp(qᵢ − q_j)` of the open chain. -/
noncomputable def todaHamiltonian (q p : Fin n → ℝ) : ℝ :=
  ∑ i, p i ^ 2 / 2 + ∑ i, ∑ j, if j.val = i.val + 1 then Real.exp (q i - q j) else 0

/-- Toda force `Fᵢ = exp(qᵢ₋₁ − qᵢ) − exp(qᵢ − qᵢ₊₁)` (missing neighbours contribute `0`). -/
noncomputable def todaForce (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, if i.val = j.val + 1 then Real.exp (q j - q i) else 0) -
    ∑ j, if j.val = i.val + 1 then Real.exp (q i - q j) else 0

lemma todaLax_tri (q p : Fin n → ℝ) (r c : Fin n) (h : r.val + 1 < c.val ∨ c.val + 1 < r.val) :
    todaLax q p r c = 0 := by
  have h1 : r ≠ c := fun e => by subst e; omega
  have h2 : ¬ c.val = r.val + 1 := by omega
  have h3 : ¬ r.val = c.val + 1 := by omega
  simp [todaLax, h1, h2, h3]

lemma todaLaxB_eq (q p : Fin n → ℝ) (r c : Fin n) :
    todaLaxB q r c = if c.val = r.val + 1 then todaLax q p r c
      else if r.val = c.val + 1 then -todaLax q p r c else 0 := by
  by_cases h1 : c.val = r.val + 1
  · have : r ≠ c := fun e => by subst e; omega
    simp [todaLaxB, todaLax, h1, this]
  by_cases h2 : r.val = c.val + 1
  · have : r ≠ c := fun e => by subst e; omega
    simp [todaLaxB, todaLax, h1, ite_eq_left h2, this]
  simp [todaLaxB, h1, h2]

lemma todaLax_symm (q p : Fin n → ℝ) (r c : Fin n) : todaLax q p r c = todaLax q p c r := by
  by_cases h : r = c
  · subst h; rfl
  have h' : c ≠ r := Ne.symm h
  by_cases h1 : c.val = r.val + 1
  · have : ¬ r.val = c.val + 1 := by omega
    simp [todaLax, h, h', ite_eq_left h1, this]
  by_cases h2 : r.val = c.val + 1
  · simp [todaLax, h, h', h1, ite_eq_left h2]
  simp [todaLax, h, h', h1, h2]

lemma upperMinusLower_todaLax (q p : Fin n → ℝ) :
    todaUpperMinusLower (todaLax q p) = todaLaxB q := by
  ext r c
  rw [todaLaxB_eq q p r c]
  simp only [todaUpperMinusLower]
  by_cases h1 : c.val = r.val + 1
  · have a : r < c := by rw [Fin.lt_def]; omega
    simp [h1, a]
  by_cases h2 : r.val = c.val + 1
  · have a : ¬ r < c := by rw [Fin.lt_def]; omega
    have b : c < r := by rw [Fin.lt_def]; omega
    simp [h1, ite_eq_left h2, a, b]
  simp only [h1, h2, ite_false]
  rcases lt_trichotomy r c with a | a | a
  · simp [a, todaLax_tri q p r c (by rw [Fin.lt_def] at a; omega)]
  · subst a; simp
  · have : ¬ r < c := not_lt.2 a.le
    simp [a, this, todaLax_tri q p r c (by rw [Fin.lt_def] at a; omega)]

/-- Entrywise derivative of the Lax matrix along a curve with velocity `(dq, dp)`. -/
private noncomputable def todaLaxDeriv (q _p dq dp : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then -(dp i / 2)
    else if j.val = i.val + 1 then Real.exp ((q i - q j) / 2) / 2 * ((dq i - dq j) / 2)
    else if i.val = j.val + 1 then Real.exp ((q j - q i) / 2) / 2 * ((dq j - dq i) / 2) else 0

lemma todaLax_hasDerivAt (Q P : ℝ → Fin n → ℝ) (dq dp : Fin n → ℝ) (t : ℝ)
    (hQ : ∀ i, HasDerivAt (fun s => Q s i) (dq i) t)
    (hP : ∀ i, HasDerivAt (fun s => P s i) (dp i) t) (r c : Fin n) :
    HasDerivAt (fun s => todaLax (Q s) (P s) r c) (todaLaxDeriv (Q t) (P t) dq dp r c) t := by
  by_cases h : r = c
  · simp only [todaLax, todaLaxDeriv, Matrix.of_apply, h, ite_true]
    exact (hP c).div_const 2 |>.neg
  by_cases h1 : c.val = r.val + 1
  · simp only [todaLax, todaLaxDeriv, Matrix.of_apply, h, ite_eq_left h1, ite_false]
    exact (((hQ r).sub (hQ c)).div_const 2).exp.div_const 2 |>.congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  by_cases h2 : r.val = c.val + 1
  · simp only [todaLax, todaLaxDeriv, Matrix.of_apply, h, h1, ite_eq_left h2, ite_false]
    exact (((hQ c).sub (hQ r)).div_const 2).exp.div_const 2 |>.congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  simp only [todaLax, todaLaxDeriv, Matrix.of_apply, h, h1, h2, ite_false]
  exact hasDerivAt_const t 0

lemma todaLax_comm_diag (q p : Fin n → ℝ) (r : Fin n) :
    (todaLaxB q * todaLax q p - todaLax q p * todaLaxB q) r r = -(todaForce q r / 2) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, todaForce]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hexp : ∀ x : ℝ, Real.exp (x / 2) / 2 * (Real.exp (x / 2) / 2) = Real.exp x / 4 := by
    intro x; rw [div_mul_div_comm, ← Real.exp_add]; ring_nf
  by_cases h1 : l.val = r.val + 1
  · have h1' : ¬ r.val = l.val + 1 := by omega
    have hrl : r ≠ l := fun e => by subst e; omega
    simp [todaLax, todaLaxB, ite_eq_left h1, h1', hrl, Ne.symm hrl]
    rw [hexp]; ring
  by_cases h2 : r.val = l.val + 1
  · have hrl : r ≠ l := fun e => by subst e; omega
    simp [todaLax, todaLaxB, h1, ite_eq_left h2, hrl, Ne.symm hrl]
    rw [hexp]; ring
  by_cases h3 : r = l
  · subst h3; simp [todaLaxB]
  · have h3' : l ≠ r := Ne.symm h3
    simp [todaLax, todaLaxB, h1, h2, h3, h3']

lemma todaLaxDeriv_flow (q p : Fin n → ℝ) :
    todaLaxDeriv q p p (todaForce q) = todaLaxB q * todaLax q p - todaLax q p * todaLaxB q := by
  ext r c
  by_cases h : r = c
  · subst h; rw [todaLax_comm_diag]; simp [todaLaxDeriv]
  have hoff := toda_comm_offdiag_aux (todaLax_tri q p) (todaLaxB_eq q p) (todaLax q p) rfl r c h
  rw [upperMinusLower_todaLax] at hoff
  rw [hoff]
  by_cases h1 : c.val = r.val + 1
  · simp [todaLaxDeriv, todaLaxB, todaLax, h, ite_eq_left h1]; ring
  by_cases h2 : r.val = c.val + 1
  · simp [todaLaxDeriv, todaLaxB, todaLax, h, h1, ite_eq_left h2]; ring
  simp [todaLaxDeriv, todaLaxB, h, h1, h2]

/-- **Lax pair.** Along a differentiable solution of `q̇ = p`, `ṗ = F`, `dL/dt = B L − L B`. -/
theorem toda_lax_equation (q p : ℝ → Fin n → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce (q t)) t) (t : ℝ) :
    HasDerivAt (fun s => todaLax (q s) (p s))
      (todaLaxB (q t) * todaLax (q t) (p t) - todaLax (q t) (p t) * todaLaxB (q t)) t := by
  rw [← todaLaxDeriv_flow]
  have hQ := hasDerivAt_pi.1 (hq t)
  have hP := hasDerivAt_pi.1 (hp t)
  have h : HasDerivAt (fun s => (fun i j => todaLax (q s) (p s) i j : Fin n → Fin n → ℝ))
      (fun i j => todaLaxDeriv (q t) (p t) (p t) (todaForce (q t)) i j) t := by
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    exact todaLax_hasDerivAt q p _ _ t hQ hP i j
  exact h

lemma toda_trace_pow_mul_comm (L B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    trace (L ^ k * (B * L - L * B)) = 0 := by
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_comm (L ^ k * B) L, ← Matrix.mul_assoc, ← pow_succ', ← pow_succ, sub_self]

theorem toda_trace_pow_hasDerivAt (q p : ℝ → Fin n → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce (q t)) t)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => trace (todaLax (q s) (p s) ^ k)) 0 t := by
  cases k with
  | zero => simpa using hasDerivAt_const t (trace (1 : Matrix (Fin n) (Fin n) ℝ))
  | succ k =>
    have hQ := hasDerivAt_pi.1 (hq t)
    have hP := hasDerivAt_pi.1 (hp t)
    have h := toda_hasDerivAt_trace_pow (fun s => todaLax (q s) (p s)) _ t
      (todaLax_hasDerivAt q p _ _ t hQ hP) k
    rw [todaLaxDeriv_flow, toda_trace_pow_mul_comm, mul_zero] at h
    exact h

/-- Every `tr L^k` is constant along a differentiable solution of the Toda equations. -/
theorem toda_trace_pow_const (q p : ℝ → Fin n → ℝ)
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce (q t)) t)
    (k : ℕ) (t : ℝ) :
    trace (todaLax (q t) (p t) ^ k) = trace (todaLax (q 0) (p 0) ^ k) := by
  have hd := toda_trace_pow_hasDerivAt q p hq hp k
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-! ### Partial derivatives -/

private lemma todaLaxDeriv_p_apply (q p : Fin n → ℝ) (i r c : Fin n) :
    todaLaxDeriv q p 0 (fun j => if j = i then 1 else 0) r c =
      if r = c ∧ r = i then -(1 / 2) else 0 := by
  by_cases h : r = c
  · subst h; by_cases hri : r = i <;> simp [todaLaxDeriv, hri]
  · simp [todaLaxDeriv, h]

lemma trace_mul_todaLaxDeriv_p (q p : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    trace (N * todaLaxDeriv q p 0 (fun j => if j = i then 1 else 0)) = -(N i i / 2) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, todaLaxDeriv_p_apply]
  have : ∀ x : Fin n, (∑ y, N x y * (if y = x ∧ y = i then -(1 / 2 : ℝ) else 0)) =
      if x = i then -(N i i / 2) else 0 := by
    intro x
    by_cases hx : x = i
    · subst hx; rw [Finset.sum_eq_single x] <;> simp (config := {contextual := true}); ring
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : ¬ (y = x ∧ y = i) := fun hy => hx (hy.1.symm.trans hy.2)
      simp [this]
  rw [Finset.sum_congr rfl fun x _ => this x]
  simp

private lemma todaLaxDeriv_q_apply (q p : Fin n → ℝ) (i r c : Fin n) :
    todaLaxDeriv q p (fun j => if j = i then 1 else 0) 0 r c =
      ((if r = i then todaLaxB q i c else 0) - (if c = i then todaLaxB q r i else 0)) / 2 := by
  by_cases h : r = c
  · subst h; by_cases hri : r = i
    · subst hri; simp [todaLaxDeriv]
    · simp [todaLaxDeriv, hri]
  have h' : c ≠ r := Ne.symm h
  by_cases h1 : c.val = r.val + 1
  · have h1' : ¬ r.val = c.val + 1 := by omega
    by_cases hri : r = i
    · subst hri
      simp [todaLaxDeriv, todaLaxB, h, h', ite_eq_left h1]; ring
    · by_cases hci : c = i
      · subst hci; simp [todaLaxDeriv, todaLaxB, h, ite_eq_left h1]; ring
      · simp [todaLaxDeriv, h, hri, hci]
  by_cases h2 : r.val = c.val + 1
  · by_cases hri : r = i
    · subst hri
      simp [todaLaxDeriv, todaLaxB, h, h', h1, ite_eq_left h2]; ring
    · by_cases hci : c = i
      · subst hci; simp [todaLaxDeriv, todaLaxB, h, h1, ite_eq_left h2]; ring
      · simp [todaLaxDeriv, h, h1, hri, hci]
  have e1 : todaLaxB q r c = 0 := by simp [todaLaxB, h1, h2]
  by_cases hri : r = i
  · subst hri
    have hci : c ≠ r := h'
    simp [todaLaxDeriv, h, h1, h2, hci, e1]
  · by_cases hci : c = i
    · subst hci; simp [todaLaxDeriv, h, h1, h2, e1]
    · simp [todaLaxDeriv, h, h1, h2, hri, hci]

lemma trace_mul_todaLaxDeriv_q (q p : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    trace (N * todaLaxDeriv q p (fun j => if j = i then 1 else 0) 0) =
      (todaLaxB q * N - N * todaLaxB q) i i / 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, todaLaxDeriv_q_apply, Matrix.sub_apply,
    mul_div_assoc', mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [Finset.sum_comm (f := fun x y => if y = i then N x y * todaLaxB q i x else 0)]
  simp [Finset.sum_ite_eq', mul_comm]

/-! ### Gradients on `EuclideanSpace` -/

private lemma toda_hasGradientAt_of_partials {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hpart : ∀ i, HasDerivAt (fun s : ℝ => f (x + s • EuclideanSpace.single i 1)) (g i) 0) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcol : ∀ i, fderiv ℝ f x (EuclideanSpace.single i 1) = g i := by
    intro i
    have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact h2.unique (hpart i)
  convert hf.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, hcol, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right]
  simp [mul_comm]

private lemma toda_hasDerivAt_line (x : EuclideanSpace ℝ (Fin n)) (i r : Fin n) :
    HasDerivAt (fun s : ℝ => (x + s • EuclideanSpace.single i (1 : ℝ)) r)
      (if r = i then 1 else 0) 0 := by
  by_cases h : r = i
  · subst h; simpa using (hasDerivAt_id (0 : ℝ)).const_add (x r)
  · simpa [h, Pi.single_apply] using hasDerivAt_const (0 : ℝ) (x r)

lemma toda_contDiff_trace_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (A : E → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ r c, ContDiff ℝ m (fun x => A x r c)) (k : ℕ) :
    ContDiff ℝ m (fun x => trace (A x ^ k)) := by
  have hpow : ∀ k : ℕ, ∀ r c, ContDiff ℝ m (fun x => (A x ^ k) r c) := by
    intro k
    induction k with
    | zero => intro r c; simpa using contDiff_const
    | succ k ih =>
      intro r c
      simp only [pow_succ, Matrix.mul_apply]
      exact ContDiff.sum fun l _ => (ih r l).mul (hA l c)
  simp only [Matrix.trace, Matrix.diag]
  exact ContDiff.sum fun r _ => hpow k r r

private lemma todaLax_contDiff_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (Q P : E → Fin n → ℝ) (hQ : ∀ i, ContDiff ℝ m (fun x => Q x i))
    (hP : ∀ i, ContDiff ℝ m (fun x => P x i)) (r c : Fin n) :
    ContDiff ℝ m (fun x => todaLax (Q x) (P x) r c) := by
  have hr := hQ r; have hc := hQ c; have hpr := hP r
  by_cases h : r = c
  · simp only [todaLax, Matrix.of_apply, h, ite_true]; subst h; fun_prop
  by_cases h1 : c.val = r.val + 1
  · simp only [todaLax, Matrix.of_apply, h, ite_eq_left h1, ite_false]
    exact ((hr.sub hc).div_const 2).exp.div_const 2
  by_cases h2 : r.val = c.val + 1
  · simp only [todaLax, Matrix.of_apply, h, h1, ite_eq_left h2, ite_false]
    exact ((hc.sub hr).div_const 2).exp.div_const 2
  simp only [todaLax, Matrix.of_apply, h, h1, h2, ite_false]
  exact contDiff_const

/-- `c · tr L^(k+1)` as a phase-space function of `(p, q)`. -/
noncomputable def todaTrace (c : ℝ) (k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * trace (todaLax q p ^ (k + 1))

lemma todaTrace_contDiff (c : ℝ) (k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (Function.uncurry (todaTrace (n := n) c k)) := by
  have h := toda_contDiff_trace_pow (m := m)
    (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => todaLax x.2 x.1)
    (todaLax_contDiff_entry _ _ (fun i => (contDiff_piLp_apply (p := 2)).comp contDiff_snd)
      (fun i => (contDiff_piLp_apply (p := 2)).comp contDiff_fst)) (k + 1)
  exact contDiff_const.mul h

theorem todaTrace_hasGradientAt_q (c : ℝ) (k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun q' => todaTrace c k p q')
      (WithLp.toLp 2 fun i => c * ((k + 1) * ((todaLaxB q * todaLax q p ^ k -
        todaLax q p ^ k * todaLaxB q) i i / 2))) q := by
  apply toda_hasGradientAt_of_partials
  · have h := toda_contDiff_trace_pow (m := 1) (fun x : EuclideanSpace ℝ (Fin n) => todaLax x p)
      (todaLax_contDiff_entry _ _ (fun i => contDiff_piLp_apply (p := 2))
        (fun i => contDiff_const)) (k + 1)
    exact ((contDiff_const.mul h).differentiable one_ne_zero).differentiableAt
  · intro i
    have hA := todaLax_hasDerivAt (fun s : ℝ => ⇑(q + s • EuclideanSpace.single i (1 : ℝ)))
      (fun _ => ⇑p) (fun j => if j = i then 1 else 0) 0 0
      (fun j => toda_hasDerivAt_line q i j) (fun j => hasDerivAt_const 0 _)
    have h := (toda_hasDerivAt_trace_pow _ _ 0 hA k).const_mul c
    simp only [zero_smul, add_zero, trace_mul_todaLaxDeriv_q] at h
    simpa [todaTrace] using h

theorem todaTrace_hasGradientAt_p (c : ℝ) (k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun p' => todaTrace c k p' q)
      (WithLp.toLp 2 fun i => c * ((k + 1) * -((todaLax q p ^ k) i i / 2))) p := by
  apply toda_hasGradientAt_of_partials
  · have h := toda_contDiff_trace_pow (m := 1) (fun x : EuclideanSpace ℝ (Fin n) => todaLax q x)
      (todaLax_contDiff_entry _ _ (fun i => contDiff_const)
        (fun i => contDiff_piLp_apply (p := 2))) (k + 1)
    exact ((contDiff_const.mul h).differentiable one_ne_zero).differentiableAt
  · intro i
    have hA := todaLax_hasDerivAt (fun _ => ⇑q)
      (fun s : ℝ => ⇑(p + s • EuclideanSpace.single i (1 : ℝ))) 0 (fun j => if j = i then 1 else 0) 0
      (fun j => hasDerivAt_const 0 _) (fun j => toda_hasDerivAt_line p i j)
    have h := (toda_hasDerivAt_trace_pow _ _ 0 hA k).const_mul c
    simp only [zero_smul, add_zero, trace_mul_todaLaxDeriv_p] at h
    simpa [todaTrace] using h

/-! ### Involution -/

/-- **Involution.** `{c tr L^(m+1), c' tr L^(k+1)} = 0` at every phase-space point. -/
theorem todaTrace_poissonBracket (c c' : ℝ) (m k : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    ClassicalMechanics.poissonBracket (todaTrace c m) (todaTrace c' k) p q = 0 := by
  rw [ClassicalMechanics.poissonBracket_eq_of_hasGradientAt (todaTrace_hasGradientAt_p c m p q)
    (todaTrace_hasGradientAt_q c m p q) (todaTrace_hasGradientAt_p c' k p q)
    (todaTrace_hasGradientAt_q c' k p q)]
  have hkey := toda_key_trace (todaLax_tri q p) (todaLaxB_eq q p) (todaLax q p ^ m)
    (todaLax q p ^ k) (Commute.self_pow (todaLax q p) m).eq.symm
    (Commute.self_pow (todaLax q p) k).eq.symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc _ = (c * c' * ((m + 1) * (k + 1)) / 4) *
        ∑ i, ((todaLax q p ^ m) i i * (todaLaxB q * todaLax q p ^ k - todaLax q p ^ k * todaLaxB q) i i -
          (todaLax q p ^ k) i i * (todaLaxB q * todaLax q p ^ m - todaLax q p ^ m * todaLaxB q) i i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hkey, mul_zero]

/-! ### Functional independence -/

private lemma toda_band_zero_aux {L B X : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ r c : Fin n, B r c =
      if c.val = r.val + 1 then L r c else if r.val = c.val + 1 then -L r c else 0)
    (hLsym : ∀ r c, L r c = L c r) (hXsym : ∀ r c, X r c = X c r)
    (hsup : ∀ r c : Fin n, c.val = r.val + 1 → L r c ≠ 0)
    (hBX : ∀ i, (B * X - X * B) i i = 0) :
    ∀ m : ℕ, ∀ r c : Fin n, r.val = m → c.val = m + 1 → X r c = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r c hr hc
  have h := hBX r
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib] at h
  rw [Finset.sum_eq_single c] at h
  · have e1 : B r c = L r c := by rw [hB r c, ite_eq_left (show c.val = r.val + 1 by omega)]
    have e2 : B c r = -L c r := by
      rw [hB c r, ite_eq_right (show ¬ r.val = c.val + 1 by omega),
        ite_eq_left (show c.val = r.val + 1 by omega)]
    rw [e1, e2, hXsym c r, hLsym c r] at h
    have h2 : 2 * L r c * X r c = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h0 | h0
    · exact absurd h0 (mul_ne_zero two_ne_zero (hsup r c (by omega)))
    · exact h0
  · intro l _ hlc
    by_cases hl : l.val + 1 = r.val
    · have hz : X l r = 0 := ih l.val (by omega) l r rfl (by omega)
      rw [hz, hXsym r l, hz]; ring
    · have hlc' : ¬ l.val = r.val + 1 := fun e => hlc (Fin.ext (by omega))
      have e1 : B r l = 0 := by
        rw [hB r l, ite_eq_right hlc', ite_eq_right (show ¬ r.val = l.val + 1 by omega)]
      have e2 : B l r = 0 := by
        rw [hB l r, ite_eq_right (show ¬ r.val = l.val + 1 by omega), ite_eq_right hlc']
      rw [e1, e2]; ring
  · intro h; exact absurd (Finset.mem_univ c) h

private lemma toda_upper_zero_aux {L X : Matrix (Fin n) (Fin n) ℝ}
    (hTri : ∀ r c : Fin n, r.val + 1 < c.val ∨ c.val + 1 < r.val → L r c = 0)
    (hsub : ∀ r c : Fin n, r.val = c.val + 1 → L r c ≠ 0)
    (hcomm : X * L = L * X)
    (hband : ∀ r c : Fin n, r.val ≤ c.val → c.val ≤ r.val + 1 → X r c = 0) :
    ∀ d : ℕ, ∀ r c : Fin n, c.val = r.val + d → X r c = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  suffices hs : ∀ m : ℕ, ∀ r c : Fin n, r.val = m → c.val = r.val + d → X r c = 0 from
    fun r c hc => hs r.val r c rfl hc
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro r c hr hc
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact hband r c (by omega) (by omega)
  let c' : Fin n := ⟨c.val - 1, by omega⟩
  have hc' : c'.val + 1 = c.val := by simp [c']; omega
  have hsum : (X * L - L * X) r c' = 0 := by rw [hcomm, sub_self]; rfl
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_eq_single c] at hsum
  · rw [hTri r c (by omega), zero_mul, sub_zero] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right (hsub c c' (by omega))
  · intro l _ hlc
    have hlc2 : l.val ≠ c.val := fun h => hlc (Fin.ext h)
    have t1 : X r l * L l c' = 0 := by
      by_cases hl : c'.val ≤ l.val + 1 ∧ l.val ≤ c'.val + 1
      · rw [ihd (l.val - r.val) (by omega) r l (by omega), zero_mul]
      · rw [hTri l c' (by omega), mul_zero]
    have t2 : L r l * X l c' = 0 := by
      by_cases hl : r.val ≤ l.val + 1 ∧ l.val ≤ r.val + 1
      · by_cases hlr : l.val + 1 = r.val
        · rw [ihm l.val (by omega) l c' rfl (by omega), mul_zero]
        · rw [ihd (c'.val - l.val) (by omega) l c' (by omega), mul_zero]
      · rw [hTri r l (by omega), zero_mul]
    rw [t1, t2, sub_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

private lemma toda_pow_col_aux {L : Matrix (Fin n) (Fin n) ℝ}
    (hTri : ∀ r c : Fin n, r.val + 1 < c.val ∨ c.val + 1 < r.val → L r c = 0)
    (hsub : ∀ r c : Fin n, r.val = c.val + 1 → L r c ≠ 0) (i0 : Fin n) (hi0 : i0.val = 0) :
    ∀ k : ℕ, (∀ j : Fin n, k < j.val → (L ^ k) j i0 = 0) ∧
      (∀ j : Fin n, j.val = k → (L ^ k) j i0 ≠ 0) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro j hj
      have : j ≠ i0 := fun e => by subst e; omega
      simp [this]
    · intro j hj
      have : j = i0 := Fin.ext (by omega)
      subst this; simp
  | succ k ih =>
    constructor
    · intro j hj
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : k < l.val
      · rw [ih.1 l hl, mul_zero]
      · rw [hTri j l (by omega), zero_mul]
    · intro j hj
      have hk : k < n := by omega
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single ⟨k, hk⟩]
      · exact mul_ne_zero (hsub j _ (by simp; omega)) (ih.2 _ rfl)
      · intro l _ hl
        by_cases hl' : k < l.val
        · rw [ih.1 l hl', mul_zero]
        · have : l.val ≠ k := fun e => hl (Fin.ext e)
          rw [hTri j l (by omega), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma toda_coeffs_zero_aux {L : Matrix (Fin n) (Fin n) ℝ}
    (hTri : ∀ r c : Fin n, r.val + 1 < c.val ∨ c.val + 1 < r.val → L r c = 0)
    (hsub : ∀ r c : Fin n, r.val = c.val + 1 → L r c ≠ 0)
    (α : Fin n → ℝ) (i0 : Fin n) (hi0 : i0.val = 0)
    (h : ∀ j, ∑ k : Fin n, α k * (L ^ k.val) j i0 = 0) : ∀ k, α k = 0 := by
  have hcol := toda_pow_col_aux hTri hsub i0 hi0
  by_contra hne'
  have hne := not_forall.1 hne'
  let S := Finset.univ.filter (fun k => α k ≠ 0)
  have hS : S.Nonempty := let ⟨k, hk⟩ := hne; ⟨k, by simp [S, hk]⟩
  have hk0 : α (S.max' hS) ≠ 0 := by
    have := S.max'_mem hS; simpa [S] using this
  have hj := h (S.max' hS)
  rw [Finset.sum_eq_single (S.max' hS)] at hj
  · exact mul_ne_zero hk0 ((hcol _).2 _ rfl) hj
  · intro k _ hk
    by_cases hak : α k = 0
    · simp [hak]
    · have hle : k ≤ S.max' hS := S.le_max' k (by simp [S, hak])
      have hlt : k.val < (S.max' hS).val := lt_of_le_of_ne hle (fun e => hk (Fin.ext e))
      rw [(hcol k.val).1 _ hlt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma todaLax_transpose (q p : Fin n → ℝ) : (todaLax q p)ᵀ = todaLax q p := by
  ext r c; simp [todaLax_symm q p c r]

/-- **Independence.** The gradients of `c₀ tr L, …, c_{n−1} tr Lⁿ` (`cₖ ≠ 0`) are linearly
independent at every phase-space point. -/
theorem todaTrace_gradients_linearIndependent (c : Fin n → ℝ) (hc : ∀ k, c k ≠ 0)
    (p q : EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun k : Fin n =>
      (gradient (fun p' => todaTrace (c k) k.val p' q) p,
        gradient (fun q' => todaTrace (c k) k.val p q') q)) := by
  simp only [(todaTrace_hasGradientAt_p _ _ p q).gradient,
    (todaTrace_hasGradientAt_q _ _ p q).gradient]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set L := todaLax q p with hL
  set B := todaLaxB q with hBdef
  let α : Fin n → ℝ := fun k => g k * c k * (k.val + 1)
  let X : Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin n, α k • L ^ k.val
  have hXapp : ∀ r s, X r s = ∑ k : Fin n, α k * (L ^ k.val) r s := by
    intro r s; simp [X, Matrix.sum_apply]
  have h1 : ∀ i, ∑ k : Fin n, g k * (c k * ((k.val + 1) * -((L ^ k.val) i i / 2))) = 0 := by
    intro i
    have := congrArg (fun v => (Prod.fst v) i) hg
    simpa [Prod.fst_sum] using this
  have h2 : ∀ i, ∑ k : Fin n, g k * (c k * ((k.val + 1) *
      ((B * L ^ k.val - L ^ k.val * B) i i / 2))) = 0 := by
    intro i
    have := congrArg (fun v => (Prod.snd v) i) hg
    simpa [Prod.snd_sum] using this
  have hXdiag : ∀ i, X i i = 0 := by
    intro i
    rw [hXapp]
    have := h1 i
    calc _ = -2 * ∑ k : Fin n, g k * (c k * ((k.val + 1) * -((L ^ k.val) i i / 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [α]; ring
      _ = 0 := by rw [this, mul_zero]
  have hBX : ∀ i, (B * X - X * B) i i = 0 := by
    intro i
    have hexp : (B * X - X * B) i i = ∑ k : Fin n, α k * (B * L ^ k.val - L ^ k.val * B) i i := by
      simp only [X, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hexp]
    have := h2 i
    calc _ = 2 * ∑ k : Fin n, g k * (c k * ((k.val + 1) *
          ((B * L ^ k.val - L ^ k.val * B) i i / 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [α]; ring
      _ = 0 := by rw [this, mul_zero]
  have hLsym : ∀ r s, L r s = L s r := todaLax_symm q p
  have hpowsym : ∀ (k : ℕ) r s, (L ^ k) r s = (L ^ k) s r := by
    intro k r s
    rw [← Matrix.transpose_apply (L ^ k), Matrix.transpose_pow, hL, todaLax_transpose]
  have hXsym : ∀ r s, X r s = X s r := by
    intro r s; rw [hXapp, hXapp]
    exact Finset.sum_congr rfl fun k _ => by rw [hpowsym]
  have hcomm : X * L = L * X := by
    simp only [X, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      (Commute.self_pow L _).eq]
  have hsup : ∀ r s : Fin n, s.val = r.val + 1 → L r s ≠ 0 := by
    intro r s h
    have hrs : r ≠ s := fun e => by subst e; omega
    simp only [hL, todaLax, Matrix.of_apply, hrs, ite_false, ite_eq_left h]
    positivity
  have hsub : ∀ r s : Fin n, r.val = s.val + 1 → L r s ≠ 0 := by
    intro r s h; rw [hLsym]; exact hsup s r h
  have hband1 := toda_band_zero_aux (todaLaxB_eq q p) hLsym hXsym hsup hBX
  have hband : ∀ r s : Fin n, r.val ≤ s.val → s.val ≤ r.val + 1 → X r s = 0 := by
    intro r s h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [show r = s from Fin.ext h]; exact hXdiag s
    · exact hband1 r.val r s rfl (by omega)
  have hup := toda_upper_zero_aux (todaLax_tri q p) hsub hcomm hband
  have hX0 : ∀ r s, X r s = 0 := by
    intro r s
    rcases le_total r.val s.val with h | h
    · exact hup (s.val - r.val) r s (by omega)
    · rw [hXsym]; exact hup (r.val - s.val) s r (by omega)
  intro k
  have hα := toda_coeffs_zero_aux (todaLax_tri q p) hsub α ⟨0, by have := k.isLt; omega⟩ rfl
    (fun j => by rw [← hXapp]; exact hX0 _ _) k
  simp only [α] at hα
  rcases mul_eq_zero.1 hα with h | h
  · exact (mul_eq_zero.1 h).resolve_right (hc k)
  · exact absurd h (by positivity)

/-! ### Liouville integrability -/

/-- The Toda Hamiltonian is `2 tr L²`. -/
theorem todaHamiltonian_eq_trace (q p : Fin n → ℝ) :
    todaHamiltonian q p = 2 * trace (todaLax q p ^ 2) := by
  have hterm : ∀ r c : Fin n, todaLax q p r c * todaLax q p c r =
      (if c = r then p r ^ 2 / 4 else 0) +
        ((if c.val = r.val + 1 then Real.exp (q r - q c) / 4 else 0) +
          (if r.val = c.val + 1 then Real.exp (q c - q r) / 4 else 0)) := by
    intro r c
    have hexp : ∀ x : ℝ, Real.exp (x / 2) / 2 * (Real.exp (x / 2) / 2) = Real.exp x / 4 := by
      intro x; rw [div_mul_div_comm, ← Real.exp_add]; ring_nf
    by_cases h : c = r
    · subst h
      simp [todaLax]; ring
    have h' : r ≠ c := Ne.symm h
    by_cases h1 : c.val = r.val + 1
    · have h1' : ¬ r.val = c.val + 1 := by omega
      simp [todaLax, h, h', ite_eq_left h1, h1', hexp]
    by_cases h2 : r.val = c.val + 1
    · simp [todaLax, h, h', h1, ite_eq_left h2, hexp]
    simp [todaLax, h, h', h1, h2]
  simp only [todaHamiltonian, Matrix.trace, Matrix.diag, sq, Matrix.mul_apply, hterm,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun r c => if r.val = c.val + 1 then Real.exp (q c - q r) / 4 else 0)]
  simp only [Finset.mul_sum, mul_add, ← Finset.sum_div]
  have e1 : ∀ x : Fin n, ∑ i, (2 * if i = x then p x * p x / 4 else 0) = p x * p x / 2 := by
    intro x; simp [Finset.sum_ite_eq']; ring
  have e2 : ∀ x i : Fin n, (2 * if i.val = x.val + 1 then Real.exp (q x - q i) / 4 else 0) =
      (if i.val = x.val + 1 then Real.exp (q x - q i) else 0) / 2 := by
    intro x i; split_ifs <;> ring
  simp only [e1, e2, ← Finset.sum_div]
  ring

/-- The Toda Hamiltonian as a phase-space function of `(p, q)` (Physlib's argument order). -/
noncomputable def todaPhaseHamiltonian (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  todaHamiltonian q p

lemma todaPhaseHamiltonian_eq : todaPhaseHamiltonian (n := n) = todaTrace 2 1 := by
  funext p q; simp [todaPhaseHamiltonian, todaTrace, todaHamiltonian_eq_trace]

private lemma todaPhaseHamiltonian_hasGradientAt_p_aux (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun p' => todaPhaseHamiltonian p' q) p p := by
  rw [todaPhaseHamiltonian_eq]
  convert todaTrace_hasGradientAt_p 2 1 p q using 1
  ext i; simp [todaLax]; ring

private lemma todaPhaseHamiltonian_hasGradientAt_q_aux (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun q' => todaPhaseHamiltonian p q') (WithLp.toLp 2 fun i => -todaForce q i) q := by
  rw [todaPhaseHamiltonian_eq]
  convert todaTrace_hasGradientAt_q 2 1 p q using 1
  ext i; simp only [pow_one, todaLax_comm_diag]; push_cast; ring

/-- Hamilton's equations for `H` are the Toda equations: `∇ₚH = p` and `∇_qH = −F`. -/
theorem todaPhaseHamiltonian_hasGradientAt (p q : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun p' => todaPhaseHamiltonian p' q) p p ∧
      HasGradientAt (fun q' => todaPhaseHamiltonian p q')
        (WithLp.toLp 2 fun i => -todaForce q i) q :=
  ⟨todaPhaseHamiltonian_hasGradientAt_p_aux p q, todaPhaseHamiltonian_hasGradientAt_q_aux p q⟩

/-- The `n` integrals: `tr L^(k+1)` for `k ≠ 1` and the Hamiltonian `2 tr L²` for `k = 1`. -/
noncomputable def todaIntegral (k : Fin n) (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  todaTrace (if k.val = 1 then 2 else 1) k.val p q

/-- **Liouville integrability** of the open Toda chain with `n ≥ 2` particles on the whole
phase space, in the sense of PhyslibAlpha's `LiouvilleIntegrableOn`. -/
theorem toda_liouvilleIntegrable (hn : 2 ≤ n) :
    ∃ I : ClassicalMechanics.LiouvilleIntegrableOn Set.univ (todaPhaseHamiltonian (n := n)),
      I.f = todaIntegral :=
  ⟨{ isOpen := isOpen_univ
     dense := dense_univ
     f := todaIntegral
     contDiffOn := fun i => (todaTrace_contDiff _ _).contDiffOn
     exists_hamiltonian := ⟨⟨1, by omega⟩, by
        rw [todaPhaseHamiltonian_eq]; funext p q; simp [todaIntegral]⟩
     involutive := fun i j x _ => todaTrace_poissonBracket _ _ _ _ _ _
     independent := fun x _ => todaTrace_gradients_linearIndependent
        (fun k => if k.val = 1 then 2 else 1) (fun k => by split_ifs <;> norm_num) x.1 x.2 }, rfl⟩

end Coelestis.ClassicalMechanics
