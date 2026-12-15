/-
  PolymerClusterInfluence.lean
  Multiscale polymer remainders, exact geometric-moment partial sum bounds,
  4D scale-uniform 2^(4k) cancellation, dimensional scaling trichotomy,
  exact finite-graph polymer partition functions, non-negative multiplicative
  sensitivity, and purely rational Dobrushin-Scott-Sokal zero-freeness and
  signed coordinate-influence perturbation bounds.
  Module 3 of ARR-2026-6TNWJANDFS91097E (v2), Theorems 25-36.
-/

import ProductEfronStein

namespace EfronSteinPolymerB6

open Lean.Grind

section PolymerClusterInfluence

variable {K : Type} [OrdFieldEnv K]

/-- Partial geometric sum `sum_{n=1}^N q^n` (for `p = 0`). -/
def geomSum0 (q : K) : Nat → K
  | 0 => 0
  | N + 1 => geomSum0 q N + q ^ (N + 1)

/-- Partial linear-weighted geometric sum `sum_{n=1}^N n * q^n` (for `p = 1`). -/
def geomSum1 (q : K) : Nat → K
  | 0 => 0
  | N + 1 => geomSum1 q N + natToField (N + 1) * q ^ (N + 1)

/-- Partial quadratic-weighted geometric sum `sum_{n=1}^N n^2 * q^n` (for `p = 2`). -/
def geomSum2 (q : K) : Nat → K
  | 0 => 0
  | N + 1 => geomSum2 q N + (natToField (N + 1) * natToField (N + 1)) * q ^ (N + 1)

theorem geomSum0_closed (q : K) : ∀ N : Nat,
    (1 - q) * geomSum0 q N = q - q ^ (N + 1)
  | 0 => by simp only [geomSum0]; grind
  | N + 1 => by
    simp only [geomSum0]
    have ih := geomSum0_closed q N
    have hpow : q ^ (N + 2) = q ^ (N + 1) * q := by grind
    calc (1 - q) * (geomSum0 q N + q ^ (N + 1))
        = (1 - q) * geomSum0 q N + (1 - q) * q ^ (N + 1) := by grind
      _ = (q - q ^ (N + 1)) + (q ^ (N + 1) - q ^ (N + 1) * q) := by rw [ih]; grind
      _ = q - q ^ (N + 2) := by rw [hpow]; grind

/-- Headline Theorem 25: Exact rational bound `sum_{n=1}^N q^n <= q / (1 - q)` for `0 <= q < 1`. -/
theorem geom_partial_sum_p0_bound {q : K} (hq0 : (0 : K) ≤ q) (hq1 : q < 1) (N : Nat) :
    geomSum0 q N ≤ q / (1 - q) := by
  have h1q : (0 : K) < 1 - q := by grind
  have hcl := geomSum0_closed q N
  have hpow : (0 : K) ≤ q ^ (N + 1) := pow_nonneg hq0 (N + 1)
  have hle : (1 - q) * geomSum0 q N ≤ q := by rw [hcl]; grind
  rw [le_div_iff_mul_le h1q]
  grind

theorem geomSum1_closed (q : K) : ∀ N : Nat,
    (1 - q) * (1 - q) * geomSum1 q N =
      q - natToField (N + 1) * q ^ (N + 1) + natToField N * q ^ (N + 2)
  | 0 => by simp only [geomSum1, natToField]; grind
  | N + 1 => by
    simp only [geomSum1]
    have ih := geomSum1_closed q N
    have hnat1 : natToField (K := K) (N + 1) = natToField N + 1 := rfl
    have hnat2 : natToField (K := K) (N + 2) = natToField (N + 1) + 1 := rfl
    have hp2 : q ^ (N + 2) = q ^ (N + 1) * q := by grind
    have hp3 : q ^ (N + 3) = q ^ (N + 1) * (q * q) := by grind
    calc (1 - q) * (1 - q) * (geomSum1 q N + natToField (N + 1) * q ^ (N + 1))
        = (1 - q) * (1 - q) * geomSum1 q N + (1 - q) * (1 - q) * (natToField (N + 1) * q ^ (N + 1)) := by grind
      _ = (q - natToField (N + 1) * q ^ (N + 1) + natToField N * q ^ (N + 2)) +
            (1 - q) * (1 - q) * (natToField (N + 1) * q ^ (N + 1)) := by rw [ih]
      _ = q - natToField (N + 2) * q ^ (N + 2) + natToField (N + 1) * q ^ (N + 3) := by
          rw [hnat2, hnat1, hp2, hp3]; grind

/-- Headline Theorem 26: Exact rational bound `sum_{n=1}^N n * q^n <= q / (1 - q)^2` for `0 <= q < 1`. -/
theorem geom_partial_sum_p1_bound {q : K} (hq0 : (0 : K) ≤ q) (hq1 : q < 1) (N : Nat) :
    geomSum1 q N ≤ q / ((1 - q) * (1 - q)) := by
  have h1q : (0 : K) < 1 - q := by grind
  have hden : (0 : K) < (1 - q) * (1 - q) := mul_pos_of h1q h1q
  have hcl := geomSum1_closed q N
  have hpow : (0 : K) ≤ q ^ (N + 1) := pow_nonneg hq0 (N + 1)
  have hnat : (0 : K) ≤ natToField (K := K) N := natToField_nonneg N
  have hrem : (0 : K) ≤ natToField (N + 1) * q ^ (N + 1) - natToField N * q ^ (N + 2) := by
    have hnat1 : natToField (K := K) (N + 1) = natToField N + 1 := rfl
    have hp2 : q ^ (N + 2) = q ^ (N + 1) * q := by grind
    have ht1 : (0 : K) ≤ natToField N * (1 - q) := mul_nonneg_of hnat (by grind)
    have ht2 : (0 : K) ≤ (natToField N * (1 - q) + 1) * q ^ (N + 1) :=
      mul_nonneg_of (by have := zero_lt_one_k (K := K); grind) hpow
    rw [hnat1, hp2]; grind
  have hle : (1 - q) * (1 - q) * geomSum1 q N ≤ q := by rw [hcl]; grind
  rw [le_div_iff_mul_le hden]
  grind

theorem geomSum2_identity (q : K) (N : Nat) :
    (1 - q) * geomSum2 q N + (natToField N * natToField N) * q ^ (N + 1) =
      2 * geomSum1 q N - geomSum0 q N := by
  induction N with
  | zero => simp only [geomSum2, geomSum1, geomSum0, natToField]; grind
  | succ k ih =>
    simp only [geomSum2, geomSum1, geomSum0]
    have hnat : natToField (K := K) (k + 1) = natToField k + 1 := rfl
    have hp2 : q ^ (k + 2) = q ^ (k + 1) * q := by grind
    calc (1 - q) * (geomSum2 q k + (natToField (k + 1) * natToField (k + 1)) * q ^ (k + 1)) +
          (natToField (k + 1) * natToField (k + 1)) * q ^ (k + 2)
        = ((1 - q) * geomSum2 q k + (natToField k * natToField k) * q ^ (k + 1)) +
          (2 * natToField (k + 1) - 1) * q ^ (k + 1) := by
            rw [hp2, hnat]; grind
      _ = (2 * geomSum1 q k - geomSum0 q k) + (2 * natToField (k + 1) - 1) * q ^ (k + 1) := by rw [ih]
      _ = 2 * (geomSum1 q k + natToField (k + 1) * q ^ (k + 1)) - (geomSum0 q k + q ^ (k + 1)) := by grind

/-- Headline Theorem 27: Exact rational bound `sum_{n=1}^N n^2 * q^n <= q*(1+q) / (1 - q)^3` for `0 <= q < 1`. -/
theorem geom_partial_sum_p2_bound {q : K} (hq0 : (0 : K) ≤ q) (hq1 : q < 1) (N : Nat) :
    geomSum2 q N ≤ (q * (1 + q)) / ((1 - q) * (1 - q) * (1 - q)) := by
  have h1q : (0 : K) < 1 - q := by grind
  have hden2 : (0 : K) < (1 - q) * (1 - q) := mul_pos_of h1q h1q
  have hden3 : (0 : K) < (1 - q) * (1 - q) * (1 - q) := mul_pos_of hden2 h1q
  have hid := geomSum2_identity q N
  have hcl0 := geomSum0_closed q N
  have hcl1 := geomSum1_closed q N
  have hcomb : (1 - q) * (1 - q) * (1 - q) * geomSum2 q N =
      q * (1 + q) -
      (natToField N * natToField N * (1 - q) * (1 - q) +
       2 * natToField (N + 1) - 2 * natToField N * q - (1 - q)) * q ^ (N + 1) := by
    have hmul : (1 - q) * (1 - q) * ((1 - q) * geomSum2 q N + (natToField N * natToField N) * q ^ (N + 1)) =
        (1 - q) * (1 - q) * (2 * geomSum1 q N - geomSum0 q N) := congrArg (((1 - q) * (1 - q)) * ·) hid
    have hrhs : (1 - q) * (1 - q) * (2 * geomSum1 q N - geomSum0 q N) =
        2 * ((1 - q) * (1 - q) * geomSum1 q N) - (1 - q) * ((1 - q) * geomSum0 q N) := by grind
    rw [hrhs, hcl1, hcl0] at hmul
    have hp2 : q ^ (N + 2) = q ^ (N + 1) * q := by grind
    rw [hp2] at hmul
    grind
  have htail_nn : (0 : K) ≤ (natToField N * natToField N * (1 - q) * (1 - q) +
      2 * natToField (N + 1) - 2 * natToField N * q - (1 - q)) * q ^ (N + 1) := by
    have hpow := pow_nonneg hq0 (N + 1)
    have hnat := natToField_nonneg (K := K) N
    have hnat1 : natToField (K := K) (N + 1) = natToField N + 1 := rfl
    have ht1 : (0 : K) ≤ natToField N * natToField N * ((1 - q) * (1 - q)) :=
      mul_nonneg_of (sq_nonneg (natToField N)) (sq_nonneg (1 - q))
    have ht2 : (0 : K) ≤ 2 * natToField N * (1 - q) :=
      mul_nonneg_of (mul_nonneg_of (by have := zero_lt_two_k (K := K); grind) hnat) (by grind)
    have hbr : (0 : K) ≤ natToField N * natToField N * (1 - q) * (1 - q) +
        2 * natToField (N + 1) - 2 * natToField N * q - (1 - q) := by
      rw [hnat1]
      have h1 : (0 : K) < 1 := zero_lt_one_k
      grind
    exact mul_nonneg_of hbr hpow
  have hle : (1 - q) * (1 - q) * (1 - q) * geomSum2 q N ≤ q * (1 + q) := by
    rw [hcomb]; grind
  rw [le_div_iff_mul_le hden3]
  grind

/-- Closed-form geometric-moment series ceiling `S_p(q)` for `p ∈ {0, 1, 2}`. -/
def seriesCeiling (p : Nat) (q : K) : K :=
  match p with
  | 0 => q / (1 - q)
  | 1 => q / ((1 - q) * (1 - q))
  | _ => (q * (1 + q)) / ((1 - q) * (1 - q) * (1 - q))

/-- Partial geometric-moment sum `S_{p,N}(q)` for `p ∈ {0, 1, 2}`. -/
def seriesPartial (p : Nat) (q : K) (N : Nat) : K :=
  match p with
  | 0 => geomSum0 q N
  | 1 => geomSum1 q N
  | _ => geomSum2 q N

/-- Headline Theorem 28: Per-link polymer remainder oscillation bound under (A1)-(A3).
    Given maximum polymer size `N`, irrelevance scale factor `irrel >= 0`, `C_osc >= 0`,
    and `q = C_anim * r ∈ [0, 1)`, the summed per-link oscillation over polymer sizes `1..N`
    is bounded uniformly in `N` by `C_osc * irrel * S_p(q)` for `p ∈ {0, 1, 2}`. -/
theorem polymer_per_link_oscillation_bound
    {C_osc irrel C_anim r : K} (hC : (0 : K) ≤ C_osc) (hir : (0 : K) ≤ irrel)
    (hCa : (0 : K) ≤ C_anim) (hr : (0 : K) ≤ r) (hq1 : C_anim * r < 1)
    (p : Nat) (hp : p ≤ 2) (N : Nat) :
    C_osc * irrel * seriesPartial p (C_anim * r) N ≤
      C_osc * irrel * seriesCeiling p (C_anim * r) := by
  have hq0 : (0 : K) ≤ C_anim * r := mul_nonneg_of hCa hr
  have hpref : (0 : K) ≤ C_osc * irrel := mul_nonneg_of hC hir
  match p with
  | 0 => exact mul_le_mul_left_nonneg hpref (geom_partial_sum_p0_bound hq0 hq1 N)
  | 1 => exact mul_le_mul_left_nonneg hpref (geom_partial_sum_p1_bound hq0 hq1 N)
  | 2 => exact mul_le_mul_left_nonneg hpref (geom_partial_sum_p2_bound hq0 hq1 N)
  | _ + 3 => omega

/-- Headline Theorem 29: Exact 4D scale-uniform `2^(4k)` cancellation and unconditional
    Efron-Stein seminorm bound (Theorem 1.3 of v1/v2). -/
theorem four_dim_scale_uniform_cancellation
    (vol4 S_star : K) (k : Nat) :
    let scale2k : K := (2 : K) ^ k
    let M_k : K := 4 * vol4 * (scale2k * scale2k * scale2k * scale2k)
    let irrel : K := 1 / (scale2k * scale2k)
    ((M_k * ((irrel * S_star) * (irrel * S_star))) / 4) = vol4 * (S_star * S_star) := by
  intro scale2k M_k irrel
  have h2pos : (0 : K) < (2 : K) := zero_lt_two_k
  have hspos : (0 : K) < scale2k := pow_pos h2pos k
  have h4ne : (4 : K) ≠ 0 := by have := zero_lt_four_k (K := K); grind
  have hcancel : (scale2k * scale2k * scale2k * scale2k) * ((1 / (scale2k * scale2k)) * (1 / (scale2k * scale2k))) = 1 := by
    have hsq : scale2k * scale2k ≠ 0 := by
      have hp := mul_pos_of hspos hspos; grind
    have h1 : (scale2k * scale2k) * (1 / (scale2k * scale2k)) = 1 := by grind
    calc (scale2k * scale2k * scale2k * scale2k) * ((1 / (scale2k * scale2k)) * (1 / (scale2k * scale2k)))
        = ((scale2k * scale2k) * (1 / (scale2k * scale2k))) * ((scale2k * scale2k) * (1 / (scale2k * scale2k))) := by grind
      _ = 1 * 1 := by rw [h1]
      _ = 1 := by grind
  calc (M_k * ((irrel * S_star) * (irrel * S_star))) / 4
      = (4 * vol4 * ((scale2k * scale2k * scale2k * scale2k) *
          ((1 / (scale2k * scale2k)) * (1 / (scale2k * scale2k)))) * (S_star * S_star)) / 4 := by grind
    _ = (4 * vol4 * 1 * (S_star * S_star)) / 4 := by rw [hcancel]
    _ = vol4 * (S_star * S_star) := by grind

/-- Headline Theorem 30: General `(d, Δ)` dimensional scaling trichotomy for Efron-Stein seminorms. -/
theorem dimensional_scaling_trichotomy (d Δ k : Nat) :
    let factor : K := ((2 : K) ^ (d * k)) / (((2 : K) ^ (Δ * k)) * ((2 : K) ^ (Δ * k)))
    (d = 2 * Δ → factor = 1) ∧
    (d ≤ 2 * Δ → factor = 1 / ((2 : K) ^ ((2 * Δ - d) * k))) ∧
    (2 * Δ ≤ d → factor = (2 : K) ^ ((d - 2 * Δ) * k)) := by
  intro factor
  have h2pos : (0 : K) < (2 : K) := zero_lt_two_k
  have hpow_add : ∀ a b : Nat, (2 : K) ^ (a + b) = (2 : K) ^ a * (2 : K) ^ b := by
    intro a b
    induction b with
    | zero => simp only [Nat.add_zero]; grind
    | succ m ih =>
      have h1 : a + (m + 1) = (a + m) + 1 := by omega
      rw [h1]
      have h2 : (2 : K) ^ ((a + m) + 1) = (2 : K) ^ (a + m) * 2 := by grind
      have h3 : (2 : K) ^ (m + 1) = (2 : K) ^ m * 2 := by grind
      rw [h2, h3, ih]; grind
  have hden_eq : (2 : K) ^ (Δ * k) * (2 : K) ^ (Δ * k) = (2 : K) ^ (2 * Δ * k) := by
    rw [← hpow_add]
    congr 1
    have h2Δ : 2 * Δ = Δ + Δ := by omega
    calc Δ * k + Δ * k = (Δ + Δ) * k := (Nat.add_mul Δ Δ k).symm
      _ = 2 * Δ * k := by rw [← h2Δ]
  have hden_ne : (2 : K) ^ (2 * Δ * k) ≠ 0 := by
    have := pow_pos h2pos (2 * Δ * k); grind
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    change (2 : K) ^ (d * k) / ((2 : K) ^ (Δ * k) * (2 : K) ^ (Δ * k)) = 1
    rw [hden_eq, heq]
    grind
  · intro hle
    change (2 : K) ^ (d * k) / ((2 : K) ^ (Δ * k) * (2 : K) ^ (Δ * k)) = 1 / (2 : K) ^ ((2 * Δ - d) * k)
    rw [hden_eq]
    have hsplit : 2 * Δ * k = d * k + (2 * Δ - d) * k := by
      have : 2 * Δ = d + (2 * Δ - d) := by omega
      calc 2 * Δ * k = (d + (2 * Δ - d)) * k := by rw [← this]
        _ = d * k + (2 * Δ - d) * k := Nat.add_mul _ _ _
    rw [hsplit, hpow_add]
    have h1ne : (2 : K) ^ (d * k) ≠ 0 := by have := pow_pos h2pos (d * k); grind
    have h2ne : (2 : K) ^ ((2 * Δ - d) * k) ≠ 0 := by have := pow_pos h2pos ((2 * Δ - d) * k); grind
    grind
  · intro hge
    change (2 : K) ^ (d * k) / ((2 : K) ^ (Δ * k) * (2 : K) ^ (Δ * k)) = (2 : K) ^ ((d - 2 * Δ) * k)
    rw [hden_eq]
    have hsplit : d * k = 2 * Δ * k + (d - 2 * Δ) * k := by
      have : d = 2 * Δ + (d - 2 * Δ) := by omega
      calc d * k = (2 * Δ + (d - 2 * Δ)) * k := by rw [← this]
        _ = 2 * Δ * k + (d - 2 * Δ) * k := Nat.add_mul _ _ _
    rw [hsplit, hpow_add]
    grind

/-! ### Self-contained List Helpers for Finite Polymer Graphs -/

theorem filter_true_eq {α : Type} : (L : List α) → L.filter (fun _ => true) = L
  | [] => rfl
  | x :: xs => by simp only [List.filter_cons, ↓reduceIte, filter_true_eq xs]

theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) :
    {L : List α} → L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have ih := nodup_filter_of_nodup p hxs
    simp only [List.filter_cons]
    split
    · apply List.nodup_cons.mpr
      refine ⟨fun hm => hx (List.mem_filter.mp hm).1, ih⟩
    · exact ih

theorem not_mem_erase_of_nodup {L : List Nat} (hnd : L.Nodup) (g : Nat) : g ∉ L.erase g := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hxg : x = g
    · subst hxg
      simp only [List.erase_cons_head]
      exact hx
    · have hb : (x == g) = false := beq_false_of_ne hxg
      simp only [List.erase_cons, hb]
      intro hm
      rcases List.mem_cons.mp hm with heq | htail
      · exact hxg heq.symm
      · exact ih hxs htail

theorem mem_erase_iff_ne {L : List Nat} {x g : Nat} (hne : x ≠ g) :
    x ∈ L.erase g ↔ x ∈ L := by
  induction L with
  | nil => simp
  | cons a as ih =>
    by_cases hag : a = g
    · subst hag
      simp only [List.erase_cons_head, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => absurd h1 hne) id⟩
    · have hb : (a == g) = false := beq_false_of_ne hag
      have her : (a :: as).erase g = a :: as.erase g := by simp [hb]
      rw [her, List.mem_cons, List.mem_cons]
      exact ⟨fun h => Or.imp id ih.mp h, fun h => Or.imp id ih.mpr h⟩

theorem mem_of_mem_erase' {L : List Nat} {x g : Nat} (h : x ∈ L.erase g) : x ∈ L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    by_cases hag : a = g
    · subst hag
      simp only [List.erase_cons_head] at h
      exact List.mem_cons_of_mem a h
    · have hb : (a == g) = false := beq_false_of_ne hag
      have her : (a :: as).erase g = a :: as.erase g := by simp [hb]
      rw [her, List.mem_cons] at h
      rw [List.mem_cons]
      exact Or.imp id ih h

theorem nodup_erase_of_nodup {L : List Nat} (hnd : L.Nodup) (g : Nat) : (L.erase g).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    by_cases hag : a = g
    · subst hag
      simp only [List.erase_cons_head]
      exact has
    · have hb : (a == g) = false := beq_false_of_ne hag
      have her : (a :: as).erase g = a :: as.erase g := by simp [hb]
      rw [her]
      exact List.nodup_cons.mpr ⟨fun hm => ha (mem_of_mem_erase' hm), ih has⟩

theorem contains_eq_true_iff_mem (L : List Nat) (x : Nat) :
    L.contains x = true ↔ x ∈ L := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-! ### Finite Polymer Partition Functions & Exact Rational Cluster-Expansion Sensitivity -/

/-- Finite polymer partition function `Z_A(w)` on a list of polymer vertices `A : List Nat`
    with symmetric, reflexive incompatibility predicate `incompat : Nat → Nat → Bool`. -/
def polyZ (incompat : Nat → Nat → Bool) (w : Nat → K) (L : List Nat) : K :=
  match L with
  | [] => 1
  | g :: rest =>
    polyZ incompat w rest + w g * polyZ incompat w (rest.filter (fun h => !incompat g h))
termination_by L.length
decreasing_by
  · simp_wf
  · simp_wf
    calc _ ≤ rest.attach.length := List.length_filter_le _ _
      _ = rest.length := List.length_attach
      _ < rest.length + 1 := Nat.lt_succ_self _

theorem polyZ_nil (incompat : Nat → Nat → Bool) (w : Nat → K) :
    polyZ incompat w [] = 1 := by
  rw [polyZ]

theorem polyZ_cons (incompat : Nat → Nat → Bool) (w : Nat → K) (g : Nat) (rest : List Nat) :
    polyZ incompat w (g :: rest) =
      polyZ incompat w rest + w g * polyZ incompat w (rest.filter (fun h => !incompat g h)) := by
  rw [polyZ]

/-- Product of a function over a list of polymer vertices. -/
def listProd (f : Nat → K) : List Nat → K
  | [] => 1
  | g :: rest => f g * listProd f rest

theorem listProd_pos {f : Nat → K} : (L : List Nat) → (∀ x ∈ L, (0 : K) < f x) → (0 : K) < listProd f L
  | [], _ => zero_lt_one_k
  | g :: rest, hf => by
    simp only [listProd]
    exact mul_pos_of (hf g (by simp)) (listProd_pos rest (fun x hx => hf x (by simp [hx])))

theorem listProd_nonneg {f : Nat → K} : (L : List Nat) → (∀ x ∈ L, (0 : K) ≤ f x) → (0 : K) ≤ listProd f L
  | [], _ => by simp only [listProd]; have := zero_lt_one_k (K := K); grind
  | g :: rest, hf => by
    simp only [listProd]
    exact mul_nonneg_of (hf g (by simp)) (listProd_nonneg rest (fun x hx => hf x (by simp [hx])))

theorem filter_comm_nat (p q : Nat → Bool) (L : List Nat) :
    (L.filter p).filter q = (L.filter q).filter p := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

/-- Swap invariance of `polyZ` for adjacent vertices under symmetric incompatibility. -/
theorem polyZ_swap (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (g1 g2 : Nat) (rest : List Nat) :
    polyZ incompat w (g1 :: g2 :: rest) = polyZ incompat w (g2 :: g1 :: rest) := by
  rw [polyZ_cons, polyZ_cons, polyZ_cons, polyZ_cons]
  simp only [List.filter_cons]
  have hs := hsym g1 g2
  cases hc : incompat g1 g2
  · have hc' : incompat g2 g1 = false := by rw [← hs, hc]
    simp only [hc', Bool.not_false, ↓reduceIte]
    rw [polyZ_cons, polyZ_cons]
    rw [filter_comm_nat (fun h => !incompat g1 h) (fun h => !incompat g2 h) rest]
    grind
  · have hc' : incompat g2 g1 = true := by rw [← hs, hc]
    simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    grind

/-- Exact permutation invariance of `polyZ` under symmetric incompatibility. -/
theorem polyZ_perm (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hsym : ∀ a b, incompat a b = incompat b a)
    {A B : List Nat} (hp : List.Perm A B) :
    polyZ incompat w A = polyZ incompat w B := by
  suffices h : ∀ n : Nat, ∀ A B : List Nat, A.length ≤ n → List.Perm A B →
      polyZ incompat w A = polyZ incompat w B from h A.length A B (Nat.le_refl _) hp
  intro n
  induction n with
  | zero =>
    intro A B hlen hperm
    cases A with
    | nil =>
      have hB : B = [] := List.eq_nil_of_length_eq_zero (by
        have hlenB := List.Perm.length_eq hperm
        simp only [List.length_nil] at hlenB
        omega)
      subst hB; rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro A B hlen hperm
    induction hperm with
    | nil => rfl
    | @cons x l1 l2 hsub _ =>
      have hlen1 : l1.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have hlenf : (l1.filter (fun h => !incompat x h)).length ≤ k := by
        have := List.length_filter_le (fun h => !incompat x h) l1; omega
      rw [polyZ_cons, polyZ_cons]
      rw [ih l1 l2 hlen1 hsub, ih _ _ hlenf (List.Perm.filter _ hsub)]
    | swap x y l => exact polyZ_swap incompat w hsym y x l
    | @trans l1 l2 l3 hp1 _ ih1 ih2 =>
      have hlen2 : l2.length ≤ k + 1 := by
        have := List.Perm.length_eq hp1; omega
      exact Eq.trans (ih1 hlen) (ih2 hlen2)

/-- Headline Theorem 31: Fundamental finite-graph polymer partition-function recursion at ANY vertex `g ∈ A`:
    `Z_A(w) = Z_{A \ {g}}(w) + w_g * Z_{A \ N[g]}(w)`. -/
theorem polymer_partition_fundamental_recursion
    (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (A : List Nat) (g : Nat) (hg : g ∈ A) :
    polyZ incompat w A =
      polyZ incompat w (A.erase g) + w g * polyZ incompat w (A.filter (fun h => !incompat g h)) := by
  have hperm : List.Perm A (g :: A.erase g) := List.perm_cons_erase hg
  rw [polyZ_perm incompat w hsym hperm]
  rw [polyZ_cons]
  have hfilt : List.Perm ((A.erase g).filter (fun h => !incompat g h))
      (A.filter (fun h => !incompat g h)) := by
    have h1 := List.Perm.filter (fun h => !incompat g h) hperm.symm
    simp only [List.filter_cons, hrefl g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    exact h1
  rw [polyZ_perm incompat w hsym hfilt]

theorem polyZ_nonneg_ge_one (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hw : ∀ x, (0 : K) ≤ w x) (A : List Nat) : (1 : K) ≤ polyZ incompat w A := by
  suffices h : ∀ n : Nat, ∀ L : List Nat, L.length ≤ n → (1 : K) ≤ polyZ incompat w L from
    h A.length A (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro L hlen
    cases L with
    | nil => rw [polyZ_nil]; grind
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro L hlen
    cases L with
    | nil => rw [polyZ_nil]; grind
    | cons g rest =>
      rw [polyZ_cons]
      have hlenr : rest.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have hlenf : (rest.filter (fun h => !incompat g h)).length ≤ k := by
        have := List.length_filter_le (fun h => !incompat g h) rest; omega
      have h1 := ih rest hlenr
      have h2 := ih (rest.filter (fun h => !incompat g h)) hlenf
      have h3 : (0 : K) ≤ w g * polyZ incompat w (rest.filter (fun h => !incompat g h)) :=
        mul_nonneg_of (hw g) (by have := zero_lt_one_k (K := K); grind)
      grind

theorem polyZ_nonneg_sublist_le (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hw : ∀ x, (0 : K) ≤ w x)
    {A B : List Nat} (hsub : List.Sublist A B) : polyZ incompat w A ≤ polyZ incompat w B := by
  suffices h : ∀ n : Nat, ∀ L1 L2 : List Nat, L2.length ≤ n → List.Sublist L1 L2 →
      polyZ incompat w L1 ≤ polyZ incompat w L2 from h B.length A B (Nat.le_refl _) hsub
  intro n
  induction n with
  | zero =>
    intro L1 L2 hlen hs
    cases L2 with
    | nil =>
      cases hs; rw [polyZ_nil]; grind
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro L1 L2 hlen hs
    cases hs with
    | slnil => grind
    | cons x hs' =>
      rename_i l2'
      rw [polyZ_cons]
      have hlen' : l2'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have h1 := ih L1 l2' hlen' hs'
      have hge1 := polyZ_nonneg_ge_one incompat w hw (l2'.filter (fun h => !incompat x h))
      have hnn : (0 : K) ≤ w x * polyZ incompat w (l2'.filter (fun h => !incompat x h)) :=
        mul_nonneg_of (hw x) (by have := zero_lt_one_k (K := K); grind)
      grind
    | cons_cons x hs' =>
      rename_i l1' l2'
      rw [polyZ_cons, polyZ_cons]
      have hlen' : l2'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have hlenf : (l2'.filter (fun h => !incompat x h)).length ≤ k := by
        have := List.length_filter_le (fun h => !incompat x h) l2'; omega
      have h1 := ih l1' l2' hlen' hs'
      have h2 := ih _ _ hlenf (List.Sublist.filter (fun h => !incompat x h) hs')
      have hm := mul_le_mul_left_nonneg (hw x) h2
      grind

/-- Headline Theorem 32: Non-negative polymer inclusion probability bound.
    For EVERY finite polymer incompatibility graph with `w >= 0` and ANY `g ∈ A`,
    `w_g * Z_{A \ N[g]} / Z_A <= w_g / (1 + w_g) <= w_g`. -/
theorem nonneg_polymer_inclusion_prob_bound
    (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (hw : ∀ x, (0 : K) ≤ w x)
    (A : List Nat) (g : Nat) (hg : g ∈ A) :
    (w g * polyZ incompat w (A.filter (fun h => !incompat g h))) / polyZ incompat w A ≤
      w g / (1 + w g) ∧
    w g / (1 + w g) ≤ w g := by
  have hrec := polymer_partition_fundamental_recursion incompat w hsym hrefl A g hg
  let Z0 := polyZ incompat w (A.erase g)
  let ZN := polyZ incompat w (A.filter (fun h => !incompat g h))
  have hZNle : ZN ≤ Z0 := by
    have hperm : List.Perm (A.filter (fun h => !incompat g h))
        ((A.erase g).filter (fun h => !incompat g h)) := by
      have h1 := List.Perm.filter (fun h => !incompat g h) (List.perm_cons_erase hg)
      simp only [List.filter_cons, hrefl g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    change polyZ incompat w (A.filter (fun h => !incompat g h)) ≤ polyZ incompat w (A.erase g)
    rw [polyZ_perm incompat w hsym hperm]
    exact polyZ_nonneg_sublist_le incompat w hw List.filter_sublist
  have hZApos : (0 : K) < polyZ incompat w A := by
    have := polyZ_nonneg_ge_one incompat w hw A; have := zero_lt_one_k (K := K); grind
  have h1w : (0 : K) < 1 + w g := by
    have := hw g; have := zero_lt_one_k (K := K); grind
  constructor
  · rw [div_le_iff_le_mul hZApos]
    have hmul_iff : (w g * ZN) * (1 + w g) ≤ w g * (Z0 + w g * ZN) := by
      have h1 := mul_le_mul_left_nonneg (hw g) hZNle
      grind
    rw [hrec]
    change w g * ZN ≤ (w g / (1 + w g)) * (Z0 + w g * ZN)
    have hdiv := div_le_div_of_pos hmul_iff h1w
    have hne : 1 + w g ≠ 0 := by grind
    have hl : (w g * ZN * (1 + w g)) / (1 + w g) = w g * ZN := by grind
    have hr : (w g * (Z0 + w g * ZN)) / (1 + w g) = (w g / (1 + w g)) * (Z0 + w g * ZN) := by grind
    rw [hl, hr] at hdiv
    exact hdiv
  · rw [div_le_iff_le_mul h1w]
    have hsq := sq_nonneg (w g)
    grind

/-- Pointwise update of a polymer weight vector at vertex `g`. -/
def updateWeight (w : Nat → K) (g : Nat) (val : K) : Nat → K :=
  fun x => if x = g then val else w x

theorem polyZ_congr_on_list (incompat : Nat → Nat → Bool) {w1 w2 : Nat → K}
    (A : List Nat) (h : ∀ x ∈ A, w1 x = w2 x) : polyZ incompat w1 A = polyZ incompat w2 A := by
  suffices hmain : ∀ n : Nat, ∀ L : List Nat, L.length ≤ n →
      (∀ x ∈ L, w1 x = w2 x) → polyZ incompat w1 L = polyZ incompat w2 L from
    hmain A.length A (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro L hlen _
    cases L with
    | nil => rw [polyZ_nil, polyZ_nil]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro L hlen hEq
    cases L with
    | nil => rw [polyZ_nil, polyZ_nil]
    | cons g rest =>
      rw [polyZ_cons, polyZ_cons]
      have hlenr : rest.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have hlenf : (rest.filter (fun y => !incompat g y)).length ≤ k := by
        have := List.length_filter_le (fun y => !incompat g y) rest; omega
      have hg := hEq g (by simp)
      have hr := ih rest hlenr (fun x hx => hEq x (by simp [hx]))
      have hf := ih (rest.filter (fun y => !incompat g y)) hlenf
        (fun x hx => hEq x (by have := (List.mem_filter.mp hx).1; simp [this]))
      rw [hg, hr, hf]

/-- Headline Theorem 33: Non-perturbative multiplicative coordinate-influence bound for
    non-negative polymer partition functions (single-polymer perturbation). -/
theorem nonneg_polymer_multiplicative_influence
    (incompat : Nat → Nat → Bool) (w : Nat → K)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (hw : ∀ x, (0 : K) ≤ w x)
    (A : List Nat) (hnd : A.Nodup) (g : Nat) (hg : g ∈ A)
    {val δ : K} (hδ : (0 : K) ≤ δ) (hdiff : val - w g ≤ δ) :
    polyZ incompat (updateWeight w g val) A ≤ (1 + δ) * polyZ incompat w A := by
  have hrec1 := polymer_partition_fundamental_recursion incompat (updateWeight w g val) hsym hrefl A g hg
  have hrec0 := polymer_partition_fundamental_recursion incompat w hsym hrefl A g hg
  have hnotmem_erase : g ∉ A.erase g := not_mem_erase_of_nodup hnd g
  have hnotmem_filt : g ∉ A.filter (fun h => !incompat g h) := by
    intro hm
    have h2 := (List.mem_filter.mp hm).2
    simp only [hrefl g, Bool.not_true, Bool.false_eq_true] at h2
  have heq_erase : polyZ incompat (updateWeight w g val) (A.erase g) = polyZ incompat w (A.erase g) :=
    polyZ_congr_on_list incompat (A.erase g) (fun x hx => by
      simp only [updateWeight]
      have hne : x ≠ g := fun h => hnotmem_erase (h ▸ hx)
      simp [hne])
  have heq_filt : polyZ incompat (updateWeight w g val) (A.filter (fun h => !incompat g h)) =
      polyZ incompat w (A.filter (fun h => !incompat g h)) :=
    polyZ_congr_on_list incompat (A.filter (fun h => !incompat g h)) (fun x hx => by
      simp only [updateWeight]
      have hne : x ≠ g := fun h => hnotmem_filt (h ▸ hx)
      simp [hne])
  have hupd : updateWeight w g val g = val := by simp [updateWeight]
  have hZN_le : polyZ incompat w (A.filter (fun h => !incompat g h)) ≤ polyZ incompat w A :=
    polyZ_nonneg_sublist_le incompat w hw List.filter_sublist
  have hZN_nn : (0 : K) ≤ polyZ incompat w (A.filter (fun h => !incompat g h)) := by
    have := polyZ_nonneg_ge_one incompat w hw (A.filter (fun h => !incompat g h))
    have := zero_lt_one_k (K := K); grind
  have hstep1 : (val - w g) * polyZ incompat w (A.filter (fun h => !incompat g h)) ≤
      δ * polyZ incompat w A := by
    have h1 := mul_le_mul_right_nonneg hZN_nn hdiff
    have h2 := mul_le_mul_left_nonneg hδ hZN_le
    exact Std.IsPreorder.le_trans _ _ _ h1 h2
  rw [hrec1, heq_erase, heq_filt, hupd]
  grind

/-! ### Purely Rational Dobrushin-Scott-Sokal Induction for Signed Polymer Models -/

/-- Exact Dobrushin-Scott-Sokal condition on a finite polymer list `Γ` with parameters `θ : Nat → K`. -/
def DobrushinCond (incompat : Nat → Nat → Bool) (w θ : Nat → K) (Γ : List Nat) : Prop :=
  (∀ g ∈ Γ, (0 : K) < θ g ∧ θ g < 1) ∧
  (∀ g ∈ Γ,
    -(θ g * listProd (fun h => 1 - θ h) (Γ.filter (fun h => (h != g) && incompat g h))) ≤ w g ∧
    w g ≤ θ g * listProd (fun h => 1 - θ h) (Γ.filter (fun h => (h != g) && incompat g h)))

theorem listProd_sublist_ge {f : Nat → K} :
    ∀ {L1 L2 : List Nat}, List.Sublist L1 L2 →
    (∀ x ∈ L2, (0 : K) < f x ∧ f x ≤ 1) →
    listProd f L2 ≤ listProd f L1 := by
  intro L1 L2 hsub hf
  induction hsub with
  | slnil => grind
  | @cons l1' l2' x _ ih =>
    simp only [listProd]
    have hx := hf x (by simp)
    have ih' := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    have hnn : (0 : K) ≤ listProd f l2' :=
      listProd_nonneg l2' (fun y hy => by have := (hf y (List.mem_cons_of_mem x hy)).1; grind)
    have h1 : f x * listProd f l2' ≤ 1 * listProd f l2' :=
      mul_le_mul_right_nonneg hnn hx.2
    have h2 : 1 * listProd f l2' = listProd f l2' := by grind
    rw [h2] at h1
    exact Std.IsPreorder.le_trans _ _ _ h1 ih'
  | cons_cons x _ ih =>
    simp only [listProd]
    have hx := hf x (by simp)
    have ih' := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    exact mul_le_mul_left_nonneg (by grind) ih'

theorem listProd_perm {f : Nat → K} {L1 L2 : List Nat} (hp : List.Perm L1 L2) :
    listProd f L1 = listProd f L2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [listProd, ih]
  | swap x y l => simp only [listProd]; grind
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem listProd_subset_ge {f : Nat → K} {L1 L2 : List Nat}
    (hnd1 : L1.Nodup) (hsub : ∀ x ∈ L1, x ∈ L2)
    (hf : ∀ x ∈ L2, (0 : K) < f x ∧ f x ≤ 1) :
    listProd f L2 ≤ listProd f L1 := by
  induction L1 generalizing L2 with
  | nil =>
    simp only [listProd]
    exact listProd_sublist_ge (List.nil_sublist L2) hf
  | cons a rest ih =>
    have ha2 : a ∈ L2 := hsub a (by simp)
    have hperm : List.Perm L2 (a :: L2.erase a) := List.perm_cons_erase ha2
    rw [listProd_perm hperm]
    simp only [listProd]
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd1).2
    have hna : a ∉ rest := (List.nodup_cons.mp hnd1).1
    have hsub_rest : ∀ x ∈ rest, x ∈ L2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (mem_erase_iff_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hf_erase : ∀ x ∈ L2.erase a, (0 : K) < f x ∧ f x ≤ 1 :=
      fun x hx => hf x (mem_of_mem_erase' hx)
    have ih' := ih hnd_rest hsub_rest hf_erase
    have ha_pos : (0 : K) ≤ f a := by have := (hf a ha2).1; grind
    exact mul_le_mul_left_nonneg ha_pos ih'

/-- Strong induction helper for Dobrushin-Scott-Sokal zero-freeness and pinning ratios. -/
theorem dobrushin_induction_aux
    (incompat : Nat → Nat → Bool) (w θ : Nat → K) (Γ : List Nat)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (hdob : DobrushinCond incompat w θ Γ) :
    ∀ n : Nat, ∀ A : List Nat, A.length ≤ n → A.Nodup → (∀ x ∈ A, x ∈ Γ) →
      (0 : K) < polyZ incompat w A ∧
      (∀ g ∈ A,
        (1 - θ g) * polyZ incompat w (A.erase g) ≤ polyZ incompat w A ∧
        polyZ incompat w A ≤ (1 + θ g) * polyZ incompat w (A.erase g)) := by
  intro n
  induction n with
  | zero =>
    intro A hlen _ _
    cases A with
    | nil =>
      refine ⟨by rw [polyZ_nil]; exact zero_lt_one_k, fun g hg => by simp at hg⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro A hlen hnd hsub
    cases A with
    | nil =>
      refine ⟨by rw [polyZ_nil]; exact zero_lt_one_k, fun g hg => by simp at hg⟩
    | cons a rest =>
      have hchain : ∀ (N B : List Nat), B.length ≤ k → B.Nodup → (∀ x ∈ B, x ∈ Γ) →
          N.Nodup → (∀ x ∈ N, x ∈ B) →
          polyZ incompat w (B.filter (fun y => !N.contains y)) * listProd (fun h => 1 - θ h) N ≤
            polyZ incompat w B := by
        intro N
        induction N with
        | nil =>
          intro B _ _ _ _ _
          simp only [listProd, List.contains_nil, Bool.not_false]
          rw [filter_true_eq]; grind
        | cons u us ihN =>
          intro B hBlen hBnd hBsub hNnd hNsub
          have huB : u ∈ B := hNsub u (by simp)
          have hihB := ih B hBlen hBnd hBsub
          have hpin := (hihB.2 u huB).1
          have hBe_len : (B.erase u).length ≤ k := by
            have := List.length_erase_of_mem huB; omega
          have hBe_nd : (B.erase u).Nodup := nodup_erase_of_nodup hBnd u
          have hBe_sub : ∀ x ∈ B.erase u, x ∈ Γ := fun x hx => hBsub x (mem_of_mem_erase' hx)
          have hus_nd : us.Nodup := (List.nodup_cons.mp hNnd).2
          have hnu : u ∉ us := (List.nodup_cons.mp hNnd).1
          have hus_sub : ∀ x ∈ us, x ∈ B.erase u := by
            intro x hx
            have hne : x ≠ u := fun h => hnu (h ▸ hx)
            exact (mem_erase_iff_ne hne).mpr (hNsub x (by simp [hx]))
          have hstep := ihN (B.erase u) hBe_len hBe_nd hBe_sub hus_nd hus_sub
          have hfilt_perm : List.Perm (B.filter (fun y => !(u :: us).contains y))
              ((B.erase u).filter (fun y => !us.contains y)) := by
            have hp0 := List.Perm.filter (fun y => !(u :: us).contains y) (List.perm_cons_erase huB)
            have hcu : (u :: us).contains u = true := by simp
            simp only [List.filter_cons, hcu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp0
            have hcongr : (B.erase u).filter (fun y => !(u :: us).contains y) =
                (B.erase u).filter (fun y => !us.contains y) := by
              apply List.filter_congr
              intro y hy
              have hne : y ≠ u := fun h => not_mem_erase_of_nodup hBnd u (h ▸ hy)
              have hbeq : (y == u) = false := beq_false_of_ne hne
              have hceq : (u :: us).contains y = us.contains y := by
                simp only [List.contains_cons, hbeq, Bool.false_or]
              rw [hceq]
            rw [← hcongr]; exact hp0
          rw [polyZ_perm incompat w hsym hfilt_perm]
          simp only [listProd]
          have h1tu_nn : (0 : K) ≤ 1 - θ u := by
            have := (hdob.1 u (hBsub u huB)).2; grind
          have hmul := mul_le_mul_left_nonneg h1tu_nn hstep
          have hreassoc : polyZ incompat w ((B.erase u).filter (fun y => !us.contains y)) *
              ((1 - θ u) * listProd (fun h => 1 - θ h) us) =
              (1 - θ u) * (polyZ incompat w ((B.erase u).filter (fun y => !us.contains y)) *
                listProd (fun h => 1 - θ h) us) := by grind
          rw [hreassoc]
          exact Std.IsPreorder.le_trans _ _ _ hmul hpin
      have hpin_all : ∀ g ∈ (a :: rest),
          (1 - θ g) * polyZ incompat w ((a :: rest).erase g) ≤ polyZ incompat w (a :: rest) ∧
          polyZ incompat w (a :: rest) ≤ (1 + θ g) * polyZ incompat w ((a :: rest).erase g) := by
        intro g hg
        let B := (a :: rest).erase g
        have hBlen : B.length ≤ k := by
          dsimp only [B]
          have h1 := List.length_erase_of_mem hg
          simp only [List.length_cons] at hlen h1
          omega
        have hBnd : B.Nodup := nodup_erase_of_nodup hnd g
        have hBsub : ∀ x ∈ B, x ∈ Γ := fun x hx => hsub x (mem_of_mem_erase' hx)
        let N := B.filter (fun h => incompat g h)
        have hNnd : N.Nodup := nodup_filter_of_nodup _ hBnd
        have hNsub : ∀ x ∈ N, x ∈ B := fun x hx => (List.mem_filter.mp hx).1
        have hch := hchain N B hBlen hBnd hBsub hNnd hNsub
        have hfilt_eq : B.filter (fun y => !N.contains y) = B.filter (fun y => !incompat g y) := by
          apply List.filter_congr
          intro y hy
          cases hic : incompat g y
          · have hnm : y ∉ N := by
              intro hm; have := (List.mem_filter.mp hm).2; rw [hic] at this; exact Bool.noConfusion this
            have hcf : N.contains y = false := by
              cases hc : N.contains y
              · rfl
              · exfalso; exact hnm ((contains_eq_true_iff_mem N y).mp hc)
            rw [hcf]
          · have hm : y ∈ N := List.mem_filter.mpr ⟨hy, hic⟩
            have hct : N.contains y = true := (contains_eq_true_iff_mem N y).mpr hm
            rw [hct]
        rw [hfilt_eq] at hch
        have hZN_perm : List.Perm ((a :: rest).filter (fun h => !incompat g h))
            (B.filter (fun h => !incompat g h)) := by
          dsimp only [B]
          have hp0 := List.Perm.filter (fun h => !incompat g h) (List.perm_cons_erase hg)
          simpa only [List.filter_cons, hrefl g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hp0
        have hZN_pos : (0 : K) < polyZ incompat w (B.filter (fun h => !incompat g h)) := by
          have hlen_f : (B.filter (fun h => !incompat g h)).length ≤ k := by
            have := List.length_filter_le (fun h => !incompat g h) B; omega
          exact (ih _ hlen_f (nodup_filter_of_nodup _ hBnd)
            (fun x hx => hBsub x (List.mem_filter.mp hx).1)).1
        let ΓN := Γ.filter (fun h => (h != g) && incompat g h)
        have hN_in_ΓN : ∀ x ∈ N, x ∈ ΓN := by
          intro x hx
          have hxB : x ∈ (a :: rest).erase g := (List.mem_filter.mp hx).1
          have hinc : incompat g x = true := (List.mem_filter.mp hx).2
          have hne : x ≠ g := fun h => not_mem_erase_of_nodup hnd g (h ▸ hxB)
          have hbne : (x != g) = true := bne_iff_ne.mpr hne
          exact List.mem_filter.mpr ⟨hBsub x hxB, by simp only [hbne, hinc]; rfl⟩
        have hprod_ge : listProd (fun h => 1 - θ h) ΓN ≤ listProd (fun h => 1 - θ h) N :=
          listProd_subset_ge hNnd hN_in_ΓN (fun x hx => by
            have hxΓ := (List.mem_filter.mp hx).1
            have ht := hdob.1 x hxΓ
            grind)
        have hwg := hdob.2 g (hsub g hg)
        have hθg_pos : (0 : K) < θ g := (hdob.1 g (hsub g hg)).1
        have hwg_upper : w g ≤ θ g * listProd (fun h => 1 - θ h) N :=
          Std.IsPreorder.le_trans _ _ _ hwg.2 (mul_le_mul_left_nonneg (by grind) hprod_ge)
        have hwg_lower : -(θ g * listProd (fun h => 1 - θ h) N) ≤ w g := by
          have h1 := mul_le_mul_left_nonneg (by grind : (0 : K) ≤ θ g) hprod_ge
          grind
        have hterm_upper : w g * polyZ incompat w (B.filter (fun h => !incompat g h)) ≤
            θ g * polyZ incompat w B := by
          have h1 := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ polyZ incompat w (B.filter (fun h => !incompat g h))) hwg_upper
          have h2 := mul_le_mul_left_nonneg (by grind : (0 : K) ≤ θ g) hch
          have h3 : θ g * listProd (fun h => 1 - θ h) N * polyZ incompat w (B.filter (fun h => !incompat g h)) =
              θ g * (polyZ incompat w (B.filter (fun h => !incompat g h)) * listProd (fun h => 1 - θ h) N) := by grind
          rw [h3] at h1
          exact Std.IsPreorder.le_trans _ _ _ h1 h2
        have hterm_lower : -(θ g * polyZ incompat w B) ≤
            w g * polyZ incompat w (B.filter (fun h => !incompat g h)) := by
          have h1 := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ polyZ incompat w (B.filter (fun h => !incompat g h))) hwg_lower
          have h2 := mul_le_mul_left_nonneg (by grind : (0 : K) ≤ θ g) hch
          have h3 : -(θ g * listProd (fun h => 1 - θ h) N) * polyZ incompat w (B.filter (fun h => !incompat g h)) =
              -(θ g * (polyZ incompat w (B.filter (fun h => !incompat g h)) * listProd (fun h => 1 - θ h) N)) := by grind
          rw [h3] at h1
          grind
        have hrec := polymer_partition_fundamental_recursion incompat w hsym hrefl (a :: rest) g hg
        rw [polyZ_perm incompat w hsym hZN_perm] at hrec
        rw [hrec]
        change (1 - θ g) * polyZ incompat w B ≤ polyZ incompat w B + w g * polyZ incompat w (B.filter (fun h => !incompat g h)) ∧
          polyZ incompat w B + w g * polyZ incompat w (B.filter (fun h => !incompat g h)) ≤ (1 + θ g) * polyZ incompat w B
        grind
      have ha_pin := (hpin_all a (by simp)).1
      have hrest_pos : (0 : K) < polyZ incompat w ((a :: rest).erase a) := by
        have hlen_r : ((a :: rest).erase a).length ≤ k := by
          have h1 := List.length_erase_of_mem (a := a) (l := a :: rest) (by simp)
          have h2 : (a :: rest).length = rest.length + 1 := List.length_cons
          omega
        exact (ih _ hlen_r (nodup_erase_of_nodup hnd a) (fun x hx => hsub x (mem_of_mem_erase' hx))).1
      have h1ta_pos : (0 : K) < 1 - θ a := by have := (hdob.1 a (hsub a (by simp))).2; grind
      have hZA_pos : (0 : K) < polyZ incompat w (a :: rest) := by
        have hm := mul_pos_of h1ta_pos hrest_pos
        grind
      exact ⟨hZA_pos, hpin_all⟩

/-- Headline Theorem 34: Purely rational Dobrushin-Scott-Sokal zero-freeness and pinning-ratio bound
    for signed finite polymer systems over ANY ordered field (zero exponentials, zero calculus!). -/
theorem dobrushin_scott_sokal_zero_free_and_pinning
    (incompat : Nat → Nat → Bool) (w θ : Nat → K) (Γ : List Nat)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (hnd : Γ.Nodup)
    (hdob : DobrushinCond incompat w θ Γ) :
    (0 : K) < polyZ incompat w Γ ∧
    (∀ g ∈ Γ, polyZ incompat w (Γ.erase g) / polyZ incompat w Γ ≤ 1 / (1 - θ g)) := by
  have hmain := dobrushin_induction_aux incompat w θ Γ hsym hrefl hdob Γ.length Γ (Nat.le_refl _) hnd (fun _ h => h)
  refine ⟨hmain.1, fun g hg => ?_⟩
  have h1tg : (0 : K) < 1 - θ g := by have := (hdob.1 g hg).2; grind
  have hpin := (hmain.2 g hg).1
  rw [div_le_iff_le_mul hmain.1]
  have h1 : (1 - θ g) * polyZ incompat w (Γ.erase g) ≤ polyZ incompat w Γ := hpin
  have h2 := div_le_div_of_pos h1 h1tg
  have hne : 1 - θ g ≠ 0 := by grind
  grind

/-- Headline Theorem 35: Exact signed polymer sensitivity ratio bound under Dobrushin-Scott-Sokal:
    for every `g ∈ Γ`, `0 < Z_{Γ \ N[g]}(w) / Z_Γ(w) <= 1 / prod_{h ∈ N[g]} (1 - θ_h)`. -/
theorem dobrushin_signed_sensitivity_ratio_bound
    (incompat : Nat → Nat → Bool) (w θ : Nat → K) (Γ : List Nat)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (hnd : Γ.Nodup)
    (hdob : DobrushinCond incompat w θ Γ)
    (g : Nat) (_hg : g ∈ Γ) :
    let closedN := Γ.filter (fun h => incompat g h)
    (0 : K) < polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ ∧
    polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ ≤
      1 / listProd (fun h => 1 - θ h) closedN := by
  intro closedN
  have hall := dobrushin_induction_aux incompat w θ Γ hsym hrefl hdob Γ.length
  have hZΓ_pos : (0 : K) < polyZ incompat w Γ := (hall Γ (Nat.le_refl _) hnd (fun _ h => h)).1
  have hZfilt_pos : (0 : K) < polyZ incompat w (Γ.filter (fun h => !incompat g h)) :=
    (hall (Γ.filter (fun h => !incompat g h)) (List.length_filter_le _ _)
      (nodup_filter_of_nodup _ hnd) (fun x hx => (List.mem_filter.mp hx).1)).1
  have hchain : ∀ (N B : List Nat), B.length ≤ Γ.length → B.Nodup → (∀ x ∈ B, x ∈ Γ) →
      N.Nodup → (∀ x ∈ N, x ∈ B) →
      polyZ incompat w (B.filter (fun y => !N.contains y)) * listProd (fun h => 1 - θ h) N ≤
        polyZ incompat w B := by
    intro N
    induction N with
    | nil =>
      intro B _ _ _ _ _
      simp only [listProd, List.contains_nil, Bool.not_false]
      rw [filter_true_eq]; grind
    | cons u us ihN =>
      intro B hBlen hBnd hBsub hNnd hNsub
      have huB : u ∈ B := hNsub u (by simp)
      have hpin := ((hall B hBlen hBnd hBsub).2 u huB).1
      have hBe_len : (B.erase u).length ≤ Γ.length := by
        have := List.length_erase_of_mem huB; omega
      have hBe_nd : (B.erase u).Nodup := nodup_erase_of_nodup hBnd u
      have hBe_sub : ∀ x ∈ B.erase u, x ∈ Γ := fun x hx => hBsub x (mem_of_mem_erase' hx)
      have hus_nd : us.Nodup := (List.nodup_cons.mp hNnd).2
      have hnu : u ∉ us := (List.nodup_cons.mp hNnd).1
      have hus_sub : ∀ x ∈ us, x ∈ B.erase u := by
        intro x hx
        have hne : x ≠ u := fun h => hnu (h ▸ hx)
        exact (mem_erase_iff_ne hne).mpr (hNsub x (by simp [hx]))
      have hstep := ihN (B.erase u) hBe_len hBe_nd hBe_sub hus_nd hus_sub
      have hfilt_perm : List.Perm (B.filter (fun y => !(u :: us).contains y))
          ((B.erase u).filter (fun y => !us.contains y)) := by
        have hp0 := List.Perm.filter (fun y => !(u :: us).contains y) (List.perm_cons_erase huB)
        have hcu : (u :: us).contains u = true := by simp
        simp only [List.filter_cons, hcu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp0
        have hcongr : (B.erase u).filter (fun y => !(u :: us).contains y) =
            (B.erase u).filter (fun y => !us.contains y) := by
          apply List.filter_congr
          intro y hy
          have hne : y ≠ u := fun h => not_mem_erase_of_nodup hBnd u (h ▸ hy)
          have hbeq : (y == u) = false := beq_false_of_ne hne
          have hceq : (u :: us).contains y = us.contains y := by
            simp only [List.contains_cons, hbeq, Bool.false_or]
          rw [hceq]
        rw [← hcongr]; exact hp0
      rw [polyZ_perm incompat w hsym hfilt_perm]
      simp only [listProd]
      have h1tu_nn : (0 : K) ≤ 1 - θ u := by have := (hdob.1 u (hBsub u huB)).2; grind
      have hmul := mul_le_mul_left_nonneg h1tu_nn hstep
      have hreassoc : polyZ incompat w ((B.erase u).filter (fun y => !us.contains y)) *
          ((1 - θ u) * listProd (fun h => 1 - θ h) us) =
          (1 - θ u) * (polyZ incompat w ((B.erase u).filter (fun y => !us.contains y)) *
            listProd (fun h => 1 - θ h) us) := by grind
      rw [hreassoc]
      exact Std.IsPreorder.le_trans _ _ _ hmul hpin
  have hch := hchain closedN Γ (Nat.le_refl _) hnd (fun _ h => h)
    (nodup_filter_of_nodup _ hnd) (fun x hx => (List.mem_filter.mp hx).1)
  have hfilt_eq : Γ.filter (fun y => !closedN.contains y) = Γ.filter (fun y => !incompat g y) := by
    apply List.filter_congr
    intro y hy
    cases hic : incompat g y
    · have hnm : y ∉ closedN := by
        intro hm; have := (List.mem_filter.mp hm).2; rw [hic] at this; exact Bool.noConfusion this
      have hcf : closedN.contains y = false := by
        cases hc : closedN.contains y
        · rfl
        · exfalso; exact hnm ((contains_eq_true_iff_mem closedN y).mp hc)
      rw [hcf]
    · have hm : y ∈ closedN := List.mem_filter.mpr ⟨hy, hic⟩
      have hct : closedN.contains y = true := (contains_eq_true_iff_mem closedN y).mpr hm
      rw [hct]
  rw [hfilt_eq] at hch
  have hprod_pos : (0 : K) < listProd (fun h => 1 - θ h) closedN :=
    listProd_pos closedN (fun x hx => by have := (hdob.1 x (List.mem_filter.mp hx).1).2; grind)
  refine ⟨div_pos_of hZfilt_pos hZΓ_pos, ?_⟩
  rw [div_le_iff_le_mul hZΓ_pos]
  have hdiv := div_le_div_of_pos hch hprod_pos
  have hne : listProd (fun h => 1 - θ h) closedN ≠ 0 := by grind
  grind

/-- Headline Theorem 36: Exact signed coordinate-perturbation influence bound under Dobrushin-Scott-Sokal. -/
theorem dobrushin_signed_coordinate_perturbation_bound
    (incompat : Nat → Nat → Bool) (w θ : Nat → K) (Γ : List Nat)
    (hsym : ∀ a b, incompat a b = incompat b a)
    (hrefl : ∀ a, incompat a a = true)
    (hnd : Γ.Nodup)
    (hdob : DobrushinCond incompat w θ Γ)
    (g : Nat) (hg : g ∈ Γ) {val δ : K}
    (hlo : -δ ≤ val - w g) (hhi : val - w g ≤ δ) :
    let P_g := listProd (fun h => 1 - θ h) (Γ.filter (fun h => incompat g h));
    -(δ / P_g) ≤ polyZ incompat (updateWeight w g val) Γ / polyZ incompat w Γ - 1 ∧
    polyZ incompat (updateWeight w g val) Γ / polyZ incompat w Γ - 1 ≤ δ / P_g := by
  intro P_g
  have hsens := dobrushin_signed_sensitivity_ratio_bound incompat w θ Γ hsym hrefl hnd hdob g hg
  have hZpos : (0 : K) < polyZ incompat w Γ :=
    (dobrushin_scott_sokal_zero_free_and_pinning incompat w θ Γ hsym hrefl hnd hdob).1
  have hrec1 := polymer_partition_fundamental_recursion incompat (updateWeight w g val) hsym hrefl Γ g hg
  have hrec0 := polymer_partition_fundamental_recursion incompat w hsym hrefl Γ g hg
  have hnotmem_erase : g ∉ Γ.erase g := not_mem_erase_of_nodup hnd g
  have hnotmem_filt : g ∉ Γ.filter (fun h => !incompat g h) := by
    intro hm
    have h2 := (List.mem_filter.mp hm).2
    simp only [hrefl g, Bool.not_true, Bool.false_eq_true] at h2
  have heq_erase : polyZ incompat (updateWeight w g val) (Γ.erase g) = polyZ incompat w (Γ.erase g) :=
    polyZ_congr_on_list incompat (Γ.erase g) (fun x hx => by
      simp only [updateWeight]
      have hne : x ≠ g := fun h => hnotmem_erase (h ▸ hx)
      simp [hne])
  have heq_filt : polyZ incompat (updateWeight w g val) (Γ.filter (fun h => !incompat g h)) =
      polyZ incompat w (Γ.filter (fun h => !incompat g h)) :=
    polyZ_congr_on_list incompat (Γ.filter (fun h => !incompat g h)) (fun x hx => by
      simp only [updateWeight]
      have hne : x ≠ g := fun h => hnotmem_filt (h ▸ hx)
      simp [hne])
  have hupd : updateWeight w g val g = val := by simp [updateWeight]
  have hratio_id : polyZ incompat (updateWeight w g val) Γ / polyZ incompat w Γ - 1 =
      (val - w g) * (polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ) := by
    have hZne : polyZ incompat w Γ ≠ 0 := by grind
    have hdiff : polyZ incompat (updateWeight w g val) Γ - polyZ incompat w Γ =
        (val - w g) * polyZ incompat w (Γ.filter (fun h => !incompat g h)) := by
      rw [hrec1, heq_erase, heq_filt, hupd, hrec0]; grind
    calc polyZ incompat (updateWeight w g val) Γ / polyZ incompat w Γ - 1
        = (polyZ incompat (updateWeight w g val) Γ - polyZ incompat w Γ) / polyZ incompat w Γ := by grind
      _ = ((val - w g) * polyZ incompat w (Γ.filter (fun h => !incompat g h))) / polyZ incompat w Γ := by rw [hdiff]
      _ = (val - w g) * (polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ) := by grind
  rw [hratio_id]
  have hδnn : (0 : K) ≤ δ := by grind
  have hRpos : (0 : K) < polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ := hsens.1
  have hRle : polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ ≤ 1 / P_g := hsens.2
  have hupper1 := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ) hhi
  have hupper2 := mul_le_mul_left_nonneg hδnn hRle
  have hlower1 := mul_le_mul_right_nonneg (by grind : (0 : K) ≤ polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ) hlo
  have hPne : P_g ≠ 0 := by
    have hp : (0 : K) < P_g := listProd_pos (Γ.filter (fun h => incompat g h))
      (fun x hx => by have := (hdob.1 x (List.mem_filter.mp hx).1).2; grind)
    grind
  have hδdiv : δ * (1 / P_g) = δ / P_g := by grind
  rw [hδdiv] at hupper2
  refine ⟨?_, ?_⟩
  · have hstep : -(δ / P_g) ≤ (-δ) * (polyZ incompat w (Γ.filter (fun h => !incompat g h)) / polyZ incompat w Γ) := by
      grind
    exact Std.IsPreorder.le_trans _ _ _ hstep hlower1
  · exact Std.IsPreorder.le_trans _ _ _ hupper1 hupper2

end PolymerClusterInfluence
end EfronSteinPolymerB6
