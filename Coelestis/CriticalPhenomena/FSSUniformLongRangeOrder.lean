import Mathlib
import Coelestis.CriticalPhenomena.FSSFiniteLongRangeOrder

/-!
# CP-18 · Volume-uniform long-range order on the torus in dimension `d ≥ 3`

**Theory.** The finite-volume core of the Fröhlich–Simon–Spencer long-range-order theorem.
CP-63 (`FSSFiniteLongRangeOrder`) proves, on the periodic box `V = (ZMod L)^d`, that
`E[Σ_k (Σ_x σ_x^k)²] / |V|² ≥ 1 - (N/|V|) Σ_{p ≠ 0} (2/β)/λ_p`. This file bounds the
infrared sum `(1/|V|) Σ_{p ≠ 0} 1/λ_p` by a constant `K(d)` independent of `L` when `d ≥ 3`,
and concludes a lower bound on the squared magnetisation per site squared that is uniform in
the volume: for `β ≥ 4 N K(d)` it is at least `1/2` for every admissible `L`.

**Setting and assumptions.** Vertex set `V = (ZMod L)^d` with `d ≥ 3` (hypothesis `hd`),
`L` even (`hEven`) and `L > 2` (`hL`; the box `L = 2`, where the two neighbour displacements
`±e_i` coincide, is excluded). Coupling `fssUniTorusCoupling β` (`β` on nearest-neighbour pairs)
with `β > 0`; a single-spin space `S` with a finite nonzero a priori measure `μ₀`; a measurable
spin map `σ : S → ℝ^N` with values on the unit sphere (`hUnit`). The definitions
`fssUniGibbsIntegral`, `fssUniTorusCoupling`, `fssUniGibbsMeasure`, `fssUniPairing`,
`fssUniAngle` and `fssUniEigenvalue` repeat, with identical bodies, the `fssLRO*` definitions
of CP-63 (themselves copies of CP-62's `fssFI*`). The constant is
`K(d) = fssUniConstant d = (2^d + 2·3^d) / (8·2^d)`; `K(3) = 31/32`.

**Results.**
* `fssUni_one_sub_cos_ge`: `1 - cos(2π a/L) ≥ 8 m(a)²/L²` with `m(a) = min(a, L - a)`.
* `fssUni_eigenvalue_ge`: `λ_p ≥ 32 m(p_j)²/L²` for every coordinate `j` (`L > 2`).
* `fssUni_card_le`: at most `2s + 1` residues `a` have `m(a) ≤ s`.
* `fssUni_weight_le`: `1/s² - 1/(s+1)² ≤ 2/s³` for `s ≥ 1`.
* `fssUni_infraredSum_le`: `(1/|V|) Σ_{p ≠ 0} 1/λ_p ≤ K(d)` for `d ≥ 3`, `L` even, `L > 2`.
* `fssUniTorusGibbs_longRangeOrder`: `E[Σ_k (Σ_x σ_x^k)²]/|V|² ≥ 1 - 2 N K(d)/β`.
* `fssUniTorusGibbs_longRangeOrder_half`: if `β ≥ 4 N K(d)` the left side is at least `1/2`.

**Proof sketch.** Jordan's inequality in the form `cos x ≤ 1 - 2x²/π²` (`|x| ≤ π`), applied
to `x = 2πa/L` or `x = 2πa/L - 2π`, gives the cosine bound, hence `λ_p ≥ 32 R(p)²/L²` with
`R(p) = max_j m(p_j) ∈ [1, L/2]` for `p ≠ 0`. Writing `n = L/2` and telescoping
`1/R² = 1/(n+1)² + Σ_{s=R}^{n} (1/s² - 1/(s+1)²)`, exchanging the sums and counting
`#{p : R(p) ≤ s} ≤ (2s+1)^d` gives
`Σ_{p≠0} 1/R(p)² ≤ L^d/(n+1)² + Σ_{s=1}^{n} (2/s³)(3s)^d ≤ (2^d + 2·3^d) n^{d-2}`,
which uses `d ≥ 3`. Dividing by `|V| = (2n)^d` yields `K(d)`. The corollaries combine this
with CP-63.

**Not covered.** This is the uniform finite-volume form only: no infinite-volume Gibbs state,
weak limit or spontaneous magnetisation of a limiting state is constructed, and no convergence
of the infrared sum to a lattice Green's-function integral is proved. The constant `K(d)` is
far from optimal. Odd `L`, `L = 2`, `d ≤ 2` and spins off the unit sphere are excluded.

Catalogue: CP-18 (derived from CP-63).
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Inhomogeneous Gibbs integral, identical to `fssLROGibbsIntegral`. -/
noncomputable def fssUniGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on `(ZMod L)^d`, identical to `fssLROTorusCoupling`. -/
noncomputable def fssUniTorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Normalised Gibbs measure, identical to `fssLROGibbsMeasure`. -/
noncomputable def fssUniGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssUniGibbsIntegral μ₀ σ J 0)

/-- The pairing `⟨p, x⟩ = Σ_j p_j x_j` in `ZMod L`, identical to `fssLROPairing`. -/
def fssUniPairing (p x : Fin d → ZMod L) : ZMod L := ∑ j, p j * x j

/-- The angle `2π a.val / L`, identical to `fssLROAngle`. -/
noncomputable def fssUniAngle (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / L

open Classical in
/-- Eigenvalue of the oriented-bond Laplacian at momentum `p`, identical to
`fssLROEigenvalue`. -/
noncomputable def fssUniEigenvalue [NeZero L] (p : Fin d → ZMod L) : ℝ :=
  ∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
    2 * (1 - Real.cos (fssUniAngle (fssUniPairing p z))) else 0

/-- The volume-uniform constant `K(d) = (2^d + 2·3^d)/(8·2^d)`. -/
noncomputable def fssUniConstant (d : ℕ) : ℝ := (2 ^ d + 2 * 3 ^ d) / (8 * 2 ^ d)


/-- Jordan-type cosine bound: `1 - cos(2π a/L) ≥ 8 m²/L²` with `m = min(a.val, L - a.val)`. -/
theorem fssUni_one_sub_cos_ge [NeZero L] (a : ZMod L) :
    8 * ((min a.val (L - a.val) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤
      1 - Real.cos (2 * Real.pi * (a.val : ℝ) / L) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hv : a.val < L := ZMod.val_lt a
  have hpi := Real.pi_pos
  rcases le_total a.val (L - a.val) with h | h
  · rw [min_eq_left h]
    have h2 : (2 * a.val : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * a.val ≤ L)
    have hx : |2 * Real.pi * (a.val : ℝ) / L| ≤ Real.pi := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hLpos]
      nlinarith
    have hc := Real.cos_le_one_sub_mul_cos_sq hx
    have key : 8 * (a.val : ℝ) ^ 2 / L ^ 2 =
        2 / Real.pi ^ 2 * (2 * Real.pi * a.val / L) ^ 2 := by
      field_simp; ring
    rw [key]; linarith
  · rw [min_eq_right h]
    have h2 : (L : ℝ) ≤ 2 * a.val := by exact_mod_cast (by omega : L ≤ 2 * a.val)
    have hvr : (a.val : ℝ) ≤ L := by exact_mod_cast hv.le
    set x := 2 * Real.pi * (a.val : ℝ) / L - 2 * Real.pi with hxdef
    have hcos : Real.cos (2 * Real.pi * (a.val : ℝ) / L) = Real.cos x := by
      rw [hxdef, Real.cos_sub_two_pi]
    have hx : |x| ≤ Real.pi := by
      have hx0 : x ≤ 0 := by
        rw [hxdef, sub_nonpos, div_le_iff₀ hLpos]; nlinarith
      rw [abs_of_nonpos hx0, hxdef, neg_sub, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ hLpos]
      nlinarith
    have hc := Real.cos_le_one_sub_mul_cos_sq hx
    have key : 8 * (((L - a.val : ℕ) : ℝ)) ^ 2 / L ^ 2 = 2 / Real.pi ^ 2 * x ^ 2 := by
      rw [Nat.cast_sub hv.le, hxdef]
      field_simp; ring
    rw [key, hcos]; linarith

/-- For `L > 2`, `λ_p ≥ 32 m(p_j)²/L²` for every coordinate `j`. -/
theorem fssUni_eigenvalue_ge [NeZero L] (hL : 2 < L) (p : Fin d → ZMod L) (j : Fin d) :
    32 * ((min (p j).val (L - (p j).val) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ fssUniEigenvalue p := by
  have hEq : fssUniEigenvalue p = fssFIEigenvalue p := rfl
  rw [hEq, fssFIEigenvalue_eq_of_two_lt hL]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ 1 - Real.cos (2 * Real.pi * ((p i).val : ℝ) / L) :=
    fun i _ => sub_nonneg.2 (Real.cos_le_one _)
  have := Finset.single_le_sum hnn (Finset.mem_univ j)
  have hc := fssUni_one_sub_cos_ge (p j)
  have : (32 : ℝ) * ((min (p j).val (L - (p j).val) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 =
      4 * (8 * ((min (p j).val (L - (p j).val) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
  linarith

/-- At most `2s + 1` residues `a ∈ ZMod L` satisfy `min(a.val, L - a.val) ≤ s`. -/
theorem fssUni_card_le [NeZero L] (s : ℕ) :
    (Finset.univ.filter fun a : ZMod L => min a.val (L - a.val) ≤ s).card ≤ 2 * s + 1 := by
  calc _ ≤ (Finset.range (s + 1) ∪ Finset.Ico (L - s) L).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have hv := ZMod.val_lt a
          simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union,
            Set.mem_Iio, Set.mem_Ico]
          omega
        · intro a _ b _ hab; exact ZMod.val_injective L hab
    _ ≤ (Finset.range (s + 1)).card + (Finset.Ico (L - s) L).card := Finset.card_union_le _ _
    _ ≤ 2 * s + 1 := by simp; omega

/-- Telescoping: `Σ_{s=r}^{n} (1/s² - 1/(s+1)²) = 1/r² - 1/(n+1)²` for `1 ≤ r ≤ n + 1`. -/
private theorem fssUni_telescope (r : ℕ) (hr : 1 ≤ r) :
    ∀ n : ℕ, r ≤ n + 1 → (∑ s ∈ Finset.Icc 1 n,
      (if r ≤ s then 1 / (s : ℝ) ^ 2 - 1 / ((s : ℝ) + 1) ^ 2 else 0)) =
        1 / (r : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro h
    have : r = 1 := by omega
    subst this; simp
  | succ n ih =>
    intro h
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.lt_or_ge (n + 1) r with h' | h'
    · have hr' : r = n + 2 := by omega
      have hz : (∑ s ∈ Finset.Icc 1 n,
          (if r ≤ s then 1 / (s : ℝ) ^ 2 - 1 / ((s : ℝ) + 1) ^ 2 else 0)) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          rw [Finset.mem_Icc] at hs; rw [ite_eq_right (by omega)]
      rw [hz, ite_eq_right (by omega), hr']; push_cast; ring
    · rw [ih h', ite_eq_left h']; push_cast; ring

/-- `1/s² - 1/(s+1)² ≤ 2/s³` for `s ≥ 1`. -/
theorem fssUni_weight_le {s : ℝ} (hs : 1 ≤ s) :
    1 / s ^ 2 - 1 / (s + 1) ^ 2 ≤ 2 / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  ring_nf; nlinarith [pow_pos hs0 3, pow_pos hs0 4, pow_pos hs0 5, pow_pos hs0 6]

/-- Uniform infrared bound for `d ≥ 3`: `(1/|V|) Σ_{p ≠ 0} 1/λ_p ≤ K(d)` for every even
`L > 2`. -/
theorem fssUni_infraredSum_le [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L) :
    1 / (Fintype.card (Fin d → ZMod L) : ℝ) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssUniEigenvalue p ≤
      fssUniConstant d := by
  classical
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
  obtain ⟨n, hn⟩ := hEven
  have hn1 : 1 ≤ n := by omega
  have hLn : L = 2 * n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hLR : (L : ℝ) = 2 * n := by exact_mod_cast hLn
  let μ : ZMod L → ℕ := fun a => min a.val (L - a.val)
  let R : (Fin (e + 3) → ZMod L) → ℕ := fun p => Finset.univ.sup fun j => μ (p j)
  let E := Finset.univ.erase (0 : Fin (e + 3) → ZMod L)
  let w : ℕ → ℝ := fun s => 1 / (s : ℝ) ^ 2 - 1 / ((s : ℝ) + 1) ^ 2
  have hμn : ∀ a, μ a ≤ n := fun a => by
    have := ZMod.val_lt a; simp only [μ]; omega
  have hRn : ∀ p, R p ≤ n := fun p => Finset.sup_le fun j _ => hμn _
  have hR1 : ∀ p ∈ E, 1 ≤ R p := by
    intro p hp
    have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hp
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hp0 (funext hcon)
    have hv := ZMod.val_lt (p j)
    have hv0 : (p j).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    have : 1 ≤ μ (p j) := by simp only [μ]; omega
    exact this.trans (Finset.le_sup (f := fun j => μ (p j)) (Finset.mem_univ j))
  -- Step 1: eigenvalue lower bound in terms of R.
  have hstep1 : ∀ p ∈ E, 1 / fssUniEigenvalue p ≤ (L : ℝ) ^ 2 / 32 * (1 / (R p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => μ (p j))
    have hge := fssUni_eigenvalue_ge hL p j
    have hR : (1 : ℝ) ≤ R p := by exact_mod_cast hR1 p hp
    have hRj : (R p : ℝ) = (μ (p j) : ℝ) := by exact_mod_cast hj
    have hLpos : (0 : ℝ) < L := by positivity
    have hpos : 0 < 32 * (R p : ℝ) ^ 2 / (L : ℝ) ^ 2 := by positivity
    rw [hRj] at hpos ⊢
    calc 1 / fssUniEigenvalue p ≤ 1 / (32 * (μ (p j) : ℝ) ^ 2 / (L : ℝ) ^ 2) :=
          one_div_le_one_div_of_le hpos hge
      _ = _ := by field_simp
  -- Step 2: telescoping identity for each p.
  have hstep2 : ∀ p ∈ E, 1 / (R p : ℝ) ^ 2 =
      1 / ((n : ℝ) + 1) ^ 2 + ∑ s ∈ Finset.Icc 1 n, (if R p ≤ s then w s else 0) := by
    intro p hp
    rw [fssUni_telescope (R p) (hR1 p hp) n (by have := hRn p; omega)]; ring
  -- Step 3: counting.
  have hcount : ∀ s, ((E.filter fun p => R p ≤ s).card : ℝ) ≤ (2 * (s : ℝ) + 1) ^ (e + 3) := by
    intro s
    have h1 : (E.filter fun p => R p ≤ s) ⊆
        Fintype.piFinset fun _ => Finset.univ.filter fun a : ZMod L => μ a ≤ s := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.le_sup (f := fun j => μ (p j))
        (Finset.mem_univ j)).trans hp.2⟩
    have h2 := Finset.card_le_card h1
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : (Finset.univ.filter fun a : ZMod L => μ a ≤ s).card ^ (e + 3) ≤
        (2 * s + 1) ^ (e + 3) := Nat.pow_le_pow_left (fssUni_card_le s) _
    exact_mod_cast h2.trans h3
  have hw0 : ∀ s : ℕ, 1 ≤ s → 0 ≤ w s := fun s hs => by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    simp only [w]
    exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hterm : ∀ s ∈ Finset.Icc 1 n,
      ∑ p ∈ E, (if R p ≤ s then w s else 0) ≤ 2 * 3 ^ (e + 3) * (n : ℝ) ^ e := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs.1
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs.2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hw := fssUni_weight_le hsR
    have hpow : (2 * (s : ℝ) + 1) ^ (e + 3) ≤ (3 * s) ^ (e + 3) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc _ ≤ (3 * (s : ℝ)) ^ (e + 3) * (2 / (s : ℝ) ^ 3) :=
          mul_le_mul ((hcount s).trans hpow) hw (hw0 s hs.1) (by positivity)
      _ = 2 * 3 ^ (e + 3) * (s : ℝ) ^ e := by field_simp; ring
      _ ≤ _ := by gcongr
  have hEcard : (E.card : ℝ) ≤ (L : ℝ) ^ (e + 3) := by
    have : E.card ≤ L ^ (e + 3) := by
      calc E.card ≤ (Finset.univ : Finset (Fin (e + 3) → ZMod L)).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = L ^ (e + 3) := by simp
    exact_mod_cast this
  have hsumR : ∑ p ∈ E, 1 / (R p : ℝ) ^ 2 ≤ (2 ^ (e + 3) + 2 * 3 ^ (e + 3)) * (n : ℝ) ^ (e + 1) := by
    rw [Finset.sum_congr rfl hstep2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_comm]
    have hA : (E.card : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) ≤ 2 ^ (e + 3) * (n : ℝ) ^ (e + 1) := by
      calc (E.card : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) ≤ (2 * (n : ℝ)) ^ (e + 3) * (1 / (n : ℝ) ^ 2) := by
            rw [← hLR]
            exact mul_le_mul hEcard (one_div_le_one_div_of_le (by positivity) (by nlinarith))
              (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    have hB : ∑ s ∈ Finset.Icc 1 n, ∑ p ∈ E, (if R p ≤ s then w s else 0) ≤
        2 * 3 ^ (e + 3) * (n : ℝ) ^ (e + 1) := by
      calc _ ≤ ∑ s ∈ Finset.Icc 1 n, 2 * 3 ^ (e + 3) * (n : ℝ) ^ e := Finset.sum_le_sum hterm
        _ = _ := by simp; ring
    linarith
  have hcardV : (Fintype.card (Fin (e + 3) → ZMod L) : ℝ) = (L : ℝ) ^ (e + 3) := by simp
  rw [hcardV]
  calc 1 / (L : ℝ) ^ (e + 3) * ∑ p ∈ E, 1 / fssUniEigenvalue p
      ≤ 1 / (L : ℝ) ^ (e + 3) * ∑ p ∈ E, (L : ℝ) ^ 2 / 32 * (1 / (R p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep1) (by positivity)
    _ = 1 / (L : ℝ) ^ (e + 3) * ((L : ℝ) ^ 2 / 32) * ∑ p ∈ E, 1 / (R p : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 1 / (L : ℝ) ^ (e + 3) * ((L : ℝ) ^ 2 / 32) *
          ((2 ^ (e + 3) + 2 * 3 ^ (e + 3)) * (n : ℝ) ^ (e + 1)) :=
        mul_le_mul_of_nonneg_left hsumR (by positivity)
    _ = fssUniConstant (e + 3) := by
        rw [hLR, fssUniConstant]; field_simp; ring

/-- Volume-uniform long-range order bound for `d ≥ 3`:
`E[Σ_k (Σ_x σ_x^k)²]/|V|² ≥ 1 - 2 N K(d)/β` for every even `L > 2`. -/
theorem fssUniTorusGibbs_longRangeOrder [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L)
    {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    1 - 2 * N * fssUniConstant d / β ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  have hLRO := fssTorusGibbs_longRangeOrder (d := d) hEven μ₀ hσm hUnit hβ
  have hK := fssUni_infraredSum_le (d := d) hd hEven hL
  refine le_trans ?_ hLRO
  have hsum : (∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssLROEigenvalue p) =
      2 / β * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssUniEigenvalue p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      show 2 / β / fssUniEigenvalue p = _
      ring
  rw [hsum]
  have hN : (0 : ℝ) ≤ 2 * N / β := by positivity
  have hrw : (N : ℝ) / Fintype.card (Fin d → ZMod L) *
      (2 / β * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssUniEigenvalue p) =
      2 * N / β * (1 / (Fintype.card (Fin d → ZMod L) : ℝ) *
        ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 1 / fssUniEigenvalue p) := by ring
  have hmul := mul_le_mul_of_nonneg_left hK hN
  rw [hrw]
  have : 2 * (N : ℝ) * fssUniConstant d / β = 2 * N / β * fssUniConstant d := by ring
  linarith

/-- Volume-uniform long-range order with an explicit threshold: for `d ≥ 3`, every even
`L > 2` and `β ≥ 4 N K(d)`, `E[Σ_k (Σ_x σ_x^k)²]/|V|² ≥ 1/2`. -/
theorem fssUniTorusGibbs_longRangeOrder_half [NeZero L] (hd : 3 ≤ d) (hEven : Even L)
    (hL : 2 < L) {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hLarge : 4 * N * fssUniConstant d ≤ β) :
    1 / 2 ≤
      (∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β))) /
        (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 := by
  refine le_trans ?_ (fssUniTorusGibbs_longRangeOrder hd hEven hL μ₀ hσm hUnit hβ)
  have : 2 * (N : ℝ) * fssUniConstant d / β ≤ 1 / 2 := by
    rw [div_le_iff₀ hβ]; linarith
  linarith

end Coelestis.CriticalPhenomena
