import Coelestis.CriticalPhenomena.SimonLiebVertexCut
import GibbsMeasure.Model.GKSInequalities

/-!
# CP-45 · The Simon–Lieb finite-size criterion on a translation-invariant lattice

Version: finite zero-field ferromagnetic Ising models whose sites form one finite
ambient lattice `Fin n` (for example a torus) with a family of translations
`T x`, a translation-invariant bond set `A`, translation-invariant couplings
`J ≥ 0` and a translation-invariant integer distance. Every finite volume is a
bond set `E ⊆ A` with free boundary; spins of sites not touched by `E` are free
and cancel from normalized correlations.

One finite template `S₀ ∋ o` with internal bonds `I₀` and boundary `B₀`
(every other bond of `A` meets `S₀` only in `B₀`) is tested once: if
`∑_{z ∈ B₀} ⟨σ_o σ_z⟩_{I₀} ≤ q < 1`, then in **every** volume `E ⊆ A`
`⟨σ_x σ_y⟩_E ≤ exp((d(x,y)/R - 1) log q)`, with `R` the template radius.
The bound is uniform in the volume `E`.

Proof: at each centre `x` take the translated template, with its internal
bonds cut down to `E`. GKS monotonicity in the bonds (vendored
`GibbsMeasure` `corr_mono`) bounds the cut-down boundary correlations by the
translated template's, and translation invariance turns those into the
template's. CP-21.2 (`simon_lieb_gibbs_decay`) then gives the decay.

Not covered: the infinite-volume limit on `ℤᵈ` and the identification of the
criterion's threshold with the critical temperature.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.CriticalPhenomena.SimonCut

open scoped BigOperators
open MeasureTheory.GibbsMeasure

variable {n : ℕ}

/-- Translation of a bond by a site permutation. -/
def bondMap (τ : Equiv.Perm (Fin n)) : Fin n × Fin n ↪ Fin n × Fin n :=
  (τ.prodCongr τ).toEmbedding

/-- The site set of a bond, empty for a loop (whose pair product is one). -/
private def bondSites (e : Fin n × Fin n) : Finset (Fin n) :=
  if e.1 = e.2 then ∅ else {e.1, e.2}

private theorem pair_eq_spin (e : Fin n × Fin n) (s : Fin n → Bool) :
    pair e s = spin (s e.1) * spin (s e.2) := by
  unfold pair spin
  cases s e.1 <;> cases s e.2 <;> norm_num

private theorem pair_eq_monomial (e : Fin n × Fin n) (s : Fin n → Bool) :
    pair e s = GKS.spinMonomial (bondSites e) s := by
  by_cases h : e.1 = e.2
  · simp [bondSites, h, GKS.spinMonomial, pair]
  · simp only [bondSites, h, ite_false, GKS.spinMonomial]
    rw [Finset.prod_pair h, pair_eq_spin]

private theorem weight_eq_gks (J : Fin n × Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (s : Fin n → Bool) :
    weight J E s = GKS.weight bondSites (fun e => if e ∈ E then J e else 0) s := by
  rw [weight, GKS.weight, GKS.energy, ← Real.exp_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ E)) (by
    intro e he
    simp only [Finset.mem_filter] at he
    simp [he.2]), add_zero]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [he, ite_true, pair_eq_monomial]

private theorem spinPow_pair (x y : Fin n) (s : Fin n → Bool) :
    GKS.spinPow (Pi.single x 1 + Pi.single y 1) s = pair (x, y) s := by
  have hsingle : ∀ z : Fin n, GKS.spinPow (Pi.single z 1) s = spin (s z) := by
    intro z
    rw [GKS.spinPow, Finset.prod_eq_single z]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [GKS.spinPow_add, hsingle, hsingle, pair_eq_spin]

private theorem corr_eq_gks (J : Fin n × Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (x y : Fin n) :
    corr J E x y = GKS.corr bondSites (fun e => if e ∈ E then J e else 0)
      (Pi.single x 1 + Pi.single y 1) := by
  simp only [corr, GKS.corr, GKS.unnorm, GKS.partition, weight_eq_gks, spinPow_pair]

/-- GKS monotonicity in the bond set: for nonnegative couplings, adding bonds
cannot decrease a two-point function. -/
theorem corr_mono_bonds (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {E E' : Finset (Fin n × Fin n)} (hEE : E ⊆ E') (x y : Fin n) :
    corr J E x y ≤ corr J E' x y := by
  rw [corr_eq_gks, corr_eq_gks]
  refine GKS.corr_mono bondSites (fun e => ?_) (fun e => ?_) _
  · split_ifs
    · exact hJ e
    · exact le_rfl
  · by_cases h : e ∈ E
    · simp only [h, hEE h, ite_true, le_refl]
    · simp only [h, ite_false]
      split_ifs
      · exact hJ e
      · exact le_rfl

/-- Translation invariance: relabelling the sites by a permutation that
preserves the couplings carries two-point functions to two-point functions. -/
theorem corr_map_perm (J : Fin n × Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (hJτ : ∀ e : Fin n × Fin n, J (τ e.1, τ e.2) = J e)
    (E : Finset (Fin n × Fin n)) (x y : Fin n) :
    corr J (E.map (bondMap τ)) (τ x) (τ y) = corr J E x y := by
  let Φ : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr τ (Equiv.refl Bool)
  have hΦ : ∀ (s : Fin n → Bool) (a : Fin n), Φ s (τ a) = s a := by
    intro s a
    simp [Φ, Equiv.arrowCongr_apply]
  have hw : ∀ s, weight J (E.map (bondMap τ)) (Φ s) = weight J E s := by
    intro s
    rw [weight, weight, Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ => ?_
    show Real.exp (J (τ e.1, τ e.2) * pair (τ e.1, τ e.2) (Φ s)) = _
    rw [hJτ e]
    unfold pair
    simp only [hΦ]
  have hp : ∀ s, pair (τ x, τ y) (Φ s) = pair (x, y) s := by
    intro s
    unfold pair
    simp only [hΦ]
  unfold corr
  rw [← Φ.sum_comp, ← Φ.sum_comp (fun s => weight J (E.map (bondMap τ)) s)]
  simp only [hw, hp]

/-- **Simon–Lieb finite-size criterion** (Lieb's restricted-volume form).
On a finite lattice with translations `T x` (`T x o = x`) preserving the bond
set `A`, the couplings and the distance, let one template `S₀ ∋ o` of radius
`R` have internal bonds `I₀` and boundary `B₀`, with every other bond of
`A` meeting `S₀` only in `B₀`. If the template boundary mass
`∑_{z ∈ B₀} ⟨σ_o σ_z⟩_{I₀}` is at most `q < 1`, then every free-boundary
volume `E ⊆ A` obeys `⟨σ_x σ_y⟩_E ≤ exp((d(x,y)/R - 1) log q)`. -/
theorem simon_lieb_finite_size_criterion (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (A : Finset (Fin n × Fin n)) (T : Fin n → Equiv.Perm (Fin n)) (o : Fin n)
    (hTo : ∀ x, T x o = x)
    (hJT : ∀ x (e : Fin n × Fin n), J (T x e.1, T x e.2) = J e)
    (hAT : ∀ x (e : Fin n × Fin n), (T x e.1, T x e.2) ∈ A ↔ e ∈ A)
    (d : Fin n → Fin n → ℕ) (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hdT : ∀ x a b, d (T x a) (T x b) = d a b)
    (S₀ B₀ : Finset (Fin n)) (I₀ : Finset (Fin n × Fin n)) (hoS : o ∈ S₀)
    (hI₀ : ∀ e ∈ I₀, e.1 ∈ S₀ ∧ e.2 ∈ S₀)
    (hB₀ : ∀ e ∈ A, e ∉ I₀ → (e.1 ∈ S₀ → e.1 ∈ B₀) ∧ (e.2 ∈ S₀ → e.2 ∈ B₀))
    (R : ℕ) (hR : 0 < R) (hball : ∀ y ∈ S₀, d o y < R) (hrange : ∀ z ∈ B₀, d o z ≤ R)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (hmass : (∑ z ∈ B₀, corr J I₀ o z) ≤ q)
    (E : Finset (Fin n × Fin n)) (hEA : E ⊆ A) (x y : Fin n) :
    corr J E x y ≤ Real.exp (((d x y : ℝ) / (R : ℝ) - 1) * Real.log q) := by
  classical
  refine simon_lieb_gibbs_decay J hJ E (fun x => I₀.map (bondMap (T x)) ∩ E)
    (fun x => S₀.map (T x).toEmbedding) (fun x => B₀.map (T x).toEmbedding) d R q hR hq hq1
    htri (fun x => Finset.inter_subset_right) ?_ ?_ ?_ ?_ ?_ ?_ x y
  · intro x
    exact Finset.mem_map.mpr ⟨o, hoS, hTo x⟩
  · intro x y hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have h := hdT x o y'
    rw [hTo x] at h
    rw [Equiv.coe_toEmbedding, h]
    exact hball y' hy'
  · intro x z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
    have h := hdT x o z'
    rw [hTo x] at h
    rw [Equiv.coe_toEmbedding, h]
    exact hrange z' hz'
  · intro x e he
    obtain ⟨he, -⟩ := Finset.mem_inter.mp he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    simp only [bondMap, Equiv.coe_toEmbedding, Equiv.prodCongr_apply]
    exact ⟨Finset.mem_map_of_mem _ (hI₀ e' he').1, Finset.mem_map_of_mem _ (hI₀ e' he').2⟩
  · intro x e he
    obtain ⟨heE, heI⟩ := Finset.mem_sdiff.mp he
    let e' : Fin n × Fin n := ((T x).symm e.1, (T x).symm e.2)
    have hee' : e = (T x e'.1, T x e'.2) := by simp [e']
    have he'A : e' ∈ A := (hAT x e').mp (hee' ▸ hEA heE)
    have he'I : e' ∉ I₀ := by
      intro h
      apply heI
      refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨e', h, ?_⟩, heE⟩
      simp [bondMap, e']
    obtain ⟨h1, h2⟩ := hB₀ e' he'A he'I
    constructor
    · intro hs
      obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hs
      have : a = e'.1 := by simp [e', ← hae]
      exact Finset.mem_map.mpr ⟨e'.1, h1 (this ▸ ha), by simp [e']⟩
    · intro hs
      obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hs
      have : a = e'.2 := by simp [e', ← hae]
      exact Finset.mem_map.mpr ⟨e'.2, h2 (this ▸ ha), by simp [e']⟩
  · intro x
    calc (∑ z ∈ B₀.map (T x).toEmbedding, corr J (I₀.map (bondMap (T x)) ∩ E) x z)
        ≤ ∑ z ∈ B₀.map (T x).toEmbedding, corr J (I₀.map (bondMap (T x))) x z :=
          Finset.sum_le_sum fun z _ => corr_mono_bonds J hJ Finset.inter_subset_left x z
      _ = ∑ z ∈ B₀, corr J I₀ o z := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h := corr_map_perm J (T x) (hJT x) I₀ o z
          rw [hTo x] at h
          rw [Equiv.coe_toEmbedding, h]
      _ ≤ q := hmass

end Coelestis.CriticalPhenomena.SimonCut
