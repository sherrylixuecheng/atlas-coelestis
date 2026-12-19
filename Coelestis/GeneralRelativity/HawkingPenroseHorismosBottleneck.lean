import Coelestis.GeneralRelativity.HawkingPenroseCompactLevel
import Mathlib.Topology.Connected.Clopen

/-!
# Compact future horismos as a causal bottleneck (GR-14 supplement)

Suppose a closed causal future contains an open chronological future and
their difference is compact. A path from outside the causal future into
the chronological future has to meet that difference. Otherwise their
preimages on the path interval would coincide, yielding a nontrivial
clopen subset of a connected interval. Escaping ordered endpoint sequences
then give the compact bottleneck used in the Hawking–Penrose argument
without a global time coordinate. The Lorentzian construction of the
compact horismos and extraction of the maximizing causal geodesic are inputs.
-/

open Set Filter

namespace Coelestis.GeneralRelativity

set_option autoImplicit false


/-- Any path entering the chronological future from outside the causal
future meets its horismos. -/
theorem hawking_penrose_path_meets_horismos {M : Type*} [TopologicalSpace M]
    {J I : Set M} (hJ : IsClosed J) (hI : IsOpen I) (hSub : I ⊆ J)
    {p q : M} (hp : p ∉ J) (hq : q ∈ I) (γ : Path p q) :
    ∃ s, γ s ∈ J \ I := by
  by_contra hNo
  have hPreimage : γ ⁻¹' J = γ ⁻¹' I := by
    apply Set.Subset.antisymm _ (Set.preimage_mono hSub)
    intro s hs
    by_contra hn
    exact hNo ⟨s, hs, hn⟩
  have hOpenPreimage : IsOpen (γ ⁻¹' J) := by
    rw [hPreimage]
    exact hI.preimage γ.continuous
  have hClopen : IsClopen (γ ⁻¹' J) := ⟨hJ.preimage γ.continuous, hOpenPreimage⟩
  have hNonempty : (γ ⁻¹' J).Nonempty :=
    ⟨1, by simpa only [mem_preimage, γ.target] using hSub hq⟩
  have hAll := hClopen.eq_univ hNonempty
  have hZero : (0 : unitInterval) ∈ γ ⁻¹' J := by
    rw [hAll]
    exact Set.mem_univ _
  exact hp (by simpa only [mem_preimage, γ.source] using hZero)

/-- A compact horismos separates ordered escaping endpoints and supplies
the compact bottleneck in the existing causal-geodesic interface. -/
theorem hawking_penrose_horismos_bottleneck {M : Type*} [TopologicalSpace M]
    (chronological : M → M → Prop) {J I : Set M}
    (hJ : IsClosed J) (hI : IsOpen I) (hSub : I ⊆ J)
    (hCompact : IsCompact (J \ I)) (p q : ℕ → M)
    (hOrdered : ∀ n, chronological (p n) (q n))
    (hEscape : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, p n ∉ K ∧ q n ∉ K)
    (hOutside : ∀ n, p n ∉ J) (hInside : ∀ n, q n ∈ I)
    (hPaths : ∀ n, Nonempty (Path (p n) (q n))) :
    CompactTimeBottleneck chronological (J \ I) := by
  exact ⟨hCompact, p, q, hOrdered, hEscape, hPaths, fun n γ =>
    hawking_penrose_path_meets_horismos hJ hI hSub (hOutside n) (hInside n) γ⟩
end Coelestis.GeneralRelativity
