import Mathlib

/-!
# NE-16 · Existence and uniqueness of the centered Poisson corrector

For a finite irreducible jump generator with a normalized stationary law,
the generator preserves the centered subspace. Its kernel on that subspace
is trivial by a finite maximum principle and irreducibility. An injective
endomorphism of a finite-dimensional space is surjective, giving the
corrector for any centered drift. This result concerns the equation in
configuration space. Relating corrected traffic to a stochastic long-time
variance remains a separate step.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V]

/-- Backward generator acting on real vertex potentials. -/
noncomputable def networkJumpGenerator (q : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f i := ∑ j, q i j * (f j - f i)
  map_add' f g := by
    ext i
    change (∑ j, q i j * ((f + g) j - (f + g) i)) =
      (∑ j, q i j * (f j - f i)) + (∑ j, q i j * (g j - g i))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext i
    change (∑ j, q i j * ((c • f) j - (c • f) i)) = c * (∑ j, q i j * (f j - f i))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Constants are the only real harmonic functions on an irreducible finite network. -/
theorem network_harmonic_constant [Nonempty V] (q : V → V → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < q a b) i j)
    (f : V → ℝ) (hf : networkJumpGenerator q f = 0) :
    ∃ c : ℝ, ∀ i, f i = c := by
  classical
  obtain ⟨o, _, ho⟩ := Finset.exists_max_image (Finset.univ : Finset V) f Finset.univ_nonempty
  have hmax (i : V) := ho i (Finset.mem_univ i)
  have hstep (i j : V) (hi : f i = f o) (hj : 0 < q i j) : f j = f o := by
    have hn (n : V) : 0 ≤ q i n * (f i - f n) := by
      rw [hi]
      exact mul_nonneg (hq i n) (sub_nonneg.mpr (hmax n))
    have hsum : (∑ n, q i n * (f i - f n)) = 0 := by
      have hf' : (∑ n, q i n * (f n - f i)) = 0 := congrFun hf i
      calc
        _ = -(∑ n, q i n * (f n - f i)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro n _
          ring
        _ = 0 := by rw [hf', neg_zero]
    have hjle : q i j * (f i - f j) ≤ ∑ n, q i n * (f i - f n) :=
      Finset.single_le_sum (f := fun n => q i n * (f i - f n))
        (fun n _ => hn n) (Finset.mem_univ j)
    have hz : q i j * (f i - f j) = 0 :=
      le_antisymm (hjle.trans_eq hsum) (hn j)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hj.ne')
    exact he.symm.trans hi
  have hpath (i : V) (h : Relation.ReflTransGen (fun a b => 0 < q a b) o i) :
      f i = f o := by
    induction h with
    | refl => rfl
    | tail _ hj ih => exact hstep _ _ ih hj
  exact ⟨f o, fun i => hpath i (hirr o i)⟩

/-- A centered source has a unique centered solution to the stationary
Poisson equation of a finite irreducible generator. -/
theorem network_poisson_corrector [Nonempty V] (q : V → V → ℝ) (π s : V → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < q a b) i j)
    (hπ : ∑ i, π i = 1)
    (hstat : ∀ f, ∑ i, π i * (networkJumpGenerator q f) i = 0)
    (hs : ∑ i, π i * s i = 0) :
    ∃! f : V → ℝ, (∑ i, π i * f i = 0) ∧ networkJumpGenerator q f = s := by
  classical
  let average : (V → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i : V, π i • LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i
  have havg (f : V → ℝ) : average f = ∑ i, π i * f i := by
    simp [average, LinearMap.sum_apply, smul_eq_mul]
  let Z := LinearMap.ker average
  let L : Z →ₗ[ℝ] Z :=
    LinearMap.codRestrict Z ((networkJumpGenerator q).domRestrict Z) (fun f => by
      change average (networkJumpGenerator q f) = 0
      rw [havg, hstat])
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hf₀ : networkJumpGenerator q f = 0 := congrArg Subtype.val hf
    obtain ⟨c, hc⟩ := network_harmonic_constant q hq hirr f hf₀
    have hcenter : average f = 0 := f.property
    rw [havg, show (f : V → ℝ) = fun _ => c from funext hc, ← Finset.sum_mul, hπ,
      one_mul] at hcenter
    apply Subtype.ext
    exact funext fun i => (hc i).trans hcenter
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  let sZ : Z := ⟨s, by change average s = 0; rw [havg, hs]⟩
  obtain ⟨f, hf⟩ := hsurj sZ
  refine ⟨f, ⟨?_, congrArg Subtype.val hf⟩, ?_⟩
  · have he : average f = 0 := f.property
    rwa [havg] at he
  · intro g hg
    let gZ : Z := ⟨g, by change average g = 0; rw [havg, hg.1]⟩
    have hgf : L gZ = L f := by
      apply Subtype.ext
      change networkJumpGenerator q g = networkJumpGenerator q f
      rw [hg.2, show networkJumpGenerator q f = s from congrArg Subtype.val hf]
    exact congrArg Subtype.val (hinj hgf)

end Coelestis.Nonequilibrium
