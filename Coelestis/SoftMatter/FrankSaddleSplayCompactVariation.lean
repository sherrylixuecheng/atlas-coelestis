import Coelestis.SoftMatter.FrankFrameBoundary
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Frank saddle-splay under compactly supported variations (PS-15)

Two globally C² fields that agree off a compact set have the same
saddle-splay flux on the faces of any box enclosing that set strictly.
The density difference also vanishes off the compact set, so its integral
over any region containing the set is zero. This gives interior
variation invariance for the saddle-splay term of the Frank energy with a
constant coefficient. This comparison does not require boundary
regularity, and it does not identify the flux on a curved boundary.
-/

set_option autoImplicit false
open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.SoftMatter

/-- The Cartesian director gradient, with row i and column j equal to ∂ⱼnᵢ. -/
noncomputable def frankDirectorGradient (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun y => n y i) x (Pi.single j 1)

private theorem frank_gradient_components
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : ContDiff ℝ 2 n) (i j : Fin 3) :
    ContDiff ℝ 1 (fun x => frankDirectorGradient n x i j) := by
  have hComponent : ContDiff ℝ 2 (fun x => n x i) := contDiff_pi.mp hn i
  exact (hComponent.fderiv_right (by decide)).clm_apply contDiff_const

private theorem frank_box_integrable
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : ContDiff ℝ 2 n) (a b : Fin 3 → ℝ) :
    IntegrableOn (fun x => frankSaddleDensity (frankDirectorGradient n x)) (Icc a b) := by
  have hEntry (i j : Fin 3) : Continuous (fun x => frankDirectorGradient n x i j) :=
    (frank_gradient_components n hn i j).continuous
  have hTr : Continuous (fun x => (frankDirectorGradient n x).trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum Finset.univ fun i _ => hEntry i i
  have hTrSq : Continuous (fun x => (frankDirectorGradient n x * frankDirectorGradient n x).trace) := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => (hEntry i j).mul (hEntry j i)
  exact ((hTr.pow 2).sub hTrSq).continuousOn.integrableOn_compact isCompact_Icc

private theorem frank_smooth_box_flux
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : ContDiff ℝ 2 n) :
    (∫ x in Icc a b, frankSaddleDensity (frankDirectorGradient n x)) =
      ∑ j : Fin 3,
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (b j) x))
            (frankDirectorGradient n (j.insertNth (b j) x)) j) -
        (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (a j) x))
            (frankDirectorGradient n (j.insertNth (a j) x)) j)) := by
  let Dn := fun (x : Fin 3 → ℝ) (i : Fin 3) => fderiv ℝ (fun y => n y i) x
  let DA := fun (x : Fin 3 → ℝ) (i j : Fin 3) =>
    fderiv ℝ (fun y => frankDirectorGradient n y i j) x
  have hComponent (i : Fin 3) : ContDiff ℝ 2 (fun x => n x i) :=
    contDiff_pi.mp hn i
  refine frank_saddleSplay_box_flux a b hab n (frankDirectorGradient n) Dn DA
    (fun x i => ((hComponent i).differentiable (by decide) x).hasFDerivAt)
    (fun x i j => ((frank_gradient_components n hn i j).differentiable (by decide) x).hasFDerivAt)
    (fun _ _ _ => rfl) ?_ (frank_box_integrable n hn a b)
  intro x i j k
  have hDeriv : DifferentiableAt ℝ (fderiv ℝ (fun y => n y i)) x :=
    ((hComponent i).fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  have hSecond (a b : Fin 3) :
      DA x i a (Pi.single b 1) =
        fderiv ℝ (fderiv ℝ (fun y => n y i)) x (Pi.single b 1) (Pi.single a 1) := by
    simp [DA, frankDirectorGradient,
      fderiv_clm_apply hDeriv (differentiableAt_const (Pi.single a (1 : ℝ)))]
  rw [hSecond, hSecond]
  exact ((hComponent i).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- A compactly supported change of the director has zero integrated
saddle-splay density difference on any region containing the support. -/
theorem frank_saddleSplay_compactVariation
    (D K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (hKD : K ⊆ D)
    (n m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) (hAgree : EqOn n m Kᶜ) :
    (∫ x in D, frankSaddleDensity (frankDirectorGradient n x) -
      frankSaddleDensity (frankDirectorGradient m x)) = 0 := by
  obtain ⟨r, hr, hBound⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Fin 3 → ℝ)
  let a : Fin 3 → ℝ := fun _ => -(r + 1)
  let b : Fin 3 → ℝ := fun _ => r + 1
  have hab : a ≤ b := fun _ => by dsimp [a, b]; linarith
  have hStrict {x : Fin 3 → ℝ} (hx : x ∈ K) (i : Fin 3) : a i < x i ∧ x i < b i := by
    have hNorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hBound hx
    have hCoord : |x i| ≤ r := (norm_le_pi_norm x i).trans hNorm
    have := abs_le.mp hCoord
    dsimp [a, b]
    constructor <;> linarith
  have hBox : K ⊆ Icc a b := fun _ hx =>
    ⟨fun i => (hStrict hx i).1.le, fun i => (hStrict hx i).2.le⟩
  have hGrad {x : Fin 3 → ℝ} (hx : x ∉ K) :
      frankDirectorGradient n x = frankDirectorGradient m x := by
    have hEq : n =ᶠ[𝓝 x] m :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Kᶜ from hK.isClosed.isOpen_compl.mem_nhds hx).mono hAgree
    ext i j
    unfold frankDirectorGradient
    have hLocal : (fun y => n y i) =ᶠ[𝓝 x] fun y => m y i :=
      hEq.mono fun _ hy => congrFun hy i
    rw [hLocal.fderiv_eq]
  have hFlux (c : Fin 3 → ℝ) (hc : c = a ∨ c = b) (j : Fin 3) (x : Fin 2 → ℝ) :
      frankSaddleSplayCurrent (n (j.insertNth (c j) x))
        (frankDirectorGradient n (j.insertNth (c j) x)) j =
      frankSaddleSplayCurrent (m (j.insertNth (c j) x))
        (frankDirectorGradient m (j.insertNth (c j) x)) j := by
    have hOut : j.insertNth (c j) x ∉ K := by
      intro hx
      have h := hStrict hx j
      rw [Fin.insertNth_apply_same] at h
      rcases hc with rfl | rfl
      · exact (lt_irrefl _ h.1)
      · exact (lt_irrefl _ h.2)
    rw [hGrad hOut, hAgree hOut]
  have hBoxEq : (∫ x in Icc a b, frankSaddleDensity (frankDirectorGradient n x)) =
      ∫ x in Icc a b, frankSaddleDensity (frankDirectorGradient m x) := by
    rw [frank_smooth_box_flux a b hab n hn, frank_smooth_box_flux a b hab m hm]
    simp_rw [hFlux a (.inl rfl), hFlux b (.inr rfl)]
  let f := fun x => frankSaddleDensity (frankDirectorGradient n x) -
    frankSaddleDensity (frankDirectorGradient m x)
  have hZero (x : Fin 3 → ℝ) (hx : x ∉ K) : f x = 0 := by
    simp [f, hGrad hx]
  change (∫ x in D, f x) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hZero x (fun h => hx (hKD h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
      (fun x hx => hZero x (fun h => hx (hBox h)))]
  unfold f
  rw [integral_sub (frank_box_integrable n hn a b) (frank_box_integrable m hm a b), hBoxEq, sub_self]

/-- When the two saddle-splay densities are integrable on the region,
an interior compactly supported variation preserves the saddle-splay energy. -/
theorem frank_saddleSplay_integral_eq_of_compactVariation
    (D K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (hKD : K ⊆ D)
    (n m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) (hAgree : EqOn n m Kᶜ)
    (hnInt : IntegrableOn (fun x => frankSaddleDensity (frankDirectorGradient n x)) D)
    (hmInt : IntegrableOn (fun x => frankSaddleDensity (frankDirectorGradient m x)) D) :
    (∫ x in D, frankSaddleDensity (frankDirectorGradient n x)) =
      ∫ x in D, frankSaddleDensity (frankDirectorGradient m x) := by
  have h := frank_saddleSplay_compactVariation D K hK hKD n m hn hm hAgree
  rwa [integral_sub hnInt hmInt, sub_eq_zero] at h

end Coelestis.SoftMatter
