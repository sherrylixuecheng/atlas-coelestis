import Coelestis.Electromagnetism.ReciprocityBoxFlux

open Coelestis.Electromagnetism MeasureTheory Matrix Set

-- Constant source-free fields solve the local Maxwell system at zero frequency.
example (a b : EuclideanSpace ℝ (Fin 3)) (hab : a ≤ b)
    (E H : Fin 3 → ℂ) :
    (∫ _x in Icc a b, E ⬝ᵥ (0 : Fin 3 → ℂ) - E ⬝ᵥ (0 : Fin 3 → ℂ)) =
      ∑ i : Fin 3,
        ((∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux (fun _ => E) (fun _ => H) (fun _ => E) (fun _ => H)
            (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
        (∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux (fun _ => E) (fun _ => H) (fun _ => E) (fun _ => H)
            (WithLp.toLp 2 (i.insertNth (a i) y)) i)) := by
  have hCurl (A : Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
      phasorCurl (fun _ => A) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  exact lorentz_reciprocity_box_flux 0 (fun _ => 0) (fun _ => 0)
    (fun _ => E) (fun _ => H) (fun _ => 0) (fun _ => E) (fun _ => H) (fun _ => 0) a b hab
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (differentiable_const _)
    (by simp [hCurl]) (by simp [hCurl]) (by simp [hCurl]) (by simp [hCurl]) (by simp)
