import N2Classification.RootData

/-!
# Data for the classical Lie algebras, for every rank

Bourbaki labelling, written in terms of an orthogonal basis `eᵢ`:

* `A n` = `𝔰𝔲(n+1)`, `ωᵢ ↦ Λⁱ`;   `(ωᵢ,ωⱼ) = min(i,j)(N - max(i,j))/N`, `N = n+1`.
* `B n` = `𝔰𝔬(2n+1)`, `ωᵢ = e₁+…+eᵢ` (`i<n`), `ωₙ = ½(e₁+…+eₙ)` (spinor).
* `C n` = `𝔰𝔭(2n)` = `𝔲𝔰𝔭(2n)`, `ωᵢ = e₁+…+eᵢ` with `(eᵢ,eᵢ) = ½` (long roots `2eᵢ`).
* `D n` = `𝔰𝔬(2n)`, `ωₙ₋₁, ωₙ = ½(e₁+…+eₙ₋₁ ∓ eₙ)` (the two chiral spinors).

Indices `i, j` below are 0-based.  The Gram matrices are closed formulas; for every rank
that is used they are checked against the Cartan matrix by `SimpleData.Valid`.
-/

namespace N2

def chainCartan (n : Nat) (f : Nat → Nat → Int) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- Off-diagonal entry `-1` between consecutive nodes. -/
def chain (i j : Nat) : Int :=
  if i = j then 2 else if i + 1 = j ∨ j + 1 = i then -1 else 0

def cartanA (n : Nat) : List (List Int) := chainCartan n chain

/-- The prefix vectors `α₁ + … + α_k` (`k = 1, …, L`) in rank `L`. -/
def prefixesA : Nat → List (List Nat)
  | 0 => []
  | L + 1 => (1 :: List.replicate L 0) :: (prefixesA L).map (1 :: ·)

/-- **Positive roots of `A n`** (textbook description): the interval vectors
`αᵢ + αᵢ₊₁ + … + αⱼ`, listed by decreasing start `i`, and for each start by increasing end.
The last one is the highest root `α₁ + … + αₙ`.  (`A` is simply laced, so these are also the
positive coroots.)  For every fixed rank used, `RootsPerm` checks that this list is a
permutation of the output of the root-string algorithm `posRoots`. -/
def rootsA : Nat → List (List Nat)
  | 0 => []
  | m + 1 => (rootsA m).map (0 :: ·) ++ prefixesA (m + 1)

def A (n : Nat) : SimpleData where
  cartan := cartanA n
  rootsL := rootsA n
  corootsL := rootsA n
  D := n + 1
  dsym := List.replicate n (n + 1)
  GD := (List.range n).map fun i => (List.range n).map fun j =>
    (min i j + 1) * (n + 1 - (max i j + 1))

def cartanB (n : Nat) : List (List Int) := chainCartan n fun i j =>
    if i = n - 2 ∧ j = n - 1 then -1 else if i = n - 1 ∧ j = n - 2 then -2 else chain i j

/-- `[2, …, 2, 1]` (length `L`): the coroot `2e₁ = 2(α₁^∨ + ⋯ + α_{L-1}^∨) + α_L^∨` of `B L`. -/
def twoE : Nat → List Nat
  | 0 => []
  | L + 1 => List.replicate L 2 ++ [1]

/-- The positive coroots of `B L` with first index `1` (simple-coroot basis, `α_L^∨ = 2e_L`):
`e₁ - e₂`, then `e₁ - eⱼ, e₁ + eⱼ (j ≥ 3), e₁ + e₂` (as `(e₁ - e₂) + ` the block of `B (L-1)`),
then `2e₁`. -/
def blockB : Nat → List (List Nat)
  | 0 => []
  | 1 => [[1]]
  | L + 2 => (1 :: List.replicate (L + 1) 0) :: ((blockB (L + 1)).map (1 :: ·) ++ [2 :: twoE (L + 1)])

/-- **Positive coroots of `B n`** (textbook description, a root system of type `C n`):
`eᵢ ∓ eⱼ`, `2eᵢ`, grouped by the first index `i` (decreasing).  For every fixed rank used,
`RootsPerm` checks that this is a permutation of `posCoroots`. -/
def corootsB : Nat → List (List Nat)
  | 0 => []
  | m + 1 => (corootsB m).map (0 :: ·) ++ blockB (m + 1)

/-- The positive roots of `B L` with first index `1` (simple-root basis, `α_L = e_L`):
`e₁ - e₂`, then `(e₁ - e₂) +` the block of `B (L-1)` (i.e. `e₁ ∓ eⱼ` for `j ≥ 3` and `e₁`), then
the highest root `e₁ + e₂ = α₁ + 2(α₂ + ⋯ + α_L)`. -/
def rootBlockB : Nat → List (List Nat)
  | 0 => []
  | 1 => [[1]]
  | L + 2 => (1 :: List.replicate (L + 1) 0) ::
      ((rootBlockB (L + 1)).map (1 :: ·) ++ [1 :: List.replicate (L + 1) 2])

/-- **Positive roots of `B n`** (textbook description): `eᵢ ∓ eⱼ`, `eᵢ`, grouped by the first
index; the last one is the highest root `e₁ + e₂`.  Checked against `posRoots` by `RootsPerm`
at fixed rank. -/
def rootsB : Nat → List (List Nat)
  | 0 => []
  | m + 1 => (rootsB m).map (0 :: ·) ++ rootBlockB (m + 1)

/-- `B n`, `n ≥ 2`: `αₙ` short. -/
def B (n : Nat) : SimpleData where
  cartan := cartanB n
  rootsL := rootsB n
  corootsL := corootsB n
  D := 4
  dsym := (List.range n).map fun i => if i = n - 1 then 2 else 4
  GD := (List.range n).map fun i => (List.range n).map fun j =>
    if i = n - 1 ∧ j = n - 1 then n
    else if i = n - 1 then 2 * (j + 1)
    else if j = n - 1 then 2 * (i + 1)
    else 4 * (min i j + 1)

def cartanC (n : Nat) : List (List Int) := chainCartan n fun i j =>
    if i = n - 2 ∧ j = n - 1 then -2 else if i = n - 1 ∧ j = n - 2 then -1 else chain i j

/-- The coroots `e₁ + eⱼ = α₁^∨ + ⋯ + αⱼ₋₁^∨ + 2(αⱼ^∨ + ⋯ + αₙ^∨)` (`j = 2, …, L`) of `C L`
(simple-coroot basis, `α_L^∨ = e_L`). -/
def mixedC : Nat → List (List Nat)
  | 0 => []
  | 1 => []
  | L + 2 => (1 :: List.replicate (L + 1) 2) :: (mixedC (L + 1)).map (1 :: ·)

/-- **Positive coroots of `C n`** in the basis of simple coroots (they form a root system of
type `B n`): `eᵢ - eⱼ`, `eᵢ`, `eᵢ + eⱼ`, grouped by the first index `i` (decreasing).  For
every fixed rank used, `RootsPerm` checks that this is a permutation of `posCoroots`. -/
def corootsC : Nat → List (List Nat)
  | 0 => []
  | m + 1 => (corootsC m).map (0 :: ·) ++ (prefixesA (m + 1) ++ mixedC (m + 1))

/-- The positive roots `e₁ - eⱼ`, `e₁ + eⱼ`, `2e₁` of `C L` with first index `1`
(simple-root basis, `α_L = 2e_L`); `2e₁` (the highest root) last. -/
def rootBlockC (L : Nat) : List (List Nat) :=
  ((List.range (L - 1)).map fun j => List.replicate (j + 1) 1 ++ List.replicate (L - 1 - j) 0) ++
  ((List.range (L - 1)).map fun j =>
    List.replicate (j + 1) 1 ++ List.replicate (L - 2 - j) 2 ++ [1]) ++
  [List.replicate (L - 1) 2 ++ [1]]

/-- **Positive roots of `C n`** (textbook description), grouped by the first index; the last
one is the highest root `2e₁`.  Checked against `posRoots` by `RootsPerm` at fixed rank. -/
def rootsC : Nat → List (List Nat)
  | 0 => []
  | m + 1 => (rootsC m).map (0 :: ·) ++ rootBlockC (m + 1)

/-- `C n`, `n ≥ 2`: `αₙ` long. -/
def C (n : Nat) : SimpleData where
  cartan := cartanC n
  rootsL := rootsC n
  corootsL := corootsC n
  D := 2
  dsym := (List.range n).map fun i => if i = n - 1 then 2 else 1
  GD := (List.range n).map fun i => (List.range n).map fun j => min i j + 1

def cartanD (n : Nat) : List (List Int) := chainCartan n fun i j =>
    if i = j then 2
    else if (i = n - 1 ∧ j = n - 3) ∨ (i = n - 3 ∧ j = n - 1) then -1
    else if (i = n - 1 ∧ j = n - 2) ∨ (i = n - 2 ∧ j = n - 1) then 0
    else chain i j

/-- `[2, …, 2, 1, 1]` (length `L ≥ 2`): the coefficients of `e₁ + e₂ = α₁ + 2(α₂ + ⋯ + α_{L-1}) +
α_L + α_{L+1}` of `D (L+1)` on the nodes `2, …, L+1`. -/
def spD : Nat → List Nat
  | 0 => []
  | 1 => []
  | L + 2 => List.replicate L 2 ++ [1, 1]

/-- The positive roots of `D L` with first index `1` (simple-root basis,
`α_{L-1} = e_{L-1} - e_L`, `α_L = e_{L-1} + e_L`): `e₁ - e₂`, then `(e₁ - e₂) +` the block of
`D (L-1)` (`e₁ ∓ eⱼ`, `j ≥ 3`), then the highest root `e₁ + e₂`.  For `L = 2`: `e₁ ∓ e₂`. -/
def blockD : Nat → List (List Nat)
  | 0 => []
  | 1 => []
  | 2 => [[1, 0], [0, 1]]
  | L + 3 => (1 :: List.replicate (L + 2) 0) ::
      ((blockD (L + 2)).map (1 :: ·) ++ [1 :: spD (L + 2)])

/-- **Positive roots of `D n`** (textbook description): `eᵢ ∓ eⱼ`, grouped by the first
index; the last one is the highest root `e₁ + e₂`.  (`D` is simply laced, so these are also
the positive coroots.)  Checked against `posRoots` by `RootsPerm` at fixed rank. -/
def rootsD : Nat → List (List Nat)
  | 0 => []
  | m + 1 => (rootsD m).map (0 :: ·) ++ blockD (m + 1)

/-- `D n`, `n ≥ 3`: nodes `n-2` and `n-1` (0-based) are both attached to node `n-3`. -/
def D (n : Nat) : SimpleData where
  cartan := cartanD n
  rootsL := rootsD n
  corootsL := rootsD n
  D := 4
  dsym := List.replicate n 4
  GD := (List.range n).map fun i => (List.range n).map fun j =>
    let si := decide (i + 2 ≥ n)   -- spinor node
    let sj := decide (j + 2 ≥ n)
    if si && sj then (if i = j then n else n - 2)
    else if si then 2 * (j + 1)
    else if sj then 2 * (i + 1)
    else 4 * (min i j + 1)

end N2
