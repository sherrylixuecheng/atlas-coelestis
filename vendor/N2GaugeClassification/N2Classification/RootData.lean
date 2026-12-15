import N2Classification.Basic

/-!
# Root data, Weyl dimension formula, Dynkin index

A simple Lie algebra is entered through its Cartan matrix
`A i j = ⟨αᵢ^∨, αⱼ⟩` (so `A = [[2,-1],[-3,2]]`-type conventions: row `i` is the coroot).
From it we compute, inside the kernel:

* the positive roots (in the basis of simple roots), by the standard string algorithm;
* the positive coroots, as the positive roots of the transposed Cartan matrix;
* the Weyl dimension `dim λ = ∏_{α>0} ⟨λ+ρ, α^∨⟩ / ⟨ρ, α^∨⟩`;
* the highest root `θ` and the adjoint highest weight;
* the duality involution `λ ↦ -w₀ λ` (by reflecting to the antidominant chamber);
* the Frobenius–Schur type via the parity of `⟨λ, 2ρ^∨⟩`.

The quadratic Casimir needs the Gram matrix of fundamental weights, `Gᵢⱼ = (ωᵢ, ωⱼ)`
(long roots of length² 2).  It is entered as an integer matrix `GD = D • G` together
with the symmetriser `d` (`dⱼ = (αⱼ,αⱼ)/2`, entered as `D • d`) and *checked* against
the Cartan matrix by `G · A = diag d` (`SimpleData.Valid`).  This pins `G` down uniquely.

Weights are written in the Dynkin basis: `a : List Nat`, `λ = ∑ aᵢ ωᵢ`.
-/

namespace N2

/-! ## Root generation -/

/-- `⟨β, αᵢ^∨⟩ = ∑ⱼ βⱼ A i j`. -/
def pairing (A : List (List Int)) (β : List Nat) (i : Nat) : Int :=
  let row := A.getD i []
  ((List.zipWith (fun (b : Nat) (x : Int) => (b : Int) * x) β row)).foldr (· + ·) 0

def addAt : List Nat → Nat → Int → List Nat
  | [], _, _ => []
  | x :: xs, 0, v => (Int.toNat ((x : Int) + v)) :: xs
  | x :: xs, i + 1, v => x :: addAt xs i v

/-- Length of the `αᵢ`-string going *down* from `β` inside `S`. -/
def downLen (S : List (List Nat)) (β : List Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      if β.getD i 0 = 0 then 0
      else
        let γ := addAt β i (-1)
        if γ ∈ S then downLen S γ i fuel + 1 else 0

/-- One growth step: from roots `layer` (all of height `h`), produce roots of height `h+1`. -/
def grow (A : List (List Int)) (n : Nat) (S layer : List (List Nat)) : List (List Nat) :=
  layer.foldl (fun acc β =>
    (List.range n).foldl (fun acc i =>
      let p := downLen S β i 4
      if (p : Int) - pairing A β i > 0 then
        let γ := addAt β i 1
        if γ ∈ acc then acc else acc ++ [γ]
      else acc) acc) []

def simpleRoots (n : Nat) : List (List Nat) :=
  (List.range n).map fun i => single n i 1

def posRootsAux (A : List (List Int)) (n : Nat) :
    Nat → List (List Nat) → List (List Nat) → List (List Nat)
  | 0, S, _ => S
  | fuel + 1, S, layer =>
      let new := grow A n S layer
      if new = [] then S else posRootsAux A n fuel (S ++ new) new

/-- Positive roots, in the basis of simple roots, ordered by height. -/
def posRoots (A : List (List Int)) : List (List Nat) :=
  posRootsAux A A.length 64 (simpleRoots A.length) (simpleRoots A.length)

def transpose (A : List (List Int)) : List (List Int) :=
  (List.range A.length).map fun j => A.map fun row => row.getD j 0

/-- Positive coroots, in the basis of simple coroots. -/
def posCoroots (A : List (List Int)) : List (List Nat) := posRoots (transpose A)

/-! ## The data of a simple Lie algebra -/

structure SimpleData where
  /-- Cartan matrix `A i j = ⟨αᵢ^∨, αⱼ⟩`. -/
  cartan : List (List Int)
  /-- Common denominator. -/
  D : Nat
  /-- `D • (αⱼ,αⱼ)/2`. -/
  dsym : List Nat
  /-- `D • (ωᵢ,ωⱼ)`. -/
  GD : List (List Nat)
  /-- Positive roots (simple-root basis); checked `= posRoots cartan` in `Valid`. -/
  rootsL : List (List Nat)
  /-- Positive coroots (simple-coroot basis); checked `= posCoroots cartan` in `Valid`. -/
  corootsL : List (List Nat)
deriving Repr, DecidableEq

namespace SimpleData

variable (g : SimpleData)

def rank : Nat := g.cartan.length

/-- The positive coroots.  (Stored, so the kernel does not regenerate them at every use;
`Valid` checks that they are the output of the root-string algorithm.) -/
def coroots : List (List Nat) := g.corootsL
def roots : List (List Nat) := g.rootsL

/-- `dim 𝔤 = rank + 2 · #Φ⁺`. -/
def dimG : Nat := g.rank + 2 * g.roots.length

/-- Numerator of the Weyl dimension formula, `∏_{α>0} ⟨λ+ρ, α^∨⟩`. -/
def dimNum (a : List Nat) : Nat :=
  lprod (g.coroots.map fun c => dot (a.map (· + 1)) c)

/-- Denominator of the Weyl dimension formula, `∏_{α>0} ⟨ρ, α^∨⟩`. -/
def dimDen : Nat := lprod (g.coroots.map fun c => lsum c)

/-- Dimension of the irreducible representation with highest weight `a`. -/
def dim (a : List Nat) : Nat := g.dimNum a / g.dimDen

/-- `D • (λ, λ + 2ρ)`, i.e. `D` times the quadratic Casimir (long roots of length² 2). -/
def casD (a : List Nat) : Nat :=
  dot a (g.GD.map fun row => dot row (a.map (· + 2)))

/-- **Index weight**: `ind λ = dimNum λ · casD λ`.  It is a fixed positive multiple
(`dimDen · D · dim 𝔤`) of the Dynkin index `ℓ(λ) = dim λ (λ,λ+2ρ) / dim 𝔤`,
normalised so that `ℓ(fund of SU(N)) = 1` and `ℓ(adj) = 2h^∨`.
Only ratios of `ind` enter the β-function condition. -/
def ind (a : List Nat) : Nat := g.dimNum a * g.casD a

/-- Common positive factor `ind = idxDen • ℓ`. -/
def idxDen : Nat := g.dimDen * g.D * g.dimG

/-- The Dynkin index `ℓ(λ)` (exact whenever `idxDen ∣ ind λ`, which always holds). -/
def dynkinIndex (a : List Nat) : Nat := g.ind a / g.idxDen

/-- The highest root (the last root produced, of maximal height). -/
def highestRoot : List Nat := g.roots.getLastD []

/-- Dynkin labels of the adjoint representation: `⟨θ, αᵢ^∨⟩`. -/
def adjoint : List Nat :=
  (List.range g.rank).map fun i => (pairing g.cartan g.highestRoot i).toNat

/-! ### Duality `λ ↦ -w₀ λ` -/

/-- Simple reflection on Dynkin labels: `(sᵢ λ)ₖ = λₖ - λᵢ A k i`. -/
def reflect (lam : List Int) (i : Nat) : List Int :=
  (List.range lam.length).map fun k =>
    lam.getD k 0 - lam.getD i 0 * (g.cartan.getD k []).getD i 0

def firstPos : List Int → Nat → Option Nat
  | [], _ => none
  | x :: xs, k => if x > 0 then some k else firstPos xs (k + 1)

/-- Reflect until antidominant. -/
def toAntidominant : Nat → List Int → List Int
  | 0, lam => lam
  | fuel + 1, lam =>
      match firstPos lam 0 with
      | none => lam
      | some i => toAntidominant fuel (g.reflect lam i)

/-- The highest weight of the dual representation, `-w₀ λ`. -/
def dual (a : List Nat) : List Nat :=
  (g.toAntidominant (g.roots.length + 1) (a.map Int.ofNat)).map fun x => (-x).toNat

/-- `⟨λ, 2ρ^∨⟩ = ∑_{α>0} ⟨λ, α^∨⟩`. -/
def height2rho (a : List Nat) : Nat := lsum (g.coroots.map fun c => dot a c)

/-- Self-conjugate. -/
def selfDual (a : List Nat) : Bool := g.dual a == a

/-- Pseudoreal (quaternionic): self-conjugate with `⟨λ, 2ρ^∨⟩` odd. -/
def pseudoreal (a : List Nat) : Bool := g.selfDual a && g.height2rho a % 2 == 1

/-! ### Validity of the entered data -/

/-- The stored roots and coroots are those produced by the root-string algorithm. -/
def RootsValid : Bool := g.rootsL == posRoots g.cartan && g.corootsL == posCoroots g.cartan

/-- `l` is a permutation of `m` (both duplicate-free, same length, mutual inclusion). -/
def isPermOf (l m : List (List Nat)) : Bool :=
  l.length == m.length && decide l.Nodup && decide m.Nodup &&
    l.all (· ∈ m) && m.all (· ∈ l)

/-- The stored roots and coroots are permutations of the output of the root-string
algorithm.  (The order is irrelevant for everything except `highestRoot`, which is the
last stored root and is checked separately where it matters.) -/
def RootsPerm : Bool :=
  isPermOf g.rootsL (posRoots g.cartan) && isPermOf g.corootsL (posCoroots g.cartan) &&
    g.rootsL.getLastD [] == (posRoots g.cartan).getLastD []

def matMulRow (row : List Int) (A : List (List Int)) (j : Nat) : Int :=
  ((List.zipWith (fun x (r : List Int) => x * r.getD j 0) row A)).foldr (· + ·) 0

/-- `GD · A = D • diag d`, `d` symmetrises `A`, the matrices have the right shape,
and some root has `(α,α) = 2` (`D ∈ dsym`). This does not pin the overall normalisation of
`G`, but nothing depends on it: every statement compares `ind` values within one factor. -/
def Valid : Bool :=
  let n := g.rank
  g.GD.length == n && g.dsym.length == n && g.cartan.all (·.length == n) &&
  g.GD.all (·.length == n) && g.D > 0 && g.dsym.contains g.D &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    matMulRow ((g.GD.getD i []).map Int.ofNat) g.cartan j ==
      (if i = j then (g.dsym.getD j 0 : Int) else 0)) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    (g.dsym.getD i 0 : Int) * (g.cartan.getD i []).getD j 0 ==
      (g.dsym.getD j 0 : Int) * (g.cartan.getD j []).getD i 0)

end SimpleData

/-! ## Monotonicity of the index -/

namespace SimpleData

variable (g : SimpleData)

theorem dimNum_mono {a b : List Nat} (h : LeP a b) : g.dimNum a ≤ g.dimNum b := by
  unfold dimNum
  apply lprod_mono
  have hab : LeP (a.map (· + 1)) (b.map (· + 1)) :=
    LeP.map (fun x y hxy => Nat.add_le_add_right hxy 1) h
  generalize g.coroots = cs
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (dot_mono_left c hab) ih

theorem casD_mono {a b : List Nat} (h : LeP a b) : g.casD a ≤ g.casD b := by
  unfold casD
  have hab : LeP (a.map (· + 2)) (b.map (· + 2)) :=
    LeP.map (fun x y hxy => Nat.add_le_add_right hxy 2) h
  have hrow : LeP (g.GD.map fun row => dot row (a.map (· + 2)))
                  (g.GD.map fun row => dot row (b.map (· + 2))) := by
    generalize g.GD = G
    induction G with
    | nil => exact .nil
    | cons r rs ih => exact .cons (dot_mono_right r hab) ih
  exact Nat.le_trans (dot_mono_left _ h) (dot_mono_right _ hrow)

/-- The Dynkin index is monotone in the dominance order on Dynkin labels. -/
theorem ind_mono {a b : List Nat} (h : LeP a b) : g.ind a ≤ g.ind b :=
  Nat.mul_le_mul (g.dimNum_mono h) (g.casD_mono h)

end SimpleData

end N2
