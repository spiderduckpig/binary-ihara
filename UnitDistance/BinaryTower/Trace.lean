module

public import UnitDistance.BinaryTower.Price

@[expose] public section

/-!
# Exact cancellation certificates for last-letter rows

A word has base-eight expansion 1 followed by the letters in reversed
alphabet order, i.e. 6 minus the generator index. The empty word is 1.
Every relation is stored by homogeneous parts of degrees 0 through 7.
The polynomial arithmetic is addition modulo two. Terms may occur more
than once and are cancelled only by the last parity check.

A certificate adds two kinds of corrections. Other source terms must
have higher filtration or a strictly earlier pivot in the same grade.
Ideal terms have the form u Rᵢ v with v nonempty, so their last-letter
rows vanish over the presented algebra.
-/

namespace UnitDistance.BinaryTower.Trace
set_option autoImplicit false
set_option maxHeartbeats 4000000

def unpack (bits : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, z => (z % 2^bits) :: unpack bits n (z / 2^bits)

abbrev Block := ℕ × ℕ
def Block.read (b : Block) (w : ℕ) : List ℕ := unpack w b.1 b.2

def size (x : ℕ) := x.log2 / 3
def cat (x y : ℕ) := (x-1) * 8^(size y) + y
def validWord (x : ℕ) : Bool :=
  decide (0 < x ∧ size x ≤ 7 ∧ x < 2 * 8^(size x)) &&
    (unpack 3 (size x) x).all fun d => decide (d < 7)

abbrev Poly := List ℕ
def times (xs ys : Poly) : Poly := xs.flatMap fun x => ys.map (cat x)

structure System where
  rules : List (List Block)
  shifts : List ℕ
  tags : ℕ
  count : ℕ
  plan : Plan := standard

namespace System

def shift (S : System) (i : ℕ) := S.shifts[i/6]?.getD 0
def pieces (S : System) (i len : ℕ) : Poly :=
  (((S.rules[i]?).getD []).take (len+1)).flatMap fun b => Block.read b 22

def tag (S : System) (i : ℕ) : ℕ := (S.tags / 2^(22*i)) % 2^22

def primitive (S : System) : ℕ → ℕ → Poly
  | 0, _ => []
  | n+1, i =>
    if i < 7 then [14-i] else
      let t := S.tag i
      let l := t / 2048
      let r := t % 2048
      let p := S.primitive n l
      let q := S.primitive n r
      if l = r then times p p else times p q ++ times q p

def deg (S : System) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    if i < 7 then 1 else
      let t := S.tag i
      S.deg n (t / 2048) + S.deg n (t % 2048)

def mask (c : ℕ) : List ℕ :=
  ((unpack 11 5 c).filter fun k => k != 0).map (· - 1)

def liftPoly (S : System) (c : ℕ) : Poly :=
  (mask c).foldr (fun k p => times (S.primitive 5 k) p) [1]

def level (S : System) (c : ℕ) : ℕ :=
  S.shift (c%64) + ((mask (c/64)).map (S.deg 5)).sum

def source (S : System) (L c : ℕ) : Poly :=
  let i := c%64
  let d := S.level c - S.shift i
  if d > L then [] else times (S.liftPoly (c/64)) (S.pieces i (L-d))

def ideal (S : System) (L c : ℕ) : Poly :=
  let u := c / 4194304
  let j := c / 65536 % 64
  let v := c % 65536
  let d := size u + size v
  if d > L then [] else (S.pieces j (L-d)).map fun x => cat (cat u x) v

def validSource (S : System) (c : ℕ) : Bool :=
  decide (c%64 < S.rules.length) &&
    (mask (c/64)).all (fun i => decide (i < S.count)) &&
    decide ((mask (c/64)).Pairwise (· > ·))

def validIdeal (S : System) (c : ℕ) : Bool :=
  decide (c / 65536 % 64 < S.rules.length ∧ 8 ≤ c % 65536) &&
  validWord (c / 4194304) && validWord (c % 65536)

def index (m : List ℕ) : ℕ := (m.map fun i => 2^i).sum

def earlier (S : System) (q c : ℕ) : Bool :=
  let s := S.level q
  let h := S.level c
  let a := mask (q/64)
  let b := mask (c/64)
  decide (s < h ∨ s = h ∧
    (c%64 < q%64 ∨ c%64 = q%64 ∧
      (b.length < a.length ∨ b.length = a.length ∧ index b < index a)))

end System

def pairs : List ℕ → Bool
  | [] => true
  | [_] => false
  | a::b::xs => (a == b) && pairs xs

def splitPairs : ℕ → Poly → Bool
  | 0, p => pairs p
  | _+1, [] => true
  | _+1, [_] => false
  | _+1, [a,b] => a == b
  | n+1, a::b::c::xs =>
    let p := a::b::c::xs
    splitPairs n (p.filter fun x => x.testBit n) &&
    splitPairs n (p.filter fun x => !(x.testBit n))

def even (p : Poly) : Bool := splitPairs 22 p

theorem pairs_sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) (p : Poly) (h : pairs p = true) : (p.map f).sum = 0 := by
  match p with
  | [] => simp
  | [_] => contradiction
  | a::b::xs =>
    simp only [pairs, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      pairs_sound twice f xs h.2, add_zero, twice]

theorem partition_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A) (p : Poly) (b : ℕ → Bool) :
    (p.map f).sum = ((p.filter b).map f).sum + ((p.filter fun x => !(b x)).map f).sum := by
  induction p with
  | nil => simp
  | cons a xs ih =>
    cases he : b a <;> simp [he,ih,add_assoc,add_left_comm]

theorem split_sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) (p : Poly) (k : ℕ) (h : splitPairs k p = true) : (p.map f).sum = 0 := by
  induction k generalizing p with
  | zero => exact pairs_sound twice f p h
  | succ k ih =>
    match p with
    | [] => simp
    | [_] => contradiction
    | [a,b] =>
      simp only [splitPairs, beq_iff_eq] at h
      simp [h, twice]
    | a::b::c::xs =>
      simp only [splitPairs, Bool.and_eq_true] at h
      rw [partition_sum f _ (fun x => x.testBit k), ih _ h.1, ih _ h.2, add_zero]

theorem even_sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) (p : Poly) (h : even p = true) : (p.map f).sum = 0 := by
  exact split_sound twice f p 22 h

structure Proof where
  pivot : ℕ
  depth : ℕ
  corrections : Block
  idealTerms : Block

namespace Proof

def limit (P : Proof) (S : System) := S.level P.pivot + P.depth - 1

def expand (P : Proof) (S : System) : Poly :=
  let L := P.limit S
  ((P.pivot :: Block.read P.corrections 61).flatMap (S.source L)) ++
    (Block.read P.idealTerms 38).flatMap (S.ideal L)

def check (P : Proof) (S : System) : Bool :=
  S.validSource P.pivot && decide (0 < P.depth ∧ P.limit S ≤ 7) &&
    (Block.read P.corrections 61).all (fun k => S.validSource k && S.earlier P.pivot k) &&
    (Block.read P.idealTerms 38).all S.validIdeal && even (P.expand S)

theorem sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) (P : Proof) (S : System) (h : P.check S = true) :
    ((P.expand S).map f).sum = 0 := by
  simp only [check, Bool.and_eq_true] at h
  exact even_sound twice f _ h.2

end Proof
end UnitDistance.BinaryTower.Trace
