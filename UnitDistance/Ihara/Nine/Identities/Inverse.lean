module

public import UnitDistance.BinaryTower.DirectOffsets
public import UnitDistance.BinaryTower.CodedBase

@[expose] public section

/-! Compute the normalized series and its inverse by complementary
convolutions. For the lowest bit of the target exponent the normalized
Taylor coefficient vanishes away from powers of two. This determines
both series using smaller exponents alone. Taylor orders above one are
then read off by a single product. -/
namespace UnitDistance.Ihara.Nine.Identities.Fast
open UnitDistance.BinaryTower
open Trace (Poly Block)
open Trace.Raw (Query Split low splits mul)
open Slope (bit)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-- Keys 0 and 1 refer to the series and its inverse. Keys above 1
refer to the corresponding Taylor order. -/
def useLeft (a b i : ℕ) : Prop :=
  if a = 0 then bit (low b) i else if a = 1 then ¬bit (low b) i else bit a i

instance (a b i : ℕ) : Decidable (useLeft a b i) := by
  unfold useLeft
  split_ifs <;> infer_instance

def term (get : Query) (a b n : ℕ) (p : Split) : Option Poly := do
  let i := p.1
  if 0 < i ∧ i < b ∧ useLeft a b i then
    let X ← get 0 i (n-p.2.2)
    if X.isEmpty then return []
    let Y ← get 1 (b-i) (n-p.2.1)
    return mul n X Y
  else return []

def start (get : Query) (a b n : ℕ) : Option Poly :=
  if a ≤ 1 then some (if b = low b then [32+b.log2] else [])
  else if bit a b then get 0 b n else some []

def step (get : Query) (a b n : ℕ) : Option Poly := do
  let X ← start get a b n
  let L ← (splits b n).mapM (term get a b n)
  return X ++ L.flatten

structure Entry where
  a : ℕ
  b : ℕ
  n : ℕ
  result : Block
  tab : ℕ
  path : ℕ

def Entry.words (e : Entry) := Block.read e.result 51

inductive Tree where
  | tip (e : Entry)
  | fork (pivot : ℕ) (l r : Tree)

def address (a b n : ℕ) := (a * 134217728 + b) * 16 + n

def Tree.find (a b n : ℕ) : Tree → Option Entry
  | .tip e => if e.a = a ∧ e.b = b ∧ e.n = n then some e else none
  | .fork k l r =>
    if address a b n < k then l.find a b n else r.find a b n

def Tree.every (P : Entry → Bool) : Tree → Bool
  | .tip e => P e
  | .fork _ l r => l.every P && r.every P

def Tree.get (T : Tree) (a b n : ℕ) : Option Poly :=
  if a = 0 ∧ b = low b then some [32+b.log2]
  else (T.find a b n).map Entry.words

def Entry.check (get : Query) (e : Entry) : Bool :=
  match step get e.a e.b e.n with
  | none => false
  | some p =>
    e.words.all DirectCode.goodWord &&
      DirectCode.matchesAll (p ++ e.words) e.tab e.path

def Correct (T : Tree) := T.every (Entry.check T.get) = true

theorem Tree.join {l r : Tree} {P : Entry → Bool} (k : ℕ)
    (hl : l.every P = true) (hr : r.every P = true) :
    (fork k l r).every P = true := by simp only [every, hl, hr, Bool.and_self]

theorem Tree.found {a b n : ℕ} {T : Tree} {P : Entry → Bool} {e : Entry}
    (h : T.every P = true) (hf : T.find a b n = some e) :
    e.a = a ∧ e.b = b ∧ e.n = n ∧ P e = true := by
  induction T with
  | tip u =>
    simp only [every] at h
    simp only [find] at hf
    split at hf
    next he => cases hf; exact ⟨he.1,he.2.1,he.2.2,h⟩
    next => contradiction
  | fork k l r il ir =>
    simp only [every, Bool.and_eq_true] at h
    simp only [find] at hf
    split at hf
    · exact il h.1 hf
    · exact ir h.2 hf

end UnitDistance.Ihara.Nine.Identities.Fast
