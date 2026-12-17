module

public import UnitDistance.BinaryTower.Dictionary

@[expose] public section

/-!
# Coefficient equations before imposing the Frobenius action

A positive index a requests the coefficient Q(a,b), and a = 0 requests
P(b). The third index n gives the retained word length. A missing entry
fails the computation. No correctness assumptions are made about the
search tree, its keys, or the dictionary used to check cancellations.
-/

namespace UnitDistance.BinaryTower.Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev Split := ℕ × ℕ × ℕ

def push (i j : ℕ) (p : Split) : Split :=
  (2*p.1+i, p.2.1+i, p.2.2+j)

/-- A split records the left summand, its bit count and the right bit count.
In the even case the odd/odd branch consumes two bits and generates a carry. -/
def cuts : ℕ → ℕ → ℕ → List Split
  | 0, b, _ => if b = 0 then [(0,0,0)] else []
  | t+1, b, n =>
    if b = 0 then [(0,0,0)]
    else if n = 0 then []
    else if b % 2 = 1 then
      (cuts t (b/2) (n-1)).flatMap fun p => [push 0 1 p, push 1 0 p]
    else
      (cuts t (b/2) n).map (push 0 0) ++
        if n < 2 then [] else (cuts t (b/2-1) (n-2)).map (push 1 1)

def splits (b n : ℕ) := cuts (b.log2+1) b n

def low (b : ℕ) := b &&& (b ^^^ (b-1))

def len (w : ℕ) := w.log2 / 5

def joinWord (x y : ℕ) := (x-1) * 32^(len y) + y

def mul (n : ℕ) (X Y : Poly) : Poly :=
  X.flatMap fun x => Y.filterMap fun y =>
    if len x + len y ≤ n then some (joinWord x y) else none

abbrev Query := ℕ → ℕ → ℕ → Option Poly

def term (get : Query) (f b n : ℕ) (p : Split) : Option Poly := do
  let w := p.1
  if w < f ∨ w = b then return []
  let X ← get f w (n-p.2.2)
  if X.isEmpty then return []
  let Y ← get 0 (b-w) (n-p.2.1)
  return mul n X Y

def step (get : Query) (a b n : ℕ) : Option Poly := do
  let f := if a = 0 then low b else a
  let V ← if a &&& b = 0 then some [] else get 0 b n
  let W ← (splits b n).mapM (term get f b n)
  return V ++ W.flatten

/-- The normalization sets Q(low(b),b) = 0 off powers of two.
For powers of two P(b) and Q(b,b) are the same single letter. -/
def base (a b n : ℕ) : Option Poly :=
  if b = 0 then some (if a = 0 then [1] else [])
  else if n = 0 ∨ b < a then some []
  else if a = 0 ∧ b = low b then some [32 + b.log2]
  else if a ≠ 0 ∧ a = low b then some (if a = b then [32 + b.log2] else [])
  else none

structure Entry where
  a : ℕ
  b : ℕ
  n : ℕ
  result : Block
  tab : ℕ
  path : ℕ

def Entry.value (e : Entry) := Block.read e.result 36

inductive Tree where
  | tip (e : Entry)
  | fork (pivot : ℕ) (l r : Tree)

def address (a b n : ℕ) := (a * 4194304 + b) * 8 + n

def Tree.find (a b n : ℕ) : Tree → Option Entry
  | .tip e => if e.a = a ∧ e.b = b ∧ e.n = n then some e else none
  | .fork k l r =>
    if address a b n < k then l.find a b n else r.find a b n

def Tree.every (P : Entry → Bool) : Tree → Bool
  | .tip e => P e
  | .fork _ l r => l.every P && r.every P

def Tree.get (T : Tree) (a b n : ℕ) : Option Poly :=
  match base a b n with
  | some p => some p
  | none => (T.find a b n).map Entry.value

def label36 (t i : ℕ) := (t >>> (36*i)) % 68719476736

def matches36 (words : Poly) (table path : ℕ) : Bool :=
  let keys := route words path
  (keys.map (label36 table) == words) && (parity keys == 0)

def Entry.check (get : Query) (e : Entry) : Bool :=
  match step get e.a e.b e.n with
  | none => false
  | some q => matches36 (q ++ e.value) e.tab e.path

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
    rw [find] at hf
    split at hf
    · exact il h.1 hf
    · exact ir h.2 hf

theorem matches36_sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) (p : Poly) (table path : ℕ) (h : matches36 p table path = true) :
    (p.map f).sum = 0 := by
  let l := route p path
  have hh : l.map (label36 table) = p ∧ parity l = 0 := by
    simpa only [matches36, Bool.and_eq_true, beq_iff_eq] using h
  rw [← hh.1, List.map_map, sum_by_label _ _ l.toFinset (by simp)]
  simp only [parity_at twice, hh.2, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero]

def EqualModTwo (p q : Poly) : Prop :=
  ∀ (A : Type) [AddCommMonoid A], (∀ x : A, x+x=0) → ∀ f : ℕ → A,
    (p.map f).sum = (q.map f).sum

theorem Correct.equation {T : Tree} (h : Correct T) {a b n : ℕ} {p : Poly}
    (hg : T.get a b n = some p) :
    base a b n = some p ∨
      (base a b n = none ∧ ∃ q, step T.get a b n = some q ∧ EqualModTwo q p) := by
  unfold Tree.get at hg
  cases hb : base a b n with
  | some v => simp [hb] at hg; exact .inl (by rw [hg])
  | none =>
    simp only [hb] at hg
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨rfl,rfl,rfl, hc⟩ := Tree.found h he
    unfold Entry.check at hc
    cases hs : step T.get e.a e.b e.n with
    | none => simp [hs] at hc
    | some q =>
      simp only [hs] at hc
      refine .inr ⟨rfl,q,rfl,?_⟩
      intro A _ twice f
      have hz := matches36_sound twice f _ _ _ hc
      rw [List.map_append,List.sum_append] at hz
      rw [← add_zero (q.map f).sum, ← twice (e.value.map f).sum, ← add_assoc, hz, zero_add]

end UnitDistance.BinaryTower.Trace.Raw
