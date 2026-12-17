module

public import UnitDistance.BinaryTower.Raw

@[expose] public section

/-! Exact row identities in a freely indexed alphabet, before any
periodicity relation. The digit j in a multiplier denotes x_(7-j).
A rule is stored with digit -i for x_i. Adding h to all rule digits
therefore places it at shift 7-h. Prefixes and suffixes are packed
separately. A nonempty suffix gives zero on taking the last letter
over the quotient. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly Block parity sum_by_label parity_at)
open Trace.Raw (len joinWord)

def route14 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _::xs, z => z % 65536 :: route14 xs (z / 65536)

def label (t i : ℕ) : ℕ := (t >>> (51*i)) % 2251799813685248
def label41 (t i : ℕ) : ℕ := (t >>> (46*i)) % 70368744177664

def matchesUsing (pack : ℕ → ℕ → ℕ) (p : Poly) (table path : ℕ) : Bool :=
  let l := route14 p path
  (l.map (pack table) == p) && (parity l == 0)

abbrev matchesAll := matchesUsing label

theorem matches_sound {pack : ℕ → ℕ → ℕ} {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) {p : Poly} {table path : ℕ} (h : matchesUsing pack p table path = true) :
    (p.map f).sum = 0 := by
  let l := route14 p path
  have hh : l.map (pack table) = p ∧ parity l = 0 := by
    simpa only [matchesUsing, Bool.and_eq_true, beq_iff_eq] using h
  rw [← hh.1, List.map_map, sum_by_label _ _ l.toFinset (by simp)]
  simp only [parity_at twice, hh.2, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero]

abbrev Rules := List (List Block)

def degree (i : ℕ) : ℕ := ([2,3,4,5,5,5,6,6,6,7,7,8,7,9,8][i]?).getD 0
def cap (i : ℕ) : ℕ := ([7,7,7,8,8,7,8,7,7,8,9,8,8,9,8][i]?).getD 0

/-- The two places share slots zero through four. From slot five on,
odd slots belong to the degree-ten place and even slots to degree eight. -/
def available (f i : ℕ) : Bool :=
  decide ((f = 8 ∨ f = 10) ∧ i < 15 ∧
    (i < 5 ∨ (f = 8 ∧ i % 2 = 0) ∨ (f = 10 ∧ i % 2 = 1)))

theorem available_zero {f : ℕ} (hf : f = 8 ∨ f = 10) : available f 0 = true := by
  simp only [available,decide_eq_true_eq]
  exact ⟨hf,by decide,Or.inl (by decide)⟩

def maxDigit (i : ℕ) : ℕ :=
  if i = 0 then 8 else if i = 1 then 9 else if i = 2 then 11 else 17

def pieces (R : Rules) (i n : ℕ) : Poly :=
  (((R[i]?).getD []).take (n+1)).flatMap fun b => b.read 46

def goodWord (w : ℕ) : Bool :=
  decide (0 < w ∧ len w ≤ 10 ∧ w < 2 * 32^(len w))

def offset (w h : ℕ) := w + h*((32^(len w)-1)/31)

def left (a : ℕ) := a / 1125899906842624
def right (a : ℕ) := (a / 512) % 2199023255552
def row (a : ℕ) := (a / 32) % 16
def shift (a : ℕ) := a % 32

def multiple (R : Rules) (n u i h v : ℕ) : Poly :=
  (pieces R i (n-(len u + len v))).map fun w =>
    joinWord (joinWord u (offset w h)) v

structure Identity where
  tag : ℕ
  start : ℕ
  limit : ℕ
  head : Poly
  mask : List ℕ
  terms : Block
  table : ℕ
  path : ℕ

namespace Identity

def rest (q : Identity) := q.terms.read 91

def acceptable (q : Identity) (a : ℕ) : Bool :=
  let u := left a
  let v := right a
  let i := row a
  let d := len u + degree i
  goodWord u && goodWord v && decide (i < 15 ∧ shift a < 32 - maxDigit i ∧ d + len v ≤ q.limit ∧
    q.limit ≤ len u + cap i + len v) &&
    decide (1 < v ∨ q.start < d ∨ q.start = d ∧ i < q.tag)

def expand (q : Identity) (R : Rules) : Poly :=
  (q.head.flatMap fun u => multiple R q.limit u q.tag 7 1) ++
    (q.rest.flatMap fun a => multiple R q.limit (left a) (row a) (shift a) (right a))

def check (q : Identity) (R : Rules) : Bool :=
  decide (q.start ≤ q.limit ∧ q.limit ≤ 10 ∧ q.tag < 15 ∧ q.head ≠ []) &&
    (q.head.all fun u => goodWord u && decide (len u + degree q.tag = q.start ∧
      q.limit ≤ len u + cap q.tag)) &&
    q.rest.all q.acceptable && matchesAll (q.expand R) q.table q.path

def supports (q : Identity) (f : ℕ) : Bool :=
  available f q.tag && q.rest.all fun a => available f (row a)

theorem sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) {q : Identity} {R : Rules} (h : q.check R = true) :
    ((q.expand R).map f).sum = 0 := by
  simp only [check,Bool.and_eq_true] at h
  exact matches_sound twice f h.2

end Identity

def Checked (R : Rules) (C : List Identity) : Prop :=
  ∀ q ∈ C, q.check R = true

theorem checkAll {R : Rules} {C : List Identity}
    (h : (C.all fun q => q.check R) = true) : Checked R C := List.all_eq_true.mp h

theorem append {R : Rules} {C D : List Identity} (h : Checked R C) (g : Checked R D) :
    Checked R (C ++ D) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (g q)

end UnitDistance.BinaryTower.DirectCode
