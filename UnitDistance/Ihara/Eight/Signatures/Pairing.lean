module

public import UnitDistance.Ihara.Eight.Signatures.Data
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Pairings of the word tests with the restricted Lie elements

Expanding squares and brackets in the free associative algebra gives a
list of words with multiplicity. Each test hits its own expansion exactly
once and every other expansion zero times, even before reduction modulo two.
-/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower Presentation
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
noncomputable section

namespace Pairing

abbrev Terms := List (List ℕ)

def times (u v : Terms) : Terms :=
  u.flatMap fun a => v.map (a ++ ·)

def sq (u : Terms) := times u u

def comm (u v : Terms) := times u v ++ times v u

def terms (i : ℕ) : Terms :=
  let a : Terms := [[0]]
  let b : Terms := [[1]]
  let c : Terms := [[6]]
  let d : Terms := [[5]]
  let e : Terms := [[4]]
  let Z := comm (sq a) b
  let W := comm (sq a) (sq b)
  let C := comm a (sq c)
  let D := comm a (comm c (sq d))
  let E := comm a (comm c (comm d (sq e)))
  match i with
  | 0 => b
  | 1 => sq a
  | 2 => sq b
  | 3 => Z
  | 4 => W
  | 5 => sq W
  | 6 => C
  | 7 => comm C b
  | 8 => comm C (sq b)
  | 9 => comm C Z
  | 10 => comm C W
  | 11 => comm b (comm C W)
  | 12 => D
  | 13 => comm D b
  | 14 => comm D (sq b)
  | 15 => comm D Z
  | 16 => comm D W
  | 17 => comm D (comm C b)
  | 18 => E
  | 19 => comm E b
  | 20 => comm E (sq b)
  | 21 => comm E Z
  | _ => []

def hits (W : Terms) : Terms → ℕ
  | [] => 0
  | a::u => (if a ∈ W then 1 else 0) + hits W u

theorem identity : ∀ i ∈ List.range 22, ∀ j ∈ List.range 22,
    hits (probes i) (terms j) = if i = j then 1 else 0 := by decide +kernel

variable {B : Type} [Ring B] (z : ℕ → B)

def value (u : Terms) : B := (u.map (word z)).sum

theorem sum_append (u v : Terms) : value z (u ++ v) = value z u + value z v := by
  simp only [value,List.map_append,List.sum_append]

theorem sum_times (u v : Terms) : value z (times u v) = value z u * value z v := by
  have row (a : List ℕ) : value z (v.map (a ++ ·)) = word z a * value z v := by
    induction v with
    | nil => simp [value]
    | cons b v ih =>
      simp only [value,List.map_cons,List.sum_cons,Presentation.append,mul_add] at ih ⊢
      rw [ih]
  induction u with
  | nil => simp [times,value]
  | cons a u ih =>
    change value z (v.map (a ++ ·) ++ times u v) = _
    rw [sum_append,row,ih]
    simp only [value,List.map_cons,List.sum_cons,add_mul]

theorem value_one (a : ℕ) : value z [[a]] = z a := by simp [value]

theorem value_sq (u : Terms) : value z (sq u) = (value z u)^2 := by
  rw [sq,sum_times,pow_two]

theorem value_comm [CharP B 2] (u v : Terms) :
    value z (comm u v) = Three.bracket (value z u) (value z v) := by
  rw [comm,sum_append,sum_times,sum_times,Three.bracket,CharTwo.sub_eq_add]

theorem expansion [CharP B 2] {j : ℕ} (hj : j < 22) :
    slot (z 0) (z 1) (z 6) (z 5) (z 4) j = value z (terms j) := by
  interval_cases j <;> simp only [slot,terms,value_comm,value_sq,value_one]

theorem pairing {K : Type} [Field K] [Algebra K B] (l : B →ₗ[K] K)
    (W : Terms) (hl : ∀ w, l (word z w) = if w ∈ W then 1 else 0) (u : Terms) :
    l (value z u) = (hits W u : K) := by
  induction u with
  | nil => simp [value,hits]
  | cons a u ih =>
    rw [show value z (a::u) = word z a + value z u by simp [value],map_add,hl,ih,hits,
      Nat.cast_add]
    split <;> simp

end Pairing

/-- The twenty-two readings separate the slots in all degrees simultaneously. -/
theorem read_slot {K B : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    (z : ℕ → B) (l : B →ₗ[K] K) {i : ℕ} (hi : i < 22)
    (hl : ∀ w, l (word z w) = if w ∈ probes i then 1 else 0) :
    ∀ j < 22, l (slot (z 0) (z 1) (z 6) (z 5) (z 4) j) = if i = j then 1 else 0 := by
  intro j hj
  rw [Pairing.expansion z hj,Pairing.pairing z l _ hl,
    Pairing.identity i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)]
  split <;> simp

end
end UnitDistance.Ihara.Eight
