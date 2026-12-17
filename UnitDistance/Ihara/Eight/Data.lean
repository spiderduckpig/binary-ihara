module

public import UnitDistance.Ihara.Three.Flags
public import UnitDistance.Ihara.Delays.Frame

@[expose] public section

/-! The degree-eight restricted Lie elements and ideals at a degree-seven place. -/

namespace UnitDistance.Ihara.Eight
open Three
set_option autoImplicit false
noncomputable section

def cut : High.Cut := ⟨24554,8191,by decide,by decide,by decide⟩

def degree : ℕ → ℕ
  | 0 => 1
  | 1 | 2 => 2
  | 3 | 6 => 3
  | 4 | 7 | 12 => 4
  | 8 | 13 | 18 => 5
  | 9 | 14 | 19 => 6
  | 10 | 15 | 20 => 7
  | _ => 8

def count (v : ℕ) := min (6*(v+1)) 22

variable {K B : Type} [Field K] [Ring B] [Algebra K B]

def slot (a b c d e : B) (i : ℕ) : B :=
  let Z := bracket (a^2) b
  let W := bracket (a^2) (b^2)
  let C := bracket a (c^2)
  let D := bracket a (bracket c (d^2))
  let E := bracket a (bracket c (bracket d (e^2)))
  match i with
  | 0 => b
  | 1 => a^2
  | 2 => b^2
  | 3 => Z
  | 4 => W
  | 5 => W^2
  | 6 => C
  | 7 => bracket C b
  | 8 => bracket C (b^2)
  | 9 => bracket C Z
  | 10 => bracket C W
  | 11 => bracket b (bracket C W)
  | 12 => D
  | 13 => bracket D b
  | 14 => bracket D (b^2)
  | 15 => bracket D Z
  | 16 => bracket D W
  | 17 => bracket D (bracket C b)
  | 18 => E
  | 19 => bracket E b
  | 20 => bracket E (b^2)
  | 21 => bracket E Z
  | _ => 0

structure Adapted {F : Flag K B} (T : Delays.Frame F) (a b c d e : B) : Prop where
  mem : ∀ i < 22, i ∈ T.S
  weight : ∀ i < 22, T.w i = degree i
  fixed : ∀ i < 22, T.y i = slot a b c d e i

def iter (z : ℕ → B) (v : ℕ) : ℕ → B
  | 0 => z v ^ 2
  | m+1 => bracket (z v) (iter z (v-1) m)

def side (F : Flag K B) (z : ℕ → B) (v : ℕ) : Flag K B :=
  ⨆ m ≤ min v 3, ideal F (m+2) (iter z v m)

def chain (F : Flag K B) (z : ℕ → B) (v : ℕ) : ℕ → Flag K B
  | 0 => F
  | 1 => ideal F 1 (z v)
  | q+2 => right F (chain F z (v+1) (q+1) ⊔ side F z v) 1 (z v)

def initial (z : ℕ → B) (v m : ℕ) := iter z v m * initialP z (v+1)

end
end UnitDistance.Ihara.Eight
