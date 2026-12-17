module

public import UnitDistance.Ihara.Eight.Data

@[expose] public section

/-! An initial row is indexed by its level. A later row is indexed by
the period, the occupied bit within the period, and the offset from
that bit. The offset is zero precisely for an anchor. -/

namespace UnitDistance.Ihara.Eight
set_option autoImplicit false

abbrev Code := Fin 10 ⊕ (ℕ × Fin 3 × ℕ)

def r (b : Fin 3) : ℕ :=
  match b.val with
  | 0 => 9
  | 1 => 12
  | _ => 13

def gap (b : Fin 3) : ℕ :=
  match b.val with
  | 0 => 3
  | 1 => 1
  | _ => 9

def d (b : Fin 3) : ℕ :=
  match b.val with
  | 0 => 11
  | _ => 13

def Code.level : Code → ℕ
  | .inl j => j.val
  | .inr (n,b,a) => 13*n + r b + a

def Code.anchor : Code → Bool
  | .inl _ => false
  | .inr (_,_,a) => decide (a = 0)

def Code.shift : Code → ℕ
  | .inl j => j.val + 4
  | .inr (n,b,a) => 10*n + d b + (if a = 0 then 0 else a+1)

def Code.p : Code → ℕ
  | .inl j => 9-j.val
  | .inr (_,b,a) => gap b - a

def Code.valid : Code → Prop
  | .inl _ => True
  | .inr (_,b,a) => a ≤ gap b

instance (u : Code) : Decidable (Code.valid u) := by
  rcases u with i | ⟨n,b,a⟩ <;> simp only [Code.valid] <;> infer_instance

def phase (e : ℕ) : Fin 3 :=
  if e < 3 then 0 else if e < 4 then 1 else 2

def periodicIndex (j s : ℕ) : ℕ × Fin 3 × ℕ :=
  let i := j-(9+s)
  let b := phase (i%13)
  (i/13,b,i%13+9+s-r b)

def typeIndex (j m : ℕ) : Code :=
  if h : j < 10 ∧ 3*2^j < m then .inl ⟨j,h.1⟩
  else .inr (periodicIndex j (if cut.a*2^j < cut.b*(m-1) then 1 else 0))

end UnitDistance.Ihara.Eight
