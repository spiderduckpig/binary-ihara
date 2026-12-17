module

public import UnitDistance.Ihara.Seed
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Residue fibers in the binary seed

A family consists of solutions, a Frobenius period, and a disjointness
proof for the indicated orbits. The disjointness condition with equal
indices also rules out every shorter period.
-/
namespace UnitDistance.Ihara.Seed
open Code
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

@[ext] structure Row (R : Type) where
  x : R
  w : R
  ze : R
  z0 : R
  z1 : R
  z2 : R
  deriving DecidableEq

abbrev Three := Bool × Bool × Bool
abbrev Five := Bool × Bool × Three

theorem card_three : Fintype.card Three = 8 := by simp [Three]
theorem card_five : Fintype.card Five = 32 := by simp [Five,Three]

variable {K : Type} [Field K]

def digit (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

theorem digit_inj (K : Type) [Field K] : Function.Injective (digit K) := by
  intro b c
  cases b <;> cases c <;> simp [digit]

theorem digit_pow (K : Type) [Field K] (b : Bool) (n : ℕ) :
    digit K b ^ (2^n : ℕ) = digit K b := by
  cases b <;> simp [digit]

namespace Row
variable (a : Row K)

def Valid : Prop :=
  D a.x ≠ 0 ∧ a.w^2 = D a.x * B a.x + D a.x * a.w ∧
  AS a.x a.ze (B a.x + a.w) ∧ AS a.x a.z0 1 ∧ AS a.x a.z1 a.x ∧ AS a.x a.z2 (a.x^2)

def fr (n : ℕ) : Row K :=
  ⟨a.x^(2^n : ℕ), a.w^(2^n : ℕ), a.ze^(2^n : ℕ),
   a.z0^(2^n : ℕ), a.z1^(2^n : ℕ), a.z2^(2^n : ℕ)⟩

@[simp] theorem fr_zero : a.fr 0 = a := by simp [fr]

def toggle (b : Three) : Row K :=
  {a with z0 := a.z0 + digit K b.1, z1 := a.z1 + digit K b.2.1, z2 := a.z2 + digit K b.2.2}

theorem toggle_inj : Function.Injective a.toggle := by
  rintro ⟨b0,b1,b2⟩ ⟨c0,c1,c2⟩ h
  have h0 := digit_inj K (add_left_cancel (congrArg Row.z0 h))
  have h1 := digit_inj K (add_left_cancel (congrArg Row.z1 h))
  have h2 := digit_inj K (add_left_cancel (congrArg Row.z2 h))
  exact Prod.ext h0 (Prod.ext h1 h2)

variable [CharP K 2]

theorem shift_AS {x z f : K} (h : AS x z f) (b : Bool) : AS x (z + digit K b) f := by
  have hd : digit K b ^ 2 + digit K b = 0 := by
    cases b <;> simp [digit,twice]
  have he : (z + digit K b)^2 + (z + digit K b) = z^2+z := by
    rw [add_pow_char (p:=2)]
    linear_combination hd
  unfold AS
  rw [he]
  exact h

theorem toggle_valid (h : a.Valid) (b : Three) : (a.toggle b).Valid :=
  ⟨h.1,h.2.1,h.2.2.1,shift_AS h.2.2.2.1 _,shift_AS h.2.2.2.2.1 _,
    shift_AS h.2.2.2.2.2 _⟩

theorem fr_toggle (b : Three) (n : ℕ) : (a.toggle b).fr n = (a.fr n).toggle b := by
  simp [toggle,fr,add_pow_char_pow (p:=2),digit_pow]

end Row

structure Fiber {I : Type} (rows : I → Row K) (d : ℕ) : Prop where
  valid : ∀ i, (rows i).Valid
  period : ∀ i, (rows i).fr d = rows i
  separate : ∀ i j n, n < d → (rows i).fr n = rows j → n = 0 ∧ i = j

/-- For each listed representative the last three coordinates can be
toggled independently. The first three witness the whole period. -/
structure Heads {J : Type} (rows : J → Row K) (d : ℕ) : Prop where
  valid : ∀ i, (rows i).Valid
  period : ∀ i, (rows i).fr d = rows i
  separate : ∀ i j n, n < d → (rows i).x^(2^n : ℕ) = (rows j).x →
    (rows i).w^(2^n : ℕ) = (rows j).w →
    (rows i).ze^(2^n : ℕ) = (rows j).ze → n = 0 ∧ i = j

variable [CharP K 2]

theorem Heads.expand {J : Type} {rows : J → Row K} {d : ℕ} (h : Heads rows d) :
    Fiber (fun z : J × Three => (rows z.1).toggle z.2) d := by
  constructor
  · exact fun z => (rows z.1).toggle_valid (h.valid _) _
  · intro z
    rw [Row.fr_toggle,h.period]
  · rintro ⟨i,b⟩ ⟨j,c⟩ n hn he
    have hw := h.separate i j n hn (congrArg Row.x he) (congrArg Row.w he)
      (congrArg Row.ze he)
    obtain ⟨rfl,rfl⟩ := hw
    rw [Row.fr_zero] at he
    exact ⟨rfl,Prod.ext rfl ((rows i).toggle_inj he)⟩

def binaryRows (x : K) (b : Five) : Row K :=
  ⟨x,digit K b.1,digit K b.2.1,digit K b.2.2.1,digit K b.2.2.2.1,digit K b.2.2.2.2⟩

theorem binaryRows_inj (x : K) : Function.Injective (binaryRows x) := by
  intro b c h
  exact Prod.ext (digit_inj K (congrArg Row.w h))
    (Prod.ext (digit_inj K (congrArg Row.ze h))
      (Prod.ext (digit_inj K (congrArg Row.z0 h))
        (Prod.ext (digit_inj K (congrArg Row.z1 h)) (digit_inj K (congrArg Row.z2 h)))))

theorem binaryRows_period (x : K) (hx : x^2 = x) (b : Five) :
    (binaryRows x b).fr 1 = binaryRows x b := by
  have h (c : Bool) : digit K c ^ 2 = digit K c := by simpa using digit_pow K c 1
  simp [Row.fr,binaryRows,hx,h]

theorem finite_binary (b : Bool) : Fiber (binaryRows (digit K b)) 1 := by
  have h (c : Bool) : digit K c ^ 2 = digit K c := by simpa using digit_pow K c 1
  have h' (c : Bool) : digit K c ^ 2 + digit K c = 0 := by rw [h,twice]
  have hB : B (digit K b) = 0 := h' b
  have hD : D (digit K b) = 1 := by
    rw [D,pow_succ,h,← pow_two,h',zero_add]
  refine ⟨?_,binaryRows_period _ (h _),?_⟩
  · intro i
    simp [Row.Valid,AS,binaryRows,hD,hB,h,twice]
  · intro i j n hn he
    have hn0 : n = 0 := by omega
    subst n
    rw [Row.fr_zero] at he
    exact ⟨rfl,binaryRows_inj _ he⟩

/-- In the infinity chart take u=1/x and W=u³w. -/
def revD (u : K) := 1+u^2+u^3
def revB (u : K) := u*(1+u)

def InfinityValid (a : Row K) : Prop :=
  revD a.x ≠ 0 ∧ a.w^2 = revD a.x * (revB a.x + a.w) ∧
  revD a.x^3 * (a.ze^2+a.ze) = a.x^4 * (1+a.x) * (revB a.x + a.w) ∧
  revD a.x^3 * (a.z0^2+a.z0) = a.x^7 * (1+a.x) ∧
  revD a.x^3 * (a.z1^2+a.z1) = a.x^6 * (1+a.x) ∧
  revD a.x^3 * (a.z2^2+a.z2) = a.x^5 * (1+a.x)

theorem infinity_binary (b : Five) :
    InfinityValid (binaryRows (0:K) b) ∧ (binaryRows (0:K) b).fr 1 = binaryRows (0:K) b := by
  have h (c : Bool) : digit K c ^ 2 = digit K c := by simpa using digit_pow K c 1
  refine ⟨?_,binaryRows_period _ (by simp) _⟩
  simp [InfinityValid,revD,revB,binaryRows,h,twice]

end
end UnitDistance.Ihara.Seed
