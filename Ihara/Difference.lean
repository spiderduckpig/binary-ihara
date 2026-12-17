module

public import Ihara.Linear
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Filtration by right differences

A scalar function is at level n when every n-fold right difference vanishes.
This is the dual of the group algebra modulo the n-th augmentation power.
We use the same definition for a family of endomorphisms on a vector space.
-/

namespace Ihara

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k P V : Type*} [Field k] [AddCommGroup V] [Module k V]

def diff (T : P → V →ₗ[k] V) (g : P) : V →ₗ[k] V := T g - LinearMap.id

@[simp] theorem diff_apply (T : P → V →ₗ[k] V) (g : P) (v : V) :
    diff T g v = T g v - v := rfl

def derivative (T : P → V →ₗ[k] V) : List P → V →ₗ[k] V
  | [] => LinearMap.id
  | g :: w => (derivative T w).comp (diff T g)

@[simp] theorem derivative_nil (T : P → V →ₗ[k] V) (v : V) :
    derivative T [] v = v := rfl

theorem derivative_cons (T : P → V →ₗ[k] V) (g : P) (w : List P) (v : V) :
    derivative T (g :: w) v = derivative T w (diff T g v) := rfl

def level (T : P → V →ₗ[k] V) (n : ℕ) : Submodule k V where
  carrier := {v | ∀ w : List P, w.length = n → derivative T w v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hv hw l hl := by rw [map_add, hv l hl, hw l hl, add_zero]
  smul_mem' c _ hv l hl := by rw [map_smul, hv l hl, smul_zero]

theorem mem_level (T : P → V →ₗ[k] V) (n : ℕ) (v : V) :
    v ∈ level T n ↔ ∀ w : List P, w.length = n → derivative T w v = 0 := Iff.rfl

@[simp] theorem level_zero (T : P → V →ₗ[k] V) : level T 0 = ⊥ := by
  apply bot_unique
  intro v hv
  exact hv [] rfl

theorem mem_step (T : P → V →ₗ[k] V) (n : ℕ) (v : V) :
    v ∈ level T (n+1) ↔ ∀ g, diff T g v ∈ level T n := by
  constructor
  · intro h g w hw
    exact h (g :: w) (by simp [hw])
  · intro h w hw
    cases w with
    | nil => simp at hw
    | cons g w => exact h g w (by simpa using hw)

theorem mem_one (T : P → V →ₗ[k] V) (v : V) :
    v ∈ level T 1 ↔ ∀ g, T g v = v := by
  rw [mem_step T 0]
  simp only [level_zero, Submodule.mem_bot, diff_apply, sub_eq_zero]

theorem level_mono (T : P → V →ₗ[k] V) : Monotone (level T) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro v hv
    exact (mem_step T _ v).mpr fun g => ih ((mem_step T _ v).mp hv g)

theorem derivative_level (T : P → V →ₗ[k] V) (w : List P) {n : ℕ} {v : V}
    (hv : v ∈ level T (w.length + n)) : derivative T w v ∈ level T n := by
  induction w generalizing v with
  | nil => simpa using hv
  | cons g w ih =>
    rw [derivative_cons]
    apply ih
    apply (mem_step T _ _).mp _ g
    simpa only [List.length_cons, Nat.succ_add] using hv

variable (k P) [Group P]

def shift (g : P) : (P → k) →ₗ[k] (P → k) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (g : P) (f : P → k) (x : P) :
    shift k P g f x = f (x * g) := rfl

abbrev low (n : ℕ) : Submodule k (P → k) := level (shift k P) n

theorem mem_low_one (f : P → k) : f ∈ low k P 1 ↔ ∀ x, f x = f 1 := by
  rw [low, mem_one]
  constructor
  · intro h x
    simpa using congrFun (h x) 1
  · intro h x
    exact funext fun g => (h (g*x)).trans (h g).symm

theorem const_low (a : k) {n : ℕ} (hn : 1 ≤ n) : (fun _ : P => a) ∈ low k P n :=
  level_mono (shift k P) hn ((mem_low_one k P _).mpr fun _ => rfl)

variable [Fintype P]

def dim (n : ℕ) : ℕ := finrank k (low k P n)

def jump (i : ℕ) : ℕ := dim k P (i+1) - dim k P i

theorem dim_mono : Monotone (dim k P) :=
  fun _ _ h => Submodule.finrank_mono (level_mono _ h)

@[simp] theorem dim_zero : dim k P 0 = 0 := by simp [dim, low]

omit [Fintype P] in
@[simp] theorem dim_one : dim k P 1 = 1 := by
  let e : low k P 1 ≃ₗ[k] k :=
    { toFun := fun x => x.val 1
      invFun := fun a => ⟨fun _ => a, const_low k P a le_rfl⟩
      left_inv := fun x => Subtype.ext (funext fun g => ((mem_low_one k P _).mp x.property g).symm)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (finrank_self k)

@[simp] theorem jump_zero : jump k P 0 = 1 := by simp [jump]

theorem dim_step (i : ℕ) : dim k P (i+1) = jump k P i + dim k P i :=
  (Nat.sub_add_cancel (dim_mono k P (Nat.le_succ i))).symm

/-- Word derivatives evaluated at one suffice to detect a scalar layer. -/
def probe (w : List P) : (P → k) →ₗ[k] k :=
  (LinearMap.proj (1 : P)).comp (derivative (shift k P) w)

omit [Fintype P] in
theorem probe_eq (i : ℕ) (f : P → k) (hf : f ∈ low k P (i+1)) :
    (∀ w : {w : List P // w.length = i}, probe k P w.val f = 0) ↔ f ∈ low k P i := by
  constructor
  · intro h w hw
    have ha := derivative_level (shift k P) w (n := 1) (v := f) (by rw [hw]; exact hf)
    funext x
    exact ((mem_low_one k P _).mp ha x).trans (h ⟨w,hw⟩)
  · intro h w
    exact congrFun (h w.val w.property) 1

theorem probe_family (i : ℕ) :
    ∃ a : Fin (jump k P i) → List P, (∀ j, (a j).length = i) ∧
      (∀ f ∈ low k P (i+1), (∀ j, probe k P (a j) f = 0) → f ∈ low k P i) ∧
      ∀ y : Fin (jump k P i) → k, ∃ f ∈ low k P (i+1), ∀ j, probe k P (a j) f = y j := by
  obtain ⟨a,ha,hb⟩ := select_tests
    (fun w : {w : List P // w.length = i} => probe k P w.val)
    (low k P i) (low k P (i+1)) (level_mono _ (Nat.le_succ i)) (probe_eq k P i)
    (jump k P i) (dim_step k P i)
  exact ⟨fun j => (a j).val, fun j => (a j).property, ha, hb⟩

end
end Ihara
