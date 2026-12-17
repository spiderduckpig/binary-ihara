module

public import Ihara.Applications
public import Ihara.CoordinateMass
public import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Explicit local group laws

A central extension of two vector groups by a biadditive factor has a chart
of degrees one and two. We allow a larger local group to map onto the given
extension. The maps to the hypothetical global group remain arbitrary.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

abbrev Vec (k : Type*) (a : ℕ) := Fin a → k

structure Factor (k : Type*) [Field k] (a b : ℕ) where
  B : Vec k a → Vec k a → Vec k b
  left : ∀ u v w, B (u+v) w = B u w + B v w
  right : ∀ u v w, B u (v+w) = B u v + B u w

variable {k : Type*} [Field k] {a b : ℕ} (C : Factor k a b)

@[ext] structure Extension (C : Factor k a b) where
  x : Vec k a
  y : Vec k b

namespace Extension

theorem zero_first (v : Vec k a) : C.B 0 v = 0 := by
  have h := C.left 0 0 v
  rw [zero_add] at h
  exact add_left_cancel (show C.B 0 v + C.B 0 v = C.B 0 v + 0 by rw [add_zero]; exact h.symm)

theorem zero_second (v : Vec k a) : C.B v 0 = 0 := by
  have h := C.right v 0 0
  rw [zero_add] at h
  exact add_left_cancel (show C.B v 0 + C.B v 0 = C.B v 0 + 0 by rw [add_zero]; exact h.symm)

theorem neg_first (u v : Vec k a) : C.B (-u) v = - C.B u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← C.left,neg_add_cancel,zero_first]

instance : Group (Extension C) where
  one := ⟨0,0⟩
  mul u v := ⟨u.x + v.x, u.y + v.y + C.B u.x v.x⟩
  inv u := ⟨-u.x, -u.y + C.B u.x u.x⟩
  one_mul u := by
    apply Extension.ext
    · exact zero_add _
    · change 0 + u.y + C.B 0 u.x = u.y
      rw [zero_first, zero_add, add_zero]
  mul_one u := by
    apply Extension.ext
    · exact add_zero _
    · change u.y + 0 + C.B u.x 0 = u.y
      rw [zero_second, add_zero, add_zero]
  mul_assoc u v w := by
    apply Extension.ext
    · exact add_assoc _ _ _
    · change u.y + v.y + C.B u.x v.x + w.y + C.B (u.x+v.x) w.x =
        u.y + (v.y + w.y + C.B v.x w.x) + C.B u.x (v.x+w.x)
      rw [C.left,C.right]
      abel
  inv_mul_cancel u := by
    apply Extension.ext
    · exact neg_add_cancel _
    · change -u.y + C.B u.x u.x + u.y + C.B (-u.x) u.x = 0
      rw [neg_first]
      abel

def equiv : Extension C ≃ Vec k a × Vec k b where
  toFun u := (u.x,u.y)
  invFun v := ⟨v.1,v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype k] : Fintype (Extension C) := Fintype.ofEquiv _ (equiv C).symm

theorem order [Fintype k] : Fintype.card (Extension C) = Fintype.card k ^ (a+b) := by
  rw [Fintype.card_congr (equiv C)]
  simp [Vec, Fintype.card_fun, pow_add]

theorem is_p_group {p : ℕ} [Fact p.Prime] (B : Factor (ZMod p) a b) :
    IsPGroup p (Extension B) := by
  apply IsPGroup.of_card (n := a+b)
  rw [Nat.card_eq_fintype_card, order, ZMod.card]

variable {P : Type*} [Group P] (π : P →* Extension C)

def coords (u : P) : (Fin a ⊕ Fin b) → k := Sum.elim (π u).x (π u).y

theorem coords_onto (hπ : Function.Surjective π) : Function.Surjective (coords C π) := by
  intro u
  obtain ⟨g,hg⟩ := hπ ⟨fun i => u (.inl i), fun i => u (.inr i)⟩
  refine ⟨g, ?_⟩
  funext i
  unfold coords
  rw [hg]
  cases i <;> rfl

theorem first_degree (i : Fin a) : (fun g => (π g).x i) ∈ low k P 2 := by
  apply (mem_step _ 1 _).mpr
  intro g
  apply (mem_low_one k P _).mpr
  intro u
  simp only [diff_apply, Pi.sub_apply, shift_apply, one_mul, map_mul, map_one]
  change (π u).x i + (π g).x i - (π u).x i = (π g).x i - 0
  abel

theorem second_degree (i : Fin b) : (fun g => (π g).y i) ∈ low k P 3 := by
  apply (mem_step _ 2 _).mpr
  intro g
  have he : diff (shift k P) g (fun u => (π u).y i) =
      (fun u => (π g).y i + C.B (π u).x (π g).x i) := by
    funext x
    simp only [diff_apply, Pi.sub_apply, shift_apply, map_mul]
    change (π x).y i + (π g).y i + C.B (π x).x (π g).x i - (π x).y i = _
    abel
  rw [he]
  apply (mem_step _ 1 _).mpr
  intro h
  apply (mem_low_one k P _).mpr
  intro u
  simp only [diff_apply, Pi.sub_apply, shift_apply, one_mul, map_mul, map_one]
  change (π g).y i + C.B ((π u).x + (π h).x) (π g).x i -
      ((π g).y i + C.B (π u).x (π g).x i) =
      (π g).y i + C.B (π h).x (π g).x i - ((π g).y i + C.B 0 (π g).x i)
  rw [C.left, Pi.add_apply, zero_first, Pi.zero_apply]
  abel

def chart (hπ : Function.Surjective π) : Chart k P a b where
  coord := coords C π
  onto := coords_onto C π hπ
  degree i := by
    cases i with
    | inl j => exact first_degree C π j
    | inr j => exact second_degree C π j

end Extension

namespace Binary

/-- The low bit of Frobenius acts simultaneously on all coordinates.
Slot zero in the resulting high vector is the carry modulo four. -/
def factor (d : ℕ) : Factor (ZMod 2) (d+1) (d+1) where
  B u v := u 0 • v
  left u v w := add_smul (u 0) (v 0) w
  right u v w := smul_add (u 0) v w

abbrev PlaceGroup (v : Site) := Extension (factor (degree v))

theorem finite_obstruction {G : Type*} [Group G] [Fintype G]
    (f : ∀ v, PlaceGroup v →* G) :
    ∃ n, z (ZMod 2) (MonoidHom.id G) n + 112 * dim (ZMod 2) G n <
      ∑ v, z (ZMod 2) (f v) n := by
  apply obstruction_at_sites f
  intro v
  exact chart_binary
    (Extension.chart (factor (degree v)) (MonoidHom.id _) (fun x => ⟨x,rfl⟩))
    (by decide +kernel : 0 < t) (by decide +kernel : t < 1)

end Binary

namespace Ternary

theorem finite_obstruction {G : Type*} [Group G] [Fintype G]
    {P : Site → Type*} [∀ v, Group (P v)] [∀ v, Fintype (P v)]
    (C : ∀ v : Site, Factor (ZMod 3) 17 (second (start v)))
    (π : ∀ v, P v →* Extension (C v)) (hπ : ∀ v, Function.Surjective (π v))
    (f : ∀ v, P v →* G) :
    ∃ n, z (ZMod 3) (MonoidHom.id G) n + 608 * dim (ZMod 3) G n <
      ∑ v, z (ZMod 3) (f v) n := by
  apply obstruction_at_sites f
  intro v
  exact chart_ternary (Extension.chart (C v) (π v) (hπ v))
    (by decide +kernel : 0 < t) (by decide +kernel : t < 1)

end Ternary
end
end Ihara
