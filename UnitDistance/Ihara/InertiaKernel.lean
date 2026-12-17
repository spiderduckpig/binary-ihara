module

public import UnitDistance.Ihara.LocalPole
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

/-!
# All binary characters of a subgroup of the prescribed local model

The subgroup can meet inertia in any translation space. A character
nontrivial on this space cuts it into two equal fibers. Their images
in the constant field supply the additive subgroup and its nonzero coset.
-/
namespace UnitDistance.Ihara.Local.Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H B E Γ : Type} [Group H] [Group B] [Fintype B] [Field E] {q : H →* B}
variable (T : Trace E q)

def shift (z : E) (g : H) := T.act g z - z

theorem act_one (z : E) : T.act 1 z = z := by
  apply (T.act 1).injective
  rw [← T.comp,one_mul]

theorem shift_mul (z : E) (g h : H) :
    T.shift z (g*h) = T.shift z g + T.act g (T.shift z h) := by
  simp only [shift,T.comp,map_sub]
  abel

theorem shift_mul_ker (z : E) (hz : ∀ g, T.shift z g ∈ T.constants)
    {g : H} (hg : q g = 1) (h : H) :
    T.shift z (g*h) = T.shift z g + T.shift z h := by
  rw [T.shift_mul,T.trivial g hg _ (hz _)]

theorem shift_inv_ker (z : E) (hz : ∀ g, T.shift z g ∈ T.constants)
    {g : H} (hg : q g = 1) : T.shift z g⁻¹ = -T.shift z g := by
  have h := T.shift_mul_ker z hz hg g⁻¹
  rw [mul_inv_cancel,show T.shift z 1 = 0 by rw [shift,act_one,sub_self]] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem shift_conj (z : E) (hz : ∀ g, T.shift z g ∈ T.constants)
    (g : H) {h : H} (hh : q h = 1) : T.shift z (g*h*g⁻¹) = T.act g (T.shift z h) := by
  have hk : q (g*h*g⁻¹) = 1 := by simp [hh]
  have he := T.shift_mul_ker z hz hk g
  rw [inv_mul_cancel_right,T.shift_mul,add_comm (T.shift z g)] at he
  exact (add_right_cancel he).symm

structure Character (H E : Type) [Group H] [Field E] where
  val : H → E
  add : ∀ g h, val (g*h) = val g + val h
  bit : ∀ g, val g = 0 ∨ val g = 1

namespace Character
variable (χ : Character H E)

theorem one : χ.val 1 = 0 := by
  have h := χ.add 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem inv (g : H) : χ.val g⁻¹ = -χ.val g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← χ.add,inv_mul_cancel,χ.one]

theorem conj (g h : H) : χ.val (g*h*g⁻¹) = χ.val h := by
  rw [χ.add,χ.add,χ.inv]
  abel

theorem cocycle (g h : H) : χ.val (g*h) = χ.val g + T.act g (χ.val h) := by
  rw [χ.add]
  rcases χ.bit h with he | he <;> rw [he] <;> simp

theorem constant (g : H) : χ.val g ∈ T.constants := by
  rcases χ.bit g with he | he <;> simp [he]

end Character

variable (z : E) (hz : ∀ g, T.shift z g ∈ T.constants) (χ : Character H E)

def translationKernel : AddSubgroup E where
  carrier := {x | ∃ g, q g = 1 ∧ χ.val g = 0 ∧ T.shift z g = x}
  zero_mem' := ⟨1,map_one _,χ.one,by rw [shift,act_one,sub_self]⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,hg',rfl⟩ ⟨h,hh,hh',rfl⟩
    exact ⟨g*h,by simp [hg,hh],by rw [χ.add,hg',hh',add_zero],T.shift_mul_ker z hz hg _⟩
  neg_mem' := by
    rintro _ ⟨g,hg,hg',rfl⟩
    exact ⟨g⁻¹,by simp [hg],by rw [χ.inv,hg',neg_zero],T.shift_inv_ker z hz hg⟩

theorem kernel_stable_le (g : H) {x : E}
    (hx : x ∈ T.translationKernel z hz χ) : T.act g x ∈ T.translationKernel z hz χ := by
  obtain ⟨a,ha,ha',rfl⟩ := hx
  exact ⟨g*a*g⁻¹,by simp [ha],(χ.conj _ _).trans ha',T.shift_conj z hz g ha⟩

theorem kernel_difference {g h : H} (hg : q g = 1) (hh : q h = 1)
    (hχ : χ.val g = χ.val h) : T.shift z g - T.shift z h ∈ T.translationKernel z hz χ := by
  refine ⟨g*h⁻¹,by simp [hg,hh],?_,?_⟩
  · rw [χ.add,χ.inv,hχ,add_neg_cancel]
  · rw [T.shift_mul_ker z hz hg,T.shift_inv_ker z hz hh,sub_eq_add_neg]

theorem inertia_of_character (hi : ∀ g h, q g = 1 → q h = 1 → T.shift z g = T.shift z h → g = h)
    {a : H} (ha : q a = 1) (ha' : χ.val a = 1) :
    T.Inertia χ.val z (T.shift z a) (T.translationKernel z hz χ) := by
  refine ⟨?_,hz a,?_,?_,?_,hz,?_⟩
  · rintro ⟨w,g,hg,hg',he⟩
    change w ∈ T.constants
    rw [← he]
    exact hz _
  · rintro ⟨g,hg,hg',he⟩
    have h := hi _ _ hg ha he
    exact zero_ne_one (hg'.symm.trans ((congrArg χ.val h).trans ha'))
  · intro g x
    refine ⟨fun hx => ?_,fun hx => T.kernel_stable_le z hz χ g hx⟩
    have h := T.kernel_stable_le z hz χ g⁻¹ hx
    rwa [← T.comp,inv_mul_cancel,T.act_one] at h
  · intro g
    rw [← T.shift_conj z hz g ha]
    exact T.kernel_difference z hz χ (by simp [ha]) ha (χ.conj _ _)
  · intro g hg
    rcases χ.bit g with h | h
    · exact Or.inl ⟨h,g,hg,h,rfl⟩
    · exact Or.inr ⟨h,T.kernel_difference z hz χ hg ha (h.trans ha'.symm)⟩

end
end UnitDistance.Ihara.Local.Trace
