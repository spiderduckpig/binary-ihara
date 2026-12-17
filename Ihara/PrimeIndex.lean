module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Prime.Pow

@[expose] public section

/-!
# Prime steps inside finite p-groups

A subgroup of order p to the n plus one has a scalar character cutting
out a subgroup of order p to the n. Successive subgroups need only be
normal in the preceding one.
-/

namespace Ihara

noncomputable section
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

theorem prime_character [Finite G] {n : ℕ} (h : Nat.card G = p ^ (n+1)) :
    ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧
      χ.ker.index = p ∧ Nat.card χ.ker = p ^ n := by
  obtain ⟨U,hU⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p
    (show p ^ n ∣ Nat.card G by rw [h,pow_succ]; exact dvd_mul_right _ _)
  have hi : U.index = p := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card U from Nat.card_pos)
    rw [U.card_mul_index,hU,h,pow_succ]
  have hn : U.Normal := Subgroup.normal_of_index_eq_minFac_card
    (by rw [hi,h,hp.out.pow_minFac (Nat.succ_ne_zero n)])
  have hc : Nat.card (G ⧸ U) = p := U.index_eq_card.symm.trans hi
  have : IsCyclic (G ⧸ U) := isCyclic_of_prime_card hc
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G ⧸ U)
  let e := (zmodMulEquivOfGenerator hg hc).symm
  let χ := e.toMonoidHom.comp (QuotientGroup.mk' U)
  have he : χ.ker = U := by
    ext x
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' U x) = 1 ↔ _
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff x
  refine ⟨χ,e.surjective.comp (QuotientGroup.mk'_surjective U),?_,?_⟩
  · rw [he,hi]
  · rw [he,hU]

variable (H : Subgroup G) (χ : H →* Multiplicative (ZMod p))

def nextSubgroup : Subgroup G := χ.ker.map H.subtype

theorem next_le : nextSubgroup H χ ≤ H := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem next_mem (x : G) (hx : x ∈ H) :
    x ∈ nextSubgroup H χ ↔ χ ⟨x,hx⟩ = 1 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro he
    exact ⟨⟨x,hx⟩,he,rfl⟩

theorem next_card : Nat.card (nextSubgroup H χ) = Nat.card χ.ker :=
  Subgroup.card_map_of_injective H.subtype_injective

theorem next_index (hi : χ.ker.index = p) : (nextSubgroup H χ).index = p * H.index := by
  rw [nextSubgroup,Subgroup.index_map_subtype,hi]

end
end Ihara
