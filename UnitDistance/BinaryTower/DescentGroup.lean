module

public import UnitDistance.MixedTower.Local.UpperTower

@[expose] public section

/-! If a normal subgroup maps onto the full lower quotient, then any
quotient of the kernel killing their intersection extends to the whole
group. The construction controls every comparable subgroup. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {H G Q P : Type*} [Group H] [Group G] [Group Q] [Group P]
    (j : H →* G) (p : G →* Q) (f : H →* P)

theorem extend_projection (hj : j.range = p.ker) (U : Subgroup G) [U.Normal]
    (hu : U.map p = ⊤) (hk : ∀ a, j a ∈ U → f a = 1) :
    ∃ F : G →* P, (∀ x, F (j x) = f x) ∧
      ∀ V : Subgroup G, (V ≤ U ∨ U ≤ V) → (∀ a, j a ∈ V → f a = 1) →
        ∀ x ∈ V, F x = 1 := by
  let q := QuotientGroup.mk' U
  let r := q.comp j
  have decomp (x : G) : ∃ a : H, ∃ y ∈ U, j a = x*y⁻¹ := by
    obtain ⟨y,hy,he⟩ : p x ∈ U.map p := by rw [hu]; exact Subgroup.mem_top _
    have hh : x*y⁻¹ ∈ j.range := by
      rw [hj,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    obtain ⟨a,ha⟩ := hh
    exact ⟨a,y,hy,ha⟩
  have hr : Function.Surjective r := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U z
    obtain ⟨a,y,hy,he⟩ := decomp x
    refine ⟨a,?_⟩
    change q (j a) = q x
    rw [he,map_mul,map_inv,show q y = 1 from (QuotientGroup.eq_one_iff _).mpr hy,inv_one,mul_one]
  have hs : r.ker ≤ f.ker := fun a ha => hk a ((QuotientGroup.eq_one_iff _).mp ha)
  choose t ht using hr
  let g := r.liftOfRightInverseAux t ht f hs
  have he (x : H) : g (r x) = f x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ ht _ hs _
  refine ⟨g.comp q,he,?_⟩
  intro V hv hf x hx
  change g (q x) = 1
  rcases hv with h|h
  · rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr (h hx),map_one]
  obtain ⟨a,y,hy,ha⟩ := decomp x
  have ht' : r a = q x := by
    rw [show r a = q (j a) from rfl,ha,map_mul,map_inv,
      show q y = 1 from (QuotientGroup.eq_one_iff _).mpr hy,inv_one,mul_one]
  rw [← ht',he]
  exact hf _ (ha.symm ▸ V.mul_mem hx (V.inv_mem (h hy)))

theorem order_image [Finite G] [Finite H] (hj : j.range = p.ker)
    (hi : Function.Injective j) {L : Subgroup H} {M : Subgroup G}
    (h : ∀ x, j x ∈ M ↔ x ∈ L) :
    Nat.card (M.map p) * Nat.card L = Nat.card M := by
  have he : p.ker ⊓ M = L.map j := by
    rw [← hj]
    ext x
    constructor
    · rintro ⟨⟨a,rfl⟩,ha⟩
      exact ⟨a,(h a).mp ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,rfl⟩,(h a).mpr ha⟩
  have hh := p.ker.relIndex_mul_card M
  rwa [he,Subgroup.relIndex_ker,Subgroup.card_map_of_injective hi] at hh

end
end UnitDistance.BinaryTower.Ramification.Compare
