module

public import UnitDistance.BinaryTower.TenCoordinates

@[expose] public section

/-! One surviving involution suffices for growth in the five-dimensional quotient. -/
namespace UnitDistance.BinaryTower.DirectGrowth
open GroupAugmentation Finset Module TenGrowth
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

variable {Q : Type} [Group Q] [Fintype Q]

def Recurs (Q : Type) [Group Q] : Prop :=
  ∀ n, layer Q (n+2) ≤ 4*(layer Q (n+1) + layer Q n)

def rm (x : A k Q) : A k Q →ₗ[k] A k Q :=
  ⟨⟨fun y => y*x, fun _ _ => add_mul ..⟩, fun _ _ => smul_mul_assoc ..⟩

/-- Remove the last letter. A product involving the distinguished
letter on the right is the only term needing separate treatment. -/
theorem step (x : A k Q) {d : ℕ} (v : Fin d → A k Q)
    (hv : power k Q 1 ≤ Submodule.span k (Set.range v) ⊔
      (Submodule.span k {x} ⊔ power k Q 2))
    (n : ℕ) (S : Submodule k (A k Q)) (hS : power k Q (n+2) ≤ S)
    (hx : ∀ a ∈ power k Q n, a*x ∈ S) :
    ∃ U : Submodule k (A k Q), finrank k U ≤ layer Q n * d ∧
      power k Q (n+1) ≤ U ⊔ S := by
  obtain ⟨e,u,he,_,hu⟩ := representatives _ _ (power_succ_le k Q n)
  let w := fun p : Fin e × Fin d => u p.1 * v p.2
  let U := Submodule.span k (Set.range w)
  refine ⟨U,?_,?_⟩
  · have h := finrank_range_le_card (R:=k) w
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    rwa [show layer Q n = e by unfold layer; omega]
  apply TenGrowth.add_le
  intro a ha b hb
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (hv hb)
  obtain ⟨c,hc,t,ht,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hc
  have haz : a*(r • x + t) ∈ S := by
    rw [mul_add,mul_smul_comm]
    exact S.add_mem (S.smul_mem r (hx a ha)) (hS (mul_mem_add k Q ha ht))
  obtain ⟨b,hb',l,hl,rfl⟩ := Submodule.mem_sup.mp (hu ha)
  have hμ : l * (y+(r • x+t)) ∈ S := by
    have ht := mul_mem_add k Q hl hb
    exact hS ht
  have hz' : b*(r • x + t) ∈ S := by
    have hl' := power_succ_le k Q n hl
    have ht' : l*(r • x+t) ∈ S := by
      rw [mul_add,mul_smul_comm]
      exact S.add_mem (S.smul_mem r (hx l hl')) (hS (mul_mem_add k Q hl' ht))
    rw [add_mul] at haz
    exact (S.add_mem_iff_left ht').mp haz
  rw [add_mul,mul_add b,add_assoc]
  exact Submodule.mem_sup.mpr ⟨_,products u v hb' hy,_,S.add_mem hz' hμ,rfl⟩

/-- If the distinguished letter squares to zero, a word ends in
one of the ordinary letters or one of them followed by that letter. -/
theorem recurs (h : layer Q 1 ≤ 5) (x : A k Q)
    (hx : x ∈ power k Q 1) (hn : x ∉ power k Q 2) (hxx : x*x = 0) :
    Recurs Q := by
  let W := Submodule.span k {x} ⊔ power k Q 2
  have hW : W ≤ power k Q 1 :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (power_succ_le k Q 1)
  have hs : power k Q 2 < W := by
    refine lt_of_le_not_ge le_sup_right ?_
    exact fun hw => hn (hw (Submodule.mem_sup_left (Submodule.subset_span (by simp))))
  obtain ⟨d,v,hd,_,hv⟩ := representatives _ _ hW
  have hd' : d ≤ 4 := by
    have hg := Submodule.finrank_lt_finrank_of_lt hs
    change finrank k (power k Q 1) - finrank k (power k Q 2) ≤ 5 at h
    omega
  intro n
  let P := power k Q (n+3)
  have hS : power k Q (n+2) ≤ P.comap (rm x) := fun _ ha => mul_mem_add k Q ha hx
  obtain ⟨U,hu,hu'⟩ := step x v hv n (P.comap (rm x)) hS (by
    intro a _
    change a*x*x ∈ P
    rw [mul_assoc,hxx,mul_zero]
    exact P.zero_mem)
  let S := U.map (rm x) ⊔ P
  obtain ⟨V,hv,hv'⟩ := step x v hv (n+1) S le_sup_right (by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp (hu' ha)
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hb,rfl⟩,_,hc,rfl⟩)
  have hm := Submodule.finrank_mono hv'
  have hvS := Submodule.finrank_sup_add_finrank_inf_eq V S
  have huP := Submodule.finrank_sup_add_finrank_inf_eq (U.map (rm x)) P
  have hle := Submodule.finrank_map_le (rm x) U
  have h₁ := hu.trans (Nat.mul_le_mul_left _ hd')
  have h₂ := hv.trans (Nat.mul_le_mul_left _ hd')
  change finrank k (power k Q (n+2)) - finrank k P ≤ _
  change finrank k (power k Q (n+2)) ≤ finrank k ↥(V ⊔ S) at hm
  unfold S at *
  omega

end
end UnitDistance.BinaryTower.DirectGrowth
