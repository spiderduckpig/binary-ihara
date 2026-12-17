module

public import UnitDistance.BinaryTower.SmallGeneration

@[expose] public section

/-! Six elements and their conjugates suffice for a uniform bound on
the tail of every finite augmentation polynomial with bounded orbit. -/
namespace UnitDistance.BinaryTower.SixGrowth
open GroupAugmentation Involutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

variable {G A : Type} [Group G] [Group A] [Fintype G]

theorem paired (N : Subgroup G) [N.Normal] (u v : Fin 6 → G)
    (hgen : Subgroup.closure (Set.range u ∪ Set.range v) = ⊤)
    (hpair : ∀ i, (u i)⁻¹*v i ∈ N) : Generates N u := by
  let q := QuotientGroup.mk' N
  have he (i : Fin 6) : q (u i) = q (v i) := QuotientGroup.eq.mpr (hpair i)
  intro g
  have hm : g ∈ Submonoid.closure (Set.range u ∪ Set.range v) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,hgen]
    trivial
  have hw : ∃ w : List (Fin 6), q g = q (w.map u).prod := by
    induction hm using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨[i],by simp⟩
      · exact ⟨[i],by simp [he]⟩
    | one => exact ⟨[],by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨w,hw⟩ := ha
      obtain ⟨z,hz⟩ := hb
      exact ⟨w++z,by rw [map_mul,hw,hz,List.map_append,List.prod_append,map_mul]⟩
  obtain ⟨w,hw⟩ := hw
  have h : g*(w.map u).prod⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul,map_inv,hw,mul_inv_cancel]
  exact ⟨⟨_,h⟩,w,(inv_mul_cancel_right _ _).symm⟩

def Pairs (f : G →* A) (j : A) : Prop :=
  ∃ u v : Fin 6 → G, Subgroup.closure (Set.range u ∪ Set.range v) = ⊤ ∧
    ∀ i, f (v i) = j*f (u i)*j

theorem orbit_upper (f : G →* A) (j : A) (hf : Function.Injective f)
    (hj : j*j=1) (hn : ∀ g, ∃ y, f y = j*f g*j) (p : Pairs f j)
    {m : ℕ} (hm : (orbit f j).card ≤ m) (n : ℕ) :
    layer G n ≤ 2 * (m+1)^m * 6^n := by
  obtain ⟨u,v,hu,hv⟩ := p
  letI := normal f j
  have hg := paired (kernel f j) u v hu (fun i => diff_mem f (hv i))
  apply (upper (kernel f j) u hg n).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact (kernel_bound f hj hn hf).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) _).trans
      (Nat.pow_le_pow_right (by omega) hm))

end
end UnitDistance.BinaryTower.SixGrowth
