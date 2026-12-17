module

public import UnitDistance.BinaryTower.CycleRank

@[expose] public section

/-! The actual augmentation boundary is strict for every generating
family. Hence its relation space has exactly the prescribed cost. -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module Submodule GroupAugmentation Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

variable (P : Plan)

variable {G : Type} [Group G] [Fintype G] (s : Fin 12 → G)

def boundary : V G →ₗ[k] A k G where
  toFun v := ∑ i, v i * (delta k (s i)-1)
  map_add' := by intros; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,smul_mul_assoc,smul_sum,RingHom.id_apply]

theorem left (a : A k G) (v : V G) :
    boundary s (fun i => a*v i) = a*boundary s v := by
  simp only [boundary,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_assoc]

theorem single (i : Fin 12) :
    delta k (s i)-1 ∈ LinearMap.range (boundary s) := by
  refine ⟨(fun j => if j=i then 1 else 0),?_⟩
  simp [boundary,ite_mul]

theorem differences (h : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    delta k g-1 ∈ LinearMap.range (boundary s) := by
  have hm : g ∈ Submonoid.closure (Set.range s) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,h]
    trivial
  induction hm using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨j,rfl⟩ := hg
    exact single s j
  | one => simp
  | mul a b _ _ ha hb =>
    obtain ⟨v,hv⟩ := hb
    have he : delta k a*(delta k b - 1) ∈ LinearMap.range (boundary s) :=
      ⟨fun i => delta k a * v i, by rw [left,hv]⟩
    rw [mul_sub,delta_mul,mul_one] at he
    simpa only [sub_add_sub_cancel] using Submodule.add_mem _ he ha

theorem adjusted (h : Subgroup.closure (Set.range s) = ⊤) (a : A k G) :
    a - augmentation k G a • (1:A k G) ∈ LinearMap.range (boundary s) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | single g c =>
    rw [augmentation_single,show MonoidAlgebra.single g c = c • delta k g by simp [delta],
      ← smul_sub]
    exact Submodule.smul_mem _ c (differences s h g)

theorem exact_power (h : Subgroup.closure (Set.range s) = ⊤) :
    strict G (boundary s) := by
  intro n
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    change (∑ i, v i * (delta k (s i)-1)) ∈ _
    exact Submodule.sum_mem _ (fun i _ => mul_mem_succ k G (hv i trivial) (by simp))
  rw [power]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have ht := adjusted s h b
  rw [hb,zero_smul,sub_zero] at ht
  obtain ⟨v,hv⟩ := ht
  exact ⟨fun i => a*v i, fun i _ => mul_mem_right k G _ _ _ ha,by rw [left,hv]⟩

theorem mass_identity (h : Subgroup.closure (Set.range s) = ⊤) {M : ℕ}
    (hg : IsPGroup 2 G) (hn : Nat.card G ≤ M) :
    1 = (1-12*(P.t:ℝ))*hilbert P G M + cost P (W G) (LinearMap.ker (boundary s)) M :=
  cycles P G (exact_power s h) hg hn

end
end UnitDistance.BinaryTower.SixGrowth
