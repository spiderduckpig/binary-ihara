module

public import UnitDistance.BinaryTower.CyclingCompare
public import UnitDistance.BinaryTower.StripJetExtension
public import UnitDistance.BinaryTower.JetThreeLift
public import UnitDistance.BinaryTower.SolutionUnit

@[expose] public section

/-! If all relations have order at least three then every word of length
at most two has a coordinate in the graded Taylor algebra. This includes
the repeated pairs, without a restriction on the coefficient field. -/
namespace UnitDistance.Ihara.High.Symbols
open UnitDistance.BinaryTower GroupAugmentation Presentation
open Presentation.Cycling (Ext coeR)
open Presentation.Cycling.Reading (out out_single)
open Slope.Coordinates (extSpace base_mem ext_mul)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 3000
noncomputable section

variable {I K P : Type} [Field K] [Algebra k K] [Group P]
    {B : Set (Free I)}

abbrev filtration (K : Type) [Field K] [Algebra k K] (B : Set (Free I)) (n : ℕ) :=
  extSpace K (coeR K (AlgebraOf B)).toRingHom (level (gen B) n).toAddSubgroup

theorem coordinate (K : Type) [Field K] [Algebra k K]
    (hB : B ⊆ ↑(level (X : I → Free I) 3)) (u : List I) (hu : u.length < 3) :
    ∃ l : Ext K (AlgebraOf B) →ₗ[K] K,
      filtration K B (u.length+1) ≤ LinearMap.ker l ∧
      ∀ v : List I, l (word (coeR K _ ∘ gen B) v) = if u = v then 1 else 0 := by
  obtain ⟨l,hl⟩ := descend_linear B (coefficient u)
    ((ideal_bound B hB).trans (coefficient_zero hu))
  refine ⟨out K l,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a ∈ level (gen B) (u.length+1) at ha
    rw [gen,← map_level] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    change out K l (coeR K _ (project B b)) = 0
    have hz : coefficient u b = 0 :=
      LinearMap.mem_ker.mp (coefficient_zero (Nat.lt_succ_self _) hb)
    rw [out_single,hl,hz,map_zero]
  intro v
  rw [← map_word,out_single,gen,← map_word,hl,read_word]
  simp [apply_ite (algebraMap k K)]

/-- All words in the same low degree are independent modulo the next
power. In particular this applies to all the letters and their squares. -/
theorem taylor_independent (K : Type) [Field K] [Algebra k K]
    (hB : B ⊆ ↑(level (X : I → Free I) 3)) {n : ℕ} (hn : n < 3) :
    LinearIndependent K (fun u : {v : List I // v.length = n} =>
      (filtration K B (n+1)).mkQ (word (coeR K _ ∘ gen B) u.val)) := by
  rw [linearIndependent_iff']
  intro s a he i hi
  obtain ⟨l,hl,ht⟩ := coordinate K hB i.val (i.property.trans_lt hn)
  rw [i.property] at hl
  have hm : (∑ u ∈ s, a u • word (coeR K _ ∘ gen B) u.val) ∈ filtration K B (n+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (filtration K B (n+1)).mkQ _ = 0
    simpa only [map_sum,map_smul] using he
  have hh := LinearMap.mem_ker.mp (hl hm)
  rw [map_sum,Finset.sum_eq_single_of_mem i hi] at hh
  · simpa [ht] using hh
  intro j _ hj
  simp [ht,show i.val ≠ j.val from fun he => hj (Subtype.ext he.symm)]

theorem scalar_term (K : Type) [Field K] [Algebra k K] (hB : B ⊆ ↑(level (X : I → Free I) 3)) :
    ∃ ε : Ext K (AlgebraOf B) →ₐ[K] K, ∀ i, ε (coeR K _ (gen B i)) = 0 := by
  have hz : ∀ a ∈ B, eval (fun _ => (0:k)) a = 0 := by
    intro a ha
    have hm := down X (by decide : 1 ≤ 3) (hB ha)
    clear ha
    induction hm using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,hu,rfl⟩ := ha
      rw [eval_word]
      cases u with
      | nil => simp at hu
      | cons i u => rw [cons,zero_mul]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul _ _ _ hx => rw [map_smul,hx,smul_zero]
  obtain ⟨φ,hφ⟩ := lift B _ hz
  let ψ := (Algebra.ofId k K).comp φ
  let ε := Algebra.TensorProduct.lift (AlgHom.id K K) ψ (fun _ _ => Commute.all _ _)
  refine ⟨ε,fun j => ?_⟩
  change ε ((1:K) ⊗ₜ[k] gen B j) = 0
  simp [ε,ψ,Algebra.TensorProduct.lift_tmul,hφ]

theorem positive_part (ε : Ext K (AlgebraOf B) →ₐ[K] K)
    (hε : ∀ i, ε (coeR K _ (gen B i)) = 0)
    (b : Ext K (AlgebraOf B)) :
    b - ε b • (1 : Ext K (AlgebraOf B)) ∈ filtration K B 1 := by
  have hb (a : AlgebraOf B) :
      coeR K _ a - ε (coeR K _ a) • (1 : Ext K (AlgebraOf B)) ∈ filtration K B 1 := by
    have ha : a ∈ level (gen B) 0 := by rw [whole]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l,_,rfl⟩ := ha
      cases l with
      | nil => simp
      | cons i l =>
        have hu : coeR K _ (word (gen B) (i::l)) ∈ filtration K B 1 :=
          base_mem _ K (depth _ (by simp))
        simpa only [cons,map_mul,hε,zero_mul,zero_smul,sub_zero] using hu
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,map_add,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rcases (by decide : ∀ c : k, c = 0 ∨ c = 1) c with rfl|rfl
      · simp
      · simpa only [one_smul] using ha
  induction b using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | tmul c a =>
    rw [Cycling.single,map_smul,smul_assoc,← smul_sub]
    exact Submodule.smul_mem _ _ (hb a)

/-- Transport homogeneous coordinates back to the actual group algebra.
The map need only preserve the letters. -/
theorem read_lift [CharP K 2] [Nonempty I] (hB : B ⊆ ↑(level (X : I → Free I) 3))
    (hp : IsPGroup 2 P) (x : I → A K P)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i))
    (u : List I) (hu : u.length < 3) :
    ∃ l : A K P →ₗ[K] K, power K P (u.length+1) ≤ LinearMap.ker l ∧
      ∀ w : List I, l (word x w) = if u = w then 1 else 0 := by
  obtain ⟨ε,hε⟩ := scalar_term K hB
  have hd (g : P) : v (delta K g) - 1 ∈ filtration K B 1 := by
    have he : ε (v (delta K g)) = 1 :=
      Cycling.test_group ε (v.toMonoidHom.comp (MonoidAlgebra.of K P)) hp g
    simpa only [he,one_smul] using positive_part ε hε (v (delta K g))
  have hf {a : A K P} (ha : a ∈ power K P (u.length+1)) :
      v a ∈ filtration K B (u.length+1) :=
    Cycling.Cubic.filtered (filtration K B)
      (fun _ _ _ hb hc => ext_mul _
        (weights (gen B) (fun _ => Classical.choice (inferInstance : Nonempty I))) hb hc)
      v hd u.length ha
  obtain ⟨l,hl,ht⟩ := coordinate K hB u hu
  refine ⟨l.comp v.toLinearMap,fun _ ha => hl (hf ha),?_⟩
  intro w
  change l (v (word x w)) = _
  rw [word,map_list_prod,List.map_map,show v ∘ x = coeR K _ ∘ gen B from funext hv]
  exact ht w

end
end UnitDistance.Ihara.High.Symbols
