module

public import UnitDistance.Ihara.High.Symbols.Quadratic

@[expose] public section

/-! Ordered words up to length four other than fourth powers have
well-defined coefficient readings whenever the quartic parts of the
relations are pure fourth powers. The readings pull back through any
local representation taking the chosen elements to the letters. -/
namespace UnitDistance.Ihara.Three.Symbols
open UnitDistance.BinaryTower GroupAugmentation Presentation
open Presentation.Cycling (Ext coeR)
open Presentation.Cycling.Reading (out out_single)
open Slope.Coordinates (ext_mul)
open High.Symbols (filtration scalar_term positive_part)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
noncomputable section

variable {I K P : Type} [Field K] [Group P] [Algebra k K]
    {B : Set (Free I)} {u : List I}

def QuarticRelations (B : Set (Free I)) : Prop :=
  ∀ p ∈ B, p ∈ level X 5 ∨ ∃ i : I, p - (X i)^4 ∈ level X 5

def Mixed (u : List I) : Prop :=
  u.length ≤ 4 ∧ ∀ i, u ≠ [i,i,i,i]

theorem fourth_word (i : I) : (X i)^4 = word X [i,i,i,i] := by
  rw [show 4 = 2*2 by decide,pow_mul,pow_two,pow_two]
  simp only [cons,nil,mul_one,mul_assoc]

theorem QuarticRelations.four (hB : QuarticRelations B) :
    B ⊆ ↑(level (X : I → Free I) 4) := by
  intro p hp
  change p ∈ level X 4
  rcases hB p hp with h|⟨i,h⟩
  · exact down X (by decide : 4 ≤ 5) h
  have h4 : (X i)^4 ∈ level X 4 := by
    rw [fourth_word]
    exact depth X le_rfl
  simpa only [sub_add_cancel] using Submodule.add_mem _ (down X (by decide : 4 ≤ 5) h) h4

theorem QuarticRelations.kills (hB : QuarticRelations B) (hu : Mixed u) :
    Presentation.ideal B ≤ LinearMap.ker (coefficient u) := by
  have hd : level X 5 ≤ LinearMap.ker (coefficient u) :=
    coefficient_zero (Nat.lt_succ_of_le hu.1)
  have hz (p : Free I) (hp : p ∈ B) : coefficient u p = 0 := by
    rcases hB p hp with hp|⟨i,hi⟩
    · exact LinearMap.mem_ker.mp (hd hp)
    have he := LinearMap.mem_ker.mp (hd hi)
    rwa [map_sub,fourth_word,read_word,ite_eq_right (hu.2 i),sub_zero] at he
  have ha (a : Free I) : a ∈ level X 0 := by rw [all_words]; trivial
  apply Submodule.span_le.mpr
  rintro _ ⟨a,p,b,hp,rfl⟩
  apply LinearMap.mem_ker.mpr
  have hp4 : p ∈ level X 4 := hB.four hp
  have ha' := ha a
  induction ha' using Submodule.span_induction with
  | mem a he =>
    obtain ⟨v,_,rfl⟩ := he
    cases v with
    | cons i v =>
      have hv : word X (i::v) ∈ level X 1 := depth X (by simp)
      have hm := Presentation.mul (Presentation.mul hv hp4) (ha b)
      exact LinearMap.mem_ker.mp (hd hm)
    | nil =>
      rw [nil,one_mul]
      have hb := ha b
      induction hb using Submodule.span_induction with
      | mem b he =>
        obtain ⟨w,_,rfl⟩ := he
        cases w with
        | nil => rw [nil,mul_one,hz p hp]
        | cons i w =>
          have hw : word X (i::w) ∈ level X 1 := depth X (by simp)
          have hm := Presentation.mul hp4 hw
          exact LinearMap.mem_ker.mp (hd hm)
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add,map_add,h₁,h₂,add_zero]
      | smul _ _ _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul,add_mul,map_add,h₁,h₂,add_zero]
  | smul _ _ _ h => rw [smul_mul_assoc,smul_mul_assoc,map_smul,h,smul_zero]

theorem coordinate (K : Type) [Field K] [Algebra k K]
    (hB : QuarticRelations B) (hu : Mixed u) :
    ∃ l : Ext K (AlgebraOf B) →ₗ[K] K,
      filtration K B (u.length+1) ≤ LinearMap.ker l ∧
      ∀ w : List I, l (word (coeR K _ ∘ gen B) w) = if u = w then 1 else 0 := by
  obtain ⟨l,hl⟩ := descend_linear B (coefficient u) (hB.kills hu)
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
  intro w
  rw [← map_word,out_single,gen,← map_word,hl,read_word]
  simp [apply_ite (algebraMap k K)]

theorem pullback [CharP K 2] [Nonempty I] (hB : QuarticRelations B)
    (hp : IsPGroup 2 P) (x : I → A K P)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i))
    (hu : Mixed u) :
    ∃ l : A K P →ₗ[K] K, power K P (u.length+1) ≤ LinearMap.ker l ∧
      ∀ w : List I, l (word x w) = if u = w then 1 else 0 := by
  have h3 : B ⊆ ↑(level (X : I → Free I) 3) :=
    fun _ h => down X (by decide : 3 ≤ 4) (hB.four h)
  obtain ⟨ε,hε⟩ := scalar_term K h3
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
  obtain ⟨l,hl,ht⟩ := coordinate K hB hu
  refine ⟨l.comp v.toLinearMap,fun _ ha => hl (hf ha),?_⟩
  intro w
  change l (v (word x w)) = _
  rw [word,map_list_prod,List.map_map,show v ∘ x = coeR K _ ∘ gen B from funext hv]
  exact ht w

end
end UnitDistance.Ihara.Three.Symbols
