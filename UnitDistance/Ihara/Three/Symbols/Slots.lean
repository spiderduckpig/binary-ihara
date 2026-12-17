module

public import UnitDistance.Ihara.Three.Symbols.Interface
public import UnitDistance.Ihara.Three.Symbols.Coordinates
public import UnitDistance.Ihara.Symbols.Completion
public import UnitDistance.BinaryTower.DirectJetLaw
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Separate the twelve initial directions by twelve word coefficients.
The words use a local alphabet of size three. Any injective choice of
three letters gives the same calculation, including across a period. -/
namespace UnitDistance.Ihara.Three.Symbols
open UnitDistance.BinaryTower GroupAugmentation Presentation
open Presentation.Cycling (Ext coeR)
open UnitDistance.Ihara.Symbols
  (Initial block primitive tangent square_direction bracket_mem)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
noncomputable section

/-- Ordered products in characteristic two. Both occurrences of the
middle word of the double bracket are kept here. -/
def terms : ℕ → List (List (Fin 3))
  | 0 => [[0]]
  | 1 => [[1]]
  | 2 => [[2]]
  | 3 => [[0,0]]
  | 4 => [[1,1]]
  | 5 => [[2,2]]
  | 6 => [[2,1,1],[1,1,2]]
  | 7 => [[2,2,1,1],[1,1,2,2]]
  | 8 => [[2,1],[1,2]]
  | 9 => [[1,1,0,0],[1,0,0,1],[1,0,0,1],[0,0,1,1]]
  | 10 => [[2,1,0,0],[2,0,0,1],[1,0,0,2],[0,0,1,2]]
  | 11 => [[1,0,0],[0,0,1]]
  | _ => []

def probe (i : ℕ) := (terms i).headD []

def hits (u : List (Fin 3)) : List (List (Fin 3)) → ℕ
  | [] => 0
  | w::ws => (if u = w then 1 else 0) + hits u ws

def Good (i : ℕ) : Prop :=
  0 < degree i ∧ degree i ≤ 4 ∧ (probe i).length = degree i ∧
    ((probe i).length < 4 ∨ ∃ a ∈ probe i, ∃ b ∈ probe i, a ≠ b) ∧
    ∀ j ∈ List.range 12, hits (probe i) (terms j) = if i = j then 1 else 0

instance (i : ℕ) : Decidable (Good i) := by unfold Good; infer_instance

theorem checked : ∀ i ∈ List.range 12, Good i := by decide +kernel

theorem expansion {B : Type} [Ring B] [CharP B 2] (x : Fin 3 → B)
    {i : ℕ} (hi : i < 12) :
    slot (x 0) (x 1) (x 2) i = ((terms i).map (word x)).sum := by
  have neg (a : B) : -a = a := neg_eq_of_add_eq_zero_left (Slope.twice _)
  interval_cases i <;>
    simp only [slot,terms,W,Z,bracket,pow_two,sub_eq_add_neg,neg,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cons,nil,
      mul_add,add_mul,add_assoc,mul_assoc,add_zero,mul_one]

variable {I K P : Type} [Field K] [Group P] [Algebra k K] {B : Set (Free I)}

theorem mixed_probe {f : Fin 3 → I} (hf : Function.Injective f) {i : ℕ} (hi : Good i) :
    Mixed ((probe i).map f) := by
  obtain ⟨_,hd,hl,hm,_⟩ := hi
  refine ⟨by rw [List.length_map,hl]; exact hd,?_⟩
  intro j h
  rcases hm with hm|⟨a,ha,b,hb,hab⟩
  · have hc := congrArg List.length h
    simp only [List.length_map,List.length_cons,List.length_nil] at hc
    omega
  have single (t : Fin 3) (ht : t ∈ probe i) : f t = j := by
    have hmem : f t ∈ (probe i).map f := List.mem_map_of_mem ht
    simpa [h] using hmem
  exact hab (hf ((single a ha).trans (single b hb).symm))

theorem primitive_slot {a b c : A K P}
    (ha : a ∈ power K P 1) (hb : b ∈ power K P 1) (hc : c ∈ power K P 1)
    (i : ℕ) (hi : i < 12) : slot a b c i ∈ primitive K P (degree i) := by
  have ha₁ : a ∈ primitive K P 1 := tangent ha
  have hb₁ : b ∈ primitive K P 1 := tangent hb
  have hc₁ : c ∈ primitive K P 1 := tangent hc
  have ha₂ : a^2 ∈ primitive K P 2 := by
    simpa only [pow_two,Nat.reduceAdd] using square_direction (n:=1) ha₁
  have hb₂ : b^2 ∈ primitive K P 2 := by
    simpa only [pow_two,Nat.reduceAdd] using square_direction (n:=1) hb₁
  have hc₂ : c^2 ∈ primitive K P 2 := by
    simpa only [pow_two,Nat.reduceAdd] using square_direction (n:=1) hc₁
  have hz : Z a b ∈ primitive K P 3 := bracket_mem (m:=1) (n:=2) hb₁ ha₂
  interval_cases i <;> simp only [slot,degree]
  · exact ha₁
  · exact hb₁
  · exact hc₁
  · exact ha₂
  · exact hb₂
  · exact hc₂
  · exact bracket_mem (m:=1) (n:=2) hc₁ hb₂
  · exact bracket_mem (m:=2) (n:=2) hc₂ hb₂
  · exact bracket_mem (m:=1) (n:=1) hc₁ hb₁
  · exact bracket_mem (m:=1) (n:=3) hb₁ hz
  · exact bracket_mem (m:=1) (n:=3) hc₁ hz
  · exact hz

open scoped Classical

omit [Algebra k K] in
theorem read_terms (z : Fin 3 → A K P) (l : A K P →ₗ[K] K) (u : List (Fin 3))
    (hl : ∀ w, l (word z w) = if u = w then 1 else 0)
    (ws : List (List (Fin 3))) :
    l ((ws.map (word z)).sum) = (hits u ws : K) := by
  induction ws with
  | nil => simp [hits]
  | cons a ws ih =>
    rw [List.map_cons,List.sum_cons,map_add,hl,ih,hits,Nat.cast_add]
    by_cases h : u = a <;> simp [h]

variable [CharP K 2] [Nonempty I]

theorem detect (hB : QuarticRelations B) (hp : IsPGroup 2 P)
    (x : I → A K P)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i))
    {f : Fin 3 → I} (hf : Function.Injective f) (i : ℕ) (hi : i < 12) :
    ∃ l : A K P →ₗ[K] K, power K P (degree i+1) ≤ LinearMap.ker l ∧
      ∀ j < 12, l (slot (x (f 0)) (x (f 1)) (x (f 2)) j) = if i = j then 1 else 0 := by
  let : CharP (A K P) 2 :=
    charP_of_injective_algebraMap (algebraMap k (A K P)).injective 2
  have good := checked i (List.mem_range.mpr hi)
  obtain ⟨l,hl,hr⟩ := pullback hB hp x v hv (mixed_probe hf good)
  rw [List.length_map,good.2.2.1] at hl
  have he (w : List (Fin 3)) :
      l (word (x ∘ f) w) = if probe i = w then 1 else 0 := by
    rw [show word (x ∘ f) w = word x (w.map f) by simp only [word,List.map_map],hr]
    simp only [hf.list_map.eq_iff]
  refine ⟨l,hl,fun j hj => ?_⟩
  change l (slot ((x ∘ f) 0) ((x ∘ f) 1) ((x ∘ f) 2) j) = _
  rw [expansion _ hj,read_terms _ _ _ he,good.2.2.2.2 j (List.mem_range.mpr hj)]
  split <;> simp

/-- Graded independence is simultaneous in all twelve slots and all
three-letter injections. -/
theorem independent (hB : QuarticRelations B) (hp : IsPGroup 2 P)
    (x : I → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i))
    {f : Fin 3 → I} (hf : Function.Injective f) :
    Initial 12 degree (slot (x (f 0)) (x (f 1)) (x (f 2))) := by
  refine ⟨fun i hi => (checked i (List.mem_range.mpr hi)).1,
    primitive_slot (hx _) (hx _) (hx _),?_⟩
  intro n
  apply DirectGrowth.Jet.dual
    (y:=fun i : ↥(block 12 degree n) => slot (x (f 0)) (x (f 1)) (x (f 2)) i.val) (n:=n)
  intro i
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp i.property
  obtain ⟨l,hl,he⟩ := detect hB hp x v hv hf i.val (Finset.mem_range.mp hi)
  rw [hi'] at hl
  refine ⟨l,hl,fun j => ?_⟩
  have hj := (Finset.mem_filter.mp j.property).1
  rw [he j.val (Finset.mem_range.mp hj)]
  by_cases e : i = j <;> simp [Subtype.val_inj,e]

end
end UnitDistance.Ihara.Three.Symbols
