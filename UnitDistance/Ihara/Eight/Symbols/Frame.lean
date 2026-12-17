module

public import UnitDistance.Ihara.Eight.Symbols.Interface
public import UnitDistance.Ihara.Symbols.Completion
public import UnitDistance.BinaryTower.DirectJetLaw
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The twenty-two lifts are primitive in their assigned degrees.
A family of linear measurements on the group algebra suffices to
install the lifts as the first twenty-two elements of a PBW frame. -/
namespace UnitDistance.Ihara.Eight.Symbols
open UnitDistance.BinaryTower GroupAugmentation
open Three (bracket seq)
open UnitDistance.Ihara.Symbols
  (Initial block primitive tangent square_direction bracket_mem)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000
noncomputable section

abbrev values {B : Type} [Ring B] (x : Fin 8 → B) (n : ℕ) :=
  slot (seq x n 0) (seq x n 1) (seq x n 6) (seq x n 5) (seq x n 4)

theorem degree_pos : ∀ i ∈ List.range 22, 0 < degree i := by decide +kernel

variable {K P : Type} [Field K] [Group P] [Algebra (ZMod 2) K]

private theorem primitive_sq {z : A K P} {m : ℕ} (hz : z ∈ primitive K P m) :
    z^2 ∈ primitive K P (m+m) := by
  rw [pow_two]
  exact square_direction (n:=m) hz

private theorem primitive_br {y z : A K P} {m l : ℕ}
    (hy : y ∈ primitive K P m) (hz : z ∈ primitive K P l) :
    bracket y z ∈ primitive K P (m+l) := bracket_mem (m:=m) (n:=l) hy hz

theorem primitive_slot {a b c d e : A K P}
    (ha : a ∈ power K P 1) (hb : b ∈ power K P 1) (hc : c ∈ power K P 1)
    (hd : d ∈ power K P 1) (he : e ∈ power K P 1) (i : ℕ) (hi : i < 22) :
    slot a b c d e i ∈ primitive K P (degree i) := by
  have a₁ : a ∈ primitive K P 1 := tangent ha
  have b₁ : b ∈ primitive K P 1 := tangent hb
  have c₁ : c ∈ primitive K P 1 := tangent hc
  have d₁ : d ∈ primitive K P 1 := tangent hd
  have e₁ : e ∈ primitive K P 1 := tangent he
  have A₂ := primitive_sq a₁
  have B₂ := primitive_sq b₁
  have Z₃ := primitive_br A₂ b₁
  have W₄ := primitive_br A₂ B₂
  have C₃ := primitive_br a₁ (primitive_sq c₁)
  have D₄ := primitive_br a₁ (primitive_br c₁ (primitive_sq d₁))
  have E₅ := primitive_br a₁ (primitive_br c₁ (primitive_br d₁ (primitive_sq e₁)))
  have p₅ := primitive_sq W₄
  have p₇ := primitive_br C₃ b₁
  have p₈ := primitive_br C₃ B₂
  have p₉ := primitive_br C₃ Z₃
  have p₁₀ := primitive_br C₃ W₄
  have p₁₁ := primitive_br b₁ p₁₀
  have p₁₃ := primitive_br D₄ b₁
  have p₁₄ := primitive_br D₄ B₂
  have p₁₅ := primitive_br D₄ Z₃
  have p₁₆ := primitive_br D₄ W₄
  have p₁₇ := primitive_br D₄ p₇
  have p₁₉ := primitive_br E₅ b₁
  have p₂₀ := primitive_br E₅ B₂
  have p₂₁ := primitive_br E₅ Z₃
  interval_cases i <;> simp only [slot,degree]
  · exact b₁
  · exact A₂
  · exact B₂
  · exact Z₃
  · exact W₄
  · exact p₅
  · exact C₃
  · exact p₇
  · exact p₈
  · exact p₉
  · exact p₁₀
  · exact p₁₁
  · exact D₄
  · exact p₁₃
  · exact p₁₄
  · exact p₁₅
  · exact p₁₆
  · exact p₁₇
  · exact E₅
  · exact p₁₉
  · exact p₂₀
  · exact p₂₁

open scoped Classical

def Dual (x : Fin 8 → A K P) (n : ℕ) : Prop :=
  ∀ i < 22, ∃ l : A K P →ₗ[K] K,
    power K P (degree i+1) ≤ LinearMap.ker l ∧
    ∀ j < 22, l (values x n j) = if i = j then 1 else 0

theorem independent {x : Fin 8 → A K P} (hx : ∀ i, x i ∈ power K P 1)
    {n : ℕ} (hd : Dual x n) :
    Initial 22 degree (values x n) := by
  refine ⟨fun i hi => degree_pos i (List.mem_range.mpr hi),
    primitive_slot (hx _) (hx _) (hx _) (hx _) (hx _),?_⟩
  intro t
  apply DirectGrowth.Jet.dual
    (y:=fun i : ↥(block 22 degree t) => values x n i.val) (n:=t)
  intro i
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp i.property
  obtain ⟨l,hl,he⟩ := hd i.val (Finset.mem_range.mp hi)
  rw [hi'] at hl
  refine ⟨l,hl,fun j => ?_⟩
  have hj := (Finset.mem_filter.mp j.property).1
  rw [he j.val (Finset.mem_range.mp hj)]
  by_cases e : i = j <;> simp [Subtype.val_inj,e]

theorem complete [Finite P] (hp : IsPGroup 2 P) {x : Fin 8 → A K P} {n : ℕ}
    (h : Initial 22 degree (values x n)) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1)
      (seq x n 6) (seq x n 5) (seq x n 4) := by
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨y,w,S,first,ladder,card⟩ := h.complete hp
  exact ⟨⟨y,w,S,ladder,card⟩,fun i hi => (first i hi).1,fun i hi => (first i hi).2.1,
    fun i hi => (first i hi).2.2⟩

end
end UnitDistance.Ihara.Eight.Symbols
