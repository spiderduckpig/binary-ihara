module

public import UnitDistance.Ihara.Eight.Symbols.Frame
public import UnitDistance.Ihara.High.Symbols.Quadratic
public import UnitDistance.Ihara.High.CycleCore
public import UnitDistance.Ihara.Three.Reverse

@[expose] public section

/-! Transport the binary readings through the two-sided quotient,
extension of scalars and the local representation. No surjectivity
or assumption on the size of the coefficient field is needed. -/
namespace UnitDistance.Ihara.Eight.Symbols
open UnitDistance.BinaryTower GroupAugmentation Presentation
open Presentation.Cycling (Ext coeR)
open Presentation.Cycling.Reading (out out_single)
open Slope.Coordinates (ext_mul)
open High.Symbols (filtration scalar_term positive_part)
open Three (bracket seq constraints rev_level Space singleLetter)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
noncomputable section

theorem map_values {U V : Type} [Ring U] [Ring V] (f : U →+* V)
    {x : Fin 8 → U} {y : Fin 8 → V} (hf : ∀ i, f (x i) = y i)
    (n j : ℕ) (hj : j < 22) :
    f (values x n j) = values y n j := by
  have he (t : ℕ) : f (seq x n t) = seq y n t := hf _
  interval_cases j <;> simp only [values,slot,bracket,map_mul,map_sub,map_pow,he]

variable {K P : Type} [Field K] [Algebra k K] [Group P]
    {B : Set (Free (Fin 8))} {n : ℕ}

/-- A linear measurement which vanishes on the full relation ideal
defines the same measurement in every coefficient field. -/
theorem Readings.extend (K : Type) [Field K] [Algebra k K]
    (h : Readings B n) (i : ℕ) (hi : i < 22) :
    ∃ l : Ext K (AlgebraOf B) →ₗ[K] K,
      filtration K B (degree i+1) ≤ LinearMap.ker l ∧
      ∀ j < 22, l (values (coeR K _ ∘ gen B) n j) = if i = j then 1 else 0 := by
  obtain ⟨l,hiB,hd,ht⟩ := h i hi
  obtain ⟨f,hf⟩ := descend_linear B l hiB
  refine ⟨out K f,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a ∈ level (gen B) (degree i+1) at ha
    rw [gen,← map_level] at ha
    obtain ⟨b,hb,rfl⟩ := ha
    change out K f (coeR K _ (project B b)) = 0
    rw [out_single,hf,LinearMap.mem_ker.mp (hd hb),map_zero]
  intro j hj
  have hq := map_values (project B).toRingHom (x:=X) (y:=gen B) (fun _ => rfl) n j hj
  have he := map_values (coeR K _).toRingHom (x:=gen B) (y:=coeR K _ ∘ gen B)
    (fun _ => rfl) n j hj
  change project B (values X n j) = _ at hq
  change coeR K _ (values (gen B) n j) = _ at he
  rw [← he,← hq,out_single,hf,ht j hj]
  split <;> simp

variable [CharP K 2]

theorem Readings.dual (h : Readings B n)
    (hb : B ⊆ ↑(level (X : Fin 8 → Free (Fin 8)) 3))
    (hp : IsPGroup 2 P) (x : Fin 8 → A K P)
    (v : A K P →ₐ[K] Ext K (AlgebraOf B)) (hv : ∀ i, v (x i) = coeR K _ (gen B i)) :
    Dual x n := by
  obtain ⟨ε,hε⟩ := scalar_term K hb
  have hd (g : P) : v (delta K g) - 1 ∈ filtration K B 1 := by
    have he : ε (v (delta K g)) = 1 :=
      Cycling.test_group ε (v.toMonoidHom.comp (MonoidAlgebra.of K P)) hp g
    simpa only [he,one_smul] using positive_part ε hε (v (delta K g))
  intro i hi
  have hf {a : A K P} (ha : a ∈ power K P (degree i+1)) :
      v a ∈ filtration K B (degree i+1) :=
    Cycling.Cubic.filtered (filtration K B)
      (fun _ _ _ ha hb => ext_mul _ (weights (gen B) (fun _ => 0)) ha hb)
      v hd (degree i) ha
  obtain ⟨l,hl,ht⟩ := h.extend K i hi
  refine ⟨l.comp v.toLinearMap,fun _ ha => hl (hf ha),?_⟩
  intro j hj
  have he := map_values v.toRingHom (x:=x) (y:=coeR K _ ∘ gen B) hv n j hj
  change l (v.toRingHom (values x n j)) = _
  rw [he,ht j hj]

theorem adapted_of_readings [Finite P] {C : High.Cut} {N r : ℕ}
    (h : Readings (constraints 6 C N (2^r)) n) (hp : IsPGroup 2 P) (hn : 2 ≤ N)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 C N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 C N r i) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1)
      (seq x n 6) (seq x n 5) (seq x n 4) := by
  have hb : constraints 6 C N (2^r) ⊆ ↑(level (X : Fin 8 → Free (Fin 8)) 3) := by
    rintro _ ⟨p,hp,rfl⟩
    exact rev_level (High.Cycling.all_three 6 C (2^r) hn hp)
  exact complete hp (independent hx (h.dual hb hp x v hv))

end
end UnitDistance.Ihara.Eight.Symbols
