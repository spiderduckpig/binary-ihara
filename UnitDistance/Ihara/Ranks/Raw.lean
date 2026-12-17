module

public import UnitDistance.Ihara.Ranks.Shapes
public import UnitDistance.BinaryTower.CyclingRing

@[expose] public section

/-! Derivative rows with all translates and with a finite list of labels. -/

namespace UnitDistance.Ihara.Ranks
open Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open UnitDistance.BinaryTower Presentation
open Presentation.Cycling (equation constraints idx orbit clock orb_weight)
open Slope
open Slope.Weights (shiftLetters)
variable {B : Type} [Ring B] [Algebra (ZMod 2) B] {K : Type} [Field K] [Algebra K B]
variable {F : ℕ → Submodule K B}
variable {d L r j m : ℕ} {C : Cut} {x : Fin (d+2) → B}


def raw {ι : Type} (k : Type) [Field k] [Algebra k B] (x : ι → B) (R : Set (Free ι)) :
    Submodule k (ι → B) := ⨆ p ∈ R, row k (D x p)

def translate (d L r : ℕ) (x : Fin (d+2) → B) (s j m : ℕ) :=
  D x (equation d X (2^r) L s j m)

def translates (k : Type) [Field k] [Algebra k B] (d L r : ℕ) (x : Fin (d+2) → B)
    (S : Finset (ℕ × ℕ)) : Submodule k (Fin (d+2) → B) :=
  ⨆ s : Fin (d+1), ⨆ p ∈ S, row k (translate d L r x s.val p.1 p.2)

omit [Algebra (ZMod 2) B] in
theorem row_factor {ι : Type} {u v : ι → B} {a : B} (h : ∀ i, u i = a * v i) :
    row K u ≤ row K v := by
  rintro _ ⟨b,rfl⟩
  exact ⟨b*a,by funext i; change b*a*v i = b*u i; rw [h,mul_assoc]⟩

omit [Algebra (ZMod 2) B] in
theorem row_zero {ι : Type} {u : ι → B} (hu : ∀ j, u j = 0) : row K u = ⊥ := by
  apply bot_unique
  rintro _ ⟨b,rfl⟩
  apply (Submodule.mem_bot K).mpr
  funext j
  change b*u j = 0
  rw [hu,mul_zero]

theorem Filtered.D_eq {ι : Type} (hf : Filtered F) (hl : F L = ⊥) {z : ι → B}
    (hz : ∀ i, z i ∈ F 1) {a b : Free ι} (h : a-b ∈ level X (L+1)) :
    D z a = D z b := by
  funext i
  have hh := hf.D_mem hz h i
  rwa [hl,Submodule.mem_bot,map_sub,Pi.sub_apply,sub_eq_zero] at hh

theorem Filtered.D_zero {ι : Type} (hf : Filtered F) (hl : F L = ⊥) {z : ι → B}
    (hz : ∀ i, z i ∈ F 1) {p : Free ι} (hp : p ∈ level X (L+1)) :
    row K (D z p) = ⊥ := by
  apply row_zero
  intro j
  have hh := hf.D_mem hz hp j
  rwa [hl,Submodule.mem_bot] at hh

theorem turn_free (d : ℕ) (hr : L < 2^r) (s j m : ℕ) :
    equation d X (2^r) L (s+(d+1)) j m -
    clock X ^ (2^r-1) * equation d X (2^r) L s j m * clock X ∈ level X (L+1) := by
  let E := {p : Free (Fin (d+2)) | p ∈ level X (L+1)}
  let z := gen E
  let : CharP (AlgebraOf E) 2 := Presentation.char E (fun _ h => down X (Nat.succ_pos L) h)
  have he := Cycling.killed z (truncated E (n:=L+1) (fun _ h => h)) hr
  let f := Cycling.rotate (by positivity : 0 < 2^r) he
  have hr₁ : f ∘ shiftLetters (orbit (2^r) z) s =
      shiftLetters (orbit (2^r) z) (s+(d+1)) := by
    funext i
    rw [Function.comp_apply,shiftLetters,shiftLetters,← Nat.add_assoc]
    exact (Cycling.turn (by positivity) he (i+s)).symm
  have hs := scale_map (j:=j) (m:=m) (L:=L) f (orbit (2^r) z) s
  rw [show shiftLetters (f ∘ orbit (2^r) z) s = shiftLetters (orbit (2^r) z) (s+(d+1))
      from hr₁] at hs
  apply ideal_bound E (n:=L+1) (fun _ h => h)
  apply (relation E).mp
  have hh (i a b : ℕ) :
      project E (equation d X (2^r) L i a b) = equation d z (2^r) L i a b :=
    Cycling.map_eq d (project E).toRingHom X _ _ _
  have hc : project E (clock (X : Fin (d+2) → _)) = clock z := by
    rw [clock,map_add,map_one]; rfl
  rw [map_mul,map_mul,map_pow,hh,hh,hc]
  exact hs.symm

end
end UnitDistance.Ihara.Ranks

