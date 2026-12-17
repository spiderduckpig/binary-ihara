module

public import UnitDistance.BinaryTower.WordPowers
public import UnitDistance.BinaryTower.Fusion

@[expose] public section

/-! Assign degrees to the actual square and sparse relators. The square
has weight two even though the argument of its coefficient is a power
of two. Every sparse label has at least two nonzero binary digits. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open Slope Weights
variable {C : Cut} {L j m : ℕ}

def label (C : Cut) (L j m : ℕ) : Prop :=
  (j = 0 ∧ m = 2) ∨
  (0 < j ∧ m%2=1 ∧ C.a*2^j < C.b*m ∧ C.b*m ≤ C.a*(2^j+1) ∧ ones m ≤ L)

def weight (j m : ℕ) : ℕ := if j=0 then 2 else ones m

theorem at_least_two (h : label C L j m) : 2 ≤ weight j m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hj,hm,h₁,_⟩
  · exact le_rfl
  have ht := C.lo.trans_le (Nat.le_mul_of_pos_right C.a (by positivity : 0 < 2^j))
  have h₂ : 1 < m := by
    by_contra! h
    have := Nat.mul_le_mul_left C.b h
    omega
  rw [weight,ite_eq_right hj.ne',ones_step,hm]
  have := ones_pos (show 0 < m/2 by omega)
  omega

variable {R S : Type} [Ring R] [Ring S] {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem law (C : Cut) (L : ℕ) (x : ℕ → R) :
    Anchors C x L ↔ ∀ i j m, label C L j m → atScale (shiftLetters x i) L j m = 0 := by
  constructor
  · intro h i j m hl
    rcases hl with ⟨rfl,rfl⟩ | ⟨hj,hm,h₁,h₂,hw⟩
    · exact h.square i
    · exact h.sparse _ _ _ hj hm h₁ h₂ hw
  · intro h
    exact ⟨fun i => h i _ _ (.inl ⟨rfl,rfl⟩),
      fun i j m hj hm h₁ h₂ hw => h i j m (.inr ⟨hj,hm,h₁,h₂,hw⟩)⟩

theorem scale_map (f : R →+* S) (x : ℕ → R) (i L j m : ℕ) :
    f (atScale (shiftLetters x i) L j m) = atScale (shiftLetters (f ∘ x) i) L j m := by
  rw [atScale,map_qc]
  rfl

theorem scale_depth (g : Weights W x) (i : ℕ) (h : label C L j m) :
    atScale (shiftLetters x i) L j m ∈ W (weight j m) := by
  have gi := g.shifted i
  rcases h with ⟨rfl,rfl⟩ | ⟨hj,_⟩
  · rw [weight,ite_eq_left rfl,atScale,add_zero,qc_pos _ _ (by positivity),
      ite_eq_right (by rw [bit_mul]; decide),zero_add,resto]
    apply AddSubgroup.sum_mem
    intro r hr
    exact g.mul (gi.aug _ _) (g.anti (ones_pos (Nat.sub_pos_of_lt (mem_range.mp hr)))
      (gi.both _).1)
  · rw [weight,ite_eq_right hj.ne',← times_power_ones L m]
    exact (gi.both _).2 _

theorem longer [CharP R 2] (g : Weights W x) (hn : W (L+1) = ⊥)
    (h : Anchors C x L) {M : ℕ} (hm : L ≤ M) : Anchors C x M := by
  rw [law]
  intro i j m hl
  by_cases hd : label C L j m
  · have hp : 0 < m := by
      rcases hd with ⟨_,rfl⟩ | ⟨_,hw,_⟩ <;> omega
    have he := (g.shifted i).adapt hn hm j hp
    rw [qc_value _ (by positivity),show shiftLetters (shiftLetters x i) (M-L) =
      shiftLetters x (M-L+i) by funext q; simp [shiftLetters,add_assoc]] at he
    exact he.trans ((law C L x).mp h _ _ _ hd)
  have ht : L+1 ≤ weight j m := by
    rcases hl with ⟨hj,h₁⟩ | ⟨hj,h₀,h₁,h₂,_⟩
    · exact False.elim (hd (.inl ⟨hj,h₁⟩))
    rw [weight,ite_eq_right hj.ne']
    exact Nat.lt_of_not_ge (fun hw => hd (.inr ⟨hj,h₀,h₁,h₂,hw⟩))
  have he := g.anti ht (scale_depth g i hl)
  rwa [hn,AddSubgroup.mem_bot] at he

end
end UnitDistance.BinaryTower.Presentation
