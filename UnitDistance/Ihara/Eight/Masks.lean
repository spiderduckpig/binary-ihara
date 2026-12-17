module

public import UnitDistance.Ihara.Eight.Masks.Count
public import UnitDistance.Ihara.Eight.Masks.Directions
public import UnitDistance.Ihara.Eight.Prices.Basic

@[expose] public section

/-!
# PBW lower bounds at each position of the degree-seven sequence

At position v the five frame letters have relative positions 0, 1,
−1, −2, −3 modulo seven. Each predecessor is needed only when the
corresponding side generator has become available.
-/
namespace UnitDistance.Ihara.Eight
open Three Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F U : Flag K B} {T : Delays.Frame F} {x : Fin 8 → B}
    {a b c d e : B} {t : ℚ} {m : ℕ}

namespace Masks

omit [Ring B] in
theorem period (x : Fin 8 → B) (n v : ℕ) : seq x n (v+7) = seq x n v := by
  unfold seq
  apply congrArg x
  apply Fin.ext
  change (n+6*(v+7))%7 = (n+6*v)%7
  omega

theorem translate (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
    (seq x i 6) (seq x i 5) (seq x i 4)) (n v : ℕ) :
    ∃ T : Delays.Frame F, Adapted T (seq x n v) (seq x n (v+1))
      (seq x n (v+6)) (seq x n (v+5)) (seq x n (v+4)) := by
  obtain ⟨T,hh⟩ := h (n+6*v)
  exact ⟨T,by simpa only [seq,Nat.mul_add,Nat.add_assoc,Nat.mul_zero,Nat.add_zero] using hh⟩

theorem second (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
    (seq x i 6) (seq x i 5) (seq x i 4)) (n v : ℕ) :
    ∃ T : Delays.Frame F, Adapted T (seq x n (v+6)) (seq x n v)
      (seq x n (v+6+6)) (seq x n (v+6+5)) (seq x n (v+6+4)) := by
  have h' := translate h n (v+6)
  rwa [show v+6+1 = v+7 by omega,period] at h'

theorem first_degree (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
    (seq x i 6) (seq x i 5) (seq x i 4)) (n v : ℕ) : seq x n v ∈ F 1 := by
  obtain ⟨_,hh⟩ := second h n v
  exact slot_mem hh 0 (by decide)

variable [FiniteDimensional K B]

theorem letter_aux (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (h : Adapted T a b c d e) (hu : Valid F U) (hl : Left F U) (hb : b ∈ U 1) :
    (1 - 1/Prices.h t) * Ranks.hilbert F t m ≤ sz F t m U := by
  have he : (∏ i ∈ ({0,2} : Finset ℕ), (1+t^degree i)) = Prices.h t := by
    norm_num [prod_insert,degree,Prices.h]
  rw [← he]
  refine selected hf hm ht h {0,2} (by simp) hu hl ?_
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact hb
  exact sq hu hl hb

theorem letter (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (h : Adapted T a b c d e) :
    (1 - 1/Prices.h t) * Ranks.hilbert F t m ≤ sz F t m (ideal F 1 b) := by
  have hb : b ∈ F 1 := slot_mem h 0 (by decide)
  exact letter_aux hf hm ht h (valid_ideal hf hb) (left_ideal hf 1 b) (generator hf 1 b)

theorem at_position (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    {z : ℕ → B} (hz : ∀ i, z i ∈ F 1) (hp : ∀ i, z (i+7) = z i) (v : ℕ)
    (h : Adapted T (z v) (z (v+1)) (z (v+6)) (z (v+5)) (z (v+4))) :
    (1 - 1/Prices.H t v) * Ranks.hilbert F t m ≤
      sz F t m (side F z v ⊔ ideal F 1 (z (v+1))) := by
  let U := side F z v ⊔ ideal F 1 (z (v+1))
  have hu : Valid F U := (Recurrence.valid_side hf hz v).sup (valid_ideal hf (hz _))
  have hl : Left F U := fun hx hy =>
    Left.sup (U:=side F z v) (V:=ideal F 1 (z (v+1)))
      (left_side hf z v) (left_ideal hf 1 (z (v+1))) hx hy
  have ha : z v ^ 2 ∈ U 2 := side_generator hf z v 0 (Nat.zero_le _)
  have hb : z (v+1) ∈ U 1 := Submodule.mem_sup_right (generator hf 1 _)
  have hc (hv : 1 ≤ v) : bracket (z v) (z (v+6)^2) ∈ U 3 := by
    rw [show v+6 = v-1+7 by omega,hp]
    exact side_generator hf z v 1 (by omega)
  have hd (hv : 2 ≤ v) : bracket (z v) (bracket (z (v+6)) (z (v+5)^2)) ∈ U 4 := by
    rw [show v+6 = v-1+7 by omega,show v+5 = v-1-1+7 by omega,hp,hp]
    exact side_generator hf z v 2 (by omega)
  have he (hv : 3 ≤ v) :
      bracket (z v) (bracket (z (v+6)) (bracket (z (v+5)) (z (v+4)^2))) ∈ U 5 := by
    rw [show v+6 = v-1+7 by omega,show v+5 = v-1-1+7 by omega,
      show v+4 = v-1-1-1+7 by omega,hp,hp,hp]
    exact side_generator hf z v 3 (by omega)
  have hs (i : ℕ) (hi : i ∈ range (Eight.count v)) : i < 22 :=
    (mem_range.mp hi).trans_le (min_le_right _ _)
  have hdir := directions (v:=v) (a:=z v) (b:=z (v+1)) (c:=z (v+6))
    (d:=z (v+5)) (e:=z (v+4)) hu hl hb ha hc hd he
  exact selected (U:=U) hf hm ht h (range (Eight.count v)) hs hu hl
    (fun i hi => hdir i (mem_range.mp hi))

end Masks

variable [FiniteDimensional K B]
variable (hf : Ranks.Filtered F) (hm : F m = ⊥) (ht : 0 < t)
    (h : ∀ i, ∃ T : Delays.Frame F, Adapted T (seq x i 0) (seq x i 1)
       (seq x i 6) (seq x i 5) (seq x i 4))
include hf hm ht h

theorem single_bound (n v : ℕ) :
    (1 - 1/Prices.h t) * Ranks.hilbert F t m ≤ sz F t m (ideal F 1 (seq x n v)) := by
  obtain ⟨_,hh⟩ := Masks.second h n v
  exact Masks.letter hf hm ht hh

theorem side_bound (n v : ℕ) :
    (1 - 1/Prices.H t v) * Ranks.hilbert F t m ≤
      sz F t m (side F (seq x n) v ⊔ ideal F 1 (seq x n (v+1))) := by
  obtain ⟨_,hh⟩ := Masks.translate h n v
  exact Masks.at_position hf hm ht (Masks.first_degree h n) (Masks.period x n) v hh

theorem mask_bounds (n v : ℕ) :
    (1 - 1/Prices.h t) * Ranks.hilbert F t m ≤ sz F t m (ideal F 1 (seq x n v)) ∧
    (1 - 1/Prices.H t v) * Ranks.hilbert F t m ≤
      sz F t m (side F (seq x n) v ⊔ ideal F 1 (seq x n (v+1))) :=
  ⟨single_bound hf hm ht h n v,side_bound hf hm ht h n v⟩

end
end UnitDistance.Ihara.Eight
