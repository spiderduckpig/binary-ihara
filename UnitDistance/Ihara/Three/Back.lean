module

public import UnitDistance.Ihara.Three.Bianchi
public import UnitDistance.Ihara.Three.WideColumns
public import UnitDistance.Ihara.Three.InitialsForms

@[expose] public section

/-!
# Leading products after folding at seven

At scale k = b + 7t the reversed sequence starts at b and walks one
place backwards at every step. The residue sequence moves six places
forwards. They agree in the associated graded through the entire string
of available letters, including all square and bracket factors.
-/

namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Presentation.Cycling (idx)
open PairInitial
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] [Algebra (ZMod 2) B]
    {F : Flag K B} {x : Fin 8 → B} {b t k n q : ℕ}

private theorem idx_back (hk : k=b+7*t) (hq : q ≤ k) :
    idx 6 (k-q) = idx 6 (b+6*q) := by
  have h (u v : ℕ) : idx 6 (u+7*v) = idx 6 u := by apply Fin.ext; simp [idx]
  rw [← h (k-q) q,← h (b+6*q) t]
  congr 1
  omega

theorem back_letter (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (r : ℕ)
    (hk : k=b+7*t) (hq : q ≤ k) :
    Agree F 1 (back (revOrbit r x) k q) (seq x b q) := by
  have h := revOrbit_sub hf hx r (k-q)
  rw [idx_back hk hq] at h
  refine ⟨?_,hx _,h⟩
  have hm := (F 1).add_mem (hf.anti (by decide : 1 ≤ 2) h) (hx (idx 6 (b+6*q)))
  rwa [sub_add_cancel] at hm

private theorem back_agree (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (r : ℕ)
    (hk : k=b+7*t) (hn : n ≤ k+1) :
    Agree F n (initialP (back (revOrbit r x) k) n) (initialP (seq x b) n) := by
  induction n with
  | zero =>
    rw [initialP,initialP]
    have h : (1:B) ∈ F 0 := by rw [hf.whole]; trivial
    exact ⟨h,h,by rw [sub_self]; exact (F _).zero_mem⟩
  | succ n ih =>
    have h := (back_letter hf hx r hk (show n ≤ k by omega)).mul (ih (by omega)) hf
    rw [Nat.add_comm 1] at h
    rw [initialP,initialP]
    exact h

theorem back_P (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (r : ℕ)
    (hk : k=b+7*t) (hn : n ≤ k+1) :
    initialP (back (revOrbit r x) k) n - initialP (seq x b) n ∈ F (n+1) :=
  (back_agree hf hx r hk hn).diff

theorem back_Q (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (r : ℕ)
    (hk : k=b+7*t) (hq : q ≤ k) :
    target (revOrbit r x) k (k-q) 0 - initialQ (seq x b) (q+1) ∈ F (q+4) := by
  have hc := (back_letter hf hx r hk hq).sq hf
  have hh := (hc.mul (back_agree hf hx r hk (show q+1 ≤ k+1 by omega)) hf).diff
  rw [show 1+1+(q+1)+1=q+4 by omega,show initialP (seq x b) (q+1) = seq x b q * initialP (seq x b) q from rfl,
    ← mul_assoc,← pow_succ] at hh
  rw [target,ite_eq_left rfl,show k-(k-q)=q by omega,initialQ,Nat.add_sub_cancel]
  exact hh

theorem back_Z (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1) (r : ℕ)
    (hk : k=b+7*t) (hq : q+1 ≤ k) :
    target (revOrbit r x) k (k-q) 1 - initialZ (seq x b) (q+1) ∈ F (q+6) := by
  have hz := (back_letter hf hx r hk (show q ≤ k by omega)).z (back_letter hf hx r hk hq) hf
  have hh := (hz.mul (back_agree hf hx r hk (show q+2 ≤ k+1 by omega)) hf).diff
  rw [show 3+(q+2)+1=q+6 by omega] at hh
  rw [target,ite_eq_right (by decide),show k-(k-q)=q by omega,
    show k-q-1=k-(q+1) by omega,initialZ,Nat.add_sub_cancel]
  exact hh

end
end UnitDistance.Ihara.Three.Operators
