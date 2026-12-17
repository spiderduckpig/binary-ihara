module

public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Three.Back

@[expose] public section

/-!
# Folding the nested products

Only the first v+1 letters can contribute to an initial at position v.
Thus congruence at degree one suffices, also for the iterated brackets.
-/

namespace UnitDistance.Ihara.Eight
open Three Three.Operators Three.PairInitial
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {k m v b t : ℕ} {y z : ℕ → B}

theorem iter_agree (hf : Ranks.Filtered F) (h : ∀ i ≤ v, Agree F 1 (y i) (z i)) (m : ℕ) :
    Agree F (m+2) (iter y v m) (iter z v m) := by
  induction m generalizing v with
  | zero =>
    rw [iter,iter]
    exact (h v le_rfl).sq hf
  | succ m ih =>
    rw [iter,iter,show m+1+2=1+(m+2) by omega]
    exact (h v le_rfl).br (ih (v:=v-1) (fun i hi => h i (by omega))) hf

theorem product_agree (hf : Ranks.Filtered F) (h : ∀ i < v, Agree F 1 (y i) (z i)) :
    Agree F v (initialP y v) (initialP z v) := by
  induction v with
  | zero =>
    rw [initialP,initialP]
    have hu : (1:B) ∈ F 0 := by rw [hf.whole]; trivial
    exact ⟨hu,hu,by rw [sub_self]; exact (F _).zero_mem⟩
  | succ v ih =>
    rw [initialP,initialP,show v+1=1+v by omega]
    exact (h v (by omega)).mul (ih (fun i hi => h i (by omega))) hf

theorem initial_agree (hf : Ranks.Filtered F) (h : ∀ i ≤ v, Agree F 1 (y i) (z i)) (m : ℕ) :
    Agree F (v+m+3) (initial y v m) (initial z v m) := by
  have hp := product_agree hf (v:=v+1) (y:=y) (z:=z) (fun i hi => h i (by omega))
  rw [initial,initial,show v+m+3=m+2+(v+1) by omega]
  exact (iter_agree hf h m).mul hp hf

variable [Algebra (ZMod 2) B] {x : Fin 8 → B}

theorem back_iter (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (r : ℕ) (hk : k=b+7*t) (hv : v ≤ k) (_hm : m ≤ v) :
    iter (back (revOrbit r x) k) v m - iter (seq x b) v m ∈ F (m+3) :=
  (iter_agree hf (v:=v) (fun i hi => back_letter hf hx r hk (hi.trans hv)) m).diff

theorem back_initial (hf : Ranks.Filtered F) (hx : ∀ i, x i ∈ F 1)
    (r : ℕ) (hk : k=b+7*t) (hv : v ≤ k) (_hm : m ≤ v) :
    initial (back (revOrbit r x) k) v m - initial (seq x b) v m ∈ F (v+m+4) :=
  (initial_agree hf (v:=v) (fun i hi => back_letter hf hx r hk (hi.trans hv)) m).diff

end
end UnitDistance.Ihara.Eight
