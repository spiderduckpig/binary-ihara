module

public import UnitDistance.Ihara.Eight.Rows
public import UnitDistance.Ihara.Ranks.Average

@[expose] public section

/-!
# Delaying one row modulo its predecessors

The coordinates may form an infinite set. A correction is a single
multiplier whose product with the row has the required filtration
order modulo the preceding left submodule.
-/

namespace UnitDistance.Ihara.Eight
open Three Ranks
noncomputable section
set_option autoImplicit false

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]

def Delay (F : Flag K B) (R : Submodule K (ι → B)) (b : ι → B) (d q : ℕ) : Flag K B :=
  fun n => {
    carrier := {z | Admits F R b d q n z}
    zero_mem' := ⟨Submodule.zero_mem _,0,by simp,by simp⟩
    add_mem' := by
      rintro z w ⟨hz,u,hu,hu'⟩ ⟨hw,v,hv,hv'⟩
      refine ⟨Submodule.add_mem _ hz hw,u+v,?_,?_⟩
      · rw [add_sub_add_comm]
        exact Submodule.add_mem _ hu hv
      · rw [add_smul]
        exact Submodule.add_mem _ hu' hv'
    smul_mem' := by
      rintro c z ⟨hz,u,hu,hu'⟩
      refine ⟨Submodule.smul_mem _ c hz,c • u,?_,?_⟩
      · rw [← smul_sub]
        exact Submodule.smul_mem _ c hu
      · rw [smul_assoc]
        exact Submodule.smul_mem _ c hu'
  }

variable {F : Flag K B} {R : Submodule K (ι → B)} {b : ι → B}
    {d q q' n L : ℕ} {z : B}

theorem mem_delay : z ∈ Delay F R b d q n ↔ Admits F R b d q n z := Iff.rfl

theorem delay_valid (hf : Filtered F) : Valid F (Delay F R b d q) := by
  intro n
  refine ⟨fun z hz => ?_,fun _ h => (mem_delay.mp h).1⟩
  exact ⟨hf.anti (Nat.le_succ n) hz,0,by simpa only [zero_sub] using Submodule.neg_mem _ hz,by simp⟩

namespace Increment

theorem mono (hf : Filtered F) {i j : ℕ} (h : i ≤ j) :
    R ⊔ Ranks.W F j ≤ R ⊔ Ranks.W F i := by
  apply sup_le_sup_left
  intro v hv
  exact mem_W.mpr fun a => hf.anti h (mem_W.mp hv a)

theorem act (hf : Filtered F) (hr : RowStable R) {i j : ℕ} {u : B} {v : ι → B}
    (hu : u ∈ F i) (hv : v ∈ R ⊔ Ranks.W F j) :
    u • v ∈ R ⊔ Ranks.W F (i+j) := by
  obtain ⟨r,hr',w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  rw [smul_add]
  exact Submodule.add_mem_sup (hr u r hr') (mem_W.mpr fun a => hf.mul hu (mem_W.mp hw a))

theorem terminal (hf : Filtered F) (hm : F L = ⊥) {n : ℕ} (hn : L ≤ n) :
    R ⊔ Ranks.W F n = R := by
  apply sup_eq_left.mpr
  intro v hv
  have he : v = 0 := funext fun a =>
    (Submodule.mem_bot K).mp ((hf.end_le hm hn).le (mem_W.mp hv a))
  rw [he]
  exact R.zero_mem

end Increment

theorem delay_anti (hf : Filtered F) (h : q ≤ q') :
    Delay F R b d q' ≤ Delay F R b d q := by
  rintro n z ⟨hz,u,hu,hu'⟩
  exact ⟨hz,u,hu,Increment.mono hf (j:=d+n+q'-1) (by omega) hu'⟩

theorem delay_left_all (hf : Filtered F) (hr : RowStable R) :
    Left F (Delay F R b d q) := by
  rintro i j x y hx ⟨hy,u,hu,hu'⟩
  refine ⟨hf.mul hx hy,x*u,?_,?_⟩
  · rw [← mul_sub, Nat.add_assoc]
    exact hf.mul hx hu
  · rw [mul_smul]
    exact Increment.mono hf (j:=i+(d+j+q-1)) (by omega) (Increment.act hf hr hx hu')

theorem delay_left (hf : Filtered F) (hr : RowStable R) (_hd : 0 < d) :
    Left F (Delay F R b d q) :=
  delay_left_all hf hr

/-- At delay L every lift must kill the row modulo its predecessors. -/
theorem mem_delay_terminal (hf : Filtered F) (hm : F L = ⊥) (hd : 0 < d) :
    z ∈ Delay F R b d L n ↔ z ∈ F n ∧ ∃ u : B, u-z ∈ F (n+1) ∧ u • b ∈ R := by
  rw [mem_delay, Admits, Increment.terminal hf hm (show L ≤ d+n+L-1 by omega)]

theorem delay_permanent (hf : Filtered F) (hm : F L = ⊥) (hd : 0 < d) :
    Delay F R b d L ≤ Delay F R b d q := by
  intro n z hz
  obtain ⟨hz',u,hu,hu'⟩ := (mem_delay_terminal hf hm hd).mp hz
  exact ⟨hz',u,hu,Submodule.mem_sup_left hu'⟩

end
end UnitDistance.Ihara.Eight
