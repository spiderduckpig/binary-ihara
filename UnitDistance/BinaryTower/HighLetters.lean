module

public import UnitDistance.BinaryTower.Normal

@[expose] public section

/-!
# Replacing high bracket coordinates

Only degrees up to three have to be part of the chosen ordered basis.
The other primitive multipliers can be any lift of a linear combination
of letters in the same degree. The higher errors are unrestricted.
-/

namespace UnitDistance.BinaryTower.Bill.PBW
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {X Y : ℕ → V →ₗ[K] V} {w d : ℕ → ℕ} {S : Finset ℕ}
variable {r : V} {D n : ℕ}

def applyList (X : ℕ → V →ₗ[K] V) : List ℕ → V →ₗ[K] V
  | [] => LinearMap.id
  | i::l => (X i).comp (applyList X l)

theorem applyList_eq (l : List ℕ) (r : V) : applyList X l r = run X r l := by
  induction l <;> simp_all [applyList,run]

theorem lower_left {l : List ℕ} (ha : allowed S l) :
    lower X w S r D n ≤ (lower X w S r (wt w l + D) (l.length + n)).comap (applyList X l) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,⟨hm,hh⟩,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  rw [applyList_eq,← run_append]
  apply Submodule.subset_span
  refine ⟨l++m,⟨?_,?_⟩,rfl⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (ha i) (hm i)
  · rw [List.length_append,show wt w (l++m) = wt w l + wt w m by simp [wt]]
    omega

theorem lower_mono {D' n' : ℕ} (he : D < D' ∨ D = D' ∧ n' ≤ n) :
    lower X w S r D' n' ≤ lower X w S r D n := by
  apply Submodule.span_mono
  rintro _ ⟨l,⟨ha,hm⟩,rfl⟩
  exact ⟨l,⟨ha,by omega⟩,rfl⟩

theorem lower_act {R : V →ₗ[K] V} {e : ℕ} (h : ∀ z, R z ∈ lower X w S z e 2) :
    lower X w S r D (n+1) ≤ (lower X w S r (e+D) (n+1+1)).comap R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨ha,hh⟩,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  exact lower_mono (D' := e+wt w l) (n' := 2+l.length) (by omega) (lower_append ha (h _))

theorem run_mem {l : List ℕ} (h : ∀ i ∈ l, ∀ z, Y i z ∈ lower X w S z (d i) 2) :
    run Y r l ∈ lower X w S r (wt d l) (l.length+1) := by
  induction l with
  | nil =>
    apply Submodule.subset_span
    exact ⟨[],⟨by simp [allowed],.inr ⟨rfl,by simp⟩⟩,rfl⟩
  | cons i l ih =>
    rw [run,wt_cons,List.length_cons]
    exact lower_act (h i (by simp)) (ih (fun k hk => h _ (List.mem_cons_of_mem _ hk)))

theorem run_congr {l : List ℕ} (h : ∀ i ∈ l, Y i = X i) : run Y r l = run X r l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [run,run,h _ (by simp),ih (fun k hk => h _ (List.mem_cons_of_mem _ hk))]

theorem run_filtration {W : ℕ → Submodule K V}
    (hw : ∀ i ∈ S, ∀ k, W k ≤ (W (k + w i)).comap (X i))
    {l : List ℕ} (ha : allowed S l) (hr : r ∈ W D) : run X r l ∈ W (D + wt w l) := by
  induction l with
  | nil => simpa [run,wt]
  | cons i l ih =>
    rw [run,wt_cons,show D + (w i + wt w l) = D + wt w l + w i by omega]
    exact hw i (ha _ (by simp)) _ (ih (fun k hk => ha k (List.mem_cons_of_mem _ hk)))

theorem columns_filtration {J : Finset ℕ} {a : ℕ → ℕ} {b : ℕ → V} {W : ℕ → Submodule K V}
    (hw : ∀ i ∈ S, ∀ k, W k ≤ (W (k + w i)).comap (X i))
    (hb : ∀ i ∈ J, b i ∈ W (a i)) (c : Col J S) :
    columns X b c ∈ W (shift a w c) := by
  unfold columns shift
  rw [← order_weight]
  exact run_filtration hw (order_allowed _ (mem_powerset.mp c.2.property))
    (hb _ c.1.property)

end
end UnitDistance.BinaryTower.Bill.PBW
