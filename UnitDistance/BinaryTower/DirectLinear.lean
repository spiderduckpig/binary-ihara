module

public import UnitDistance.BinaryTower.DirectAxes

@[expose] public section

/-! Run a filtered list of algebra elements on any module. It is enough
to straighten pairs on the coefficient ring at its identity. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Bill.PBW Finset
noncomputable section

variable {K R V : Type} [Field K] [Ring R] [Algebra K R]
variable [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
    [SMulCommClass R K V]
variable {H : ℕ → AddSubgroup R} {S J : Finset ℕ} {w : ℕ → ℕ}
    {y : ℕ → R} {d n : ℕ}

def byLeft (K R V : Type) [Field K] [Ring R] [AddCommGroup V] [Module K V] [Module R V]
    [SMulCommClass R K V] (r : R) : V →ₗ[K] V where
  toFun z := r • z
  map_add' _ _ := smul_add _ _ _
  map_smul' c z := smul_comm r c z

def operations (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module R V]
    [SMulCommClass R K V] (y : ℕ → R) := byLeft K R V ∘ y

def mon (y : ℕ → R) (l : List ℕ) := (l.map y).prod

theorem op_run (K : Type) [Field K] [Module K V] [SMulCommClass R K V]
    (y : ℕ → R) (z : V) (l : List ℕ) :
    run (operations K V y) z l = mon y l • z := by
  induction l with
  | nil => simp [mon,run]
  | cons i l ih =>
    rw [run,ih,show mon y (i::l)=y i*mon y l by simp [mon],mul_smul]
    rfl

theorem op_one (K : Type) [Field K] [Algebra K R] (y : ℕ → R) (l : List ℕ) :
    run (operations K R y) 1 l = mon y l := by
  rw [op_run,smul_eq_mul,mul_one]

theorem move_lower {r : R} (z : V) (h : r ∈ lower (operations K R y) w S 1 d n) :
    r • z ∈ lower (operations K V y) w S z d n := by
  induction h using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨l,hl,rfl⟩ := hr
    apply Submodule.subset_span
    exact ⟨l,hl,by rw [op_run,op_one]⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ hh => rw [smul_assoc]; exact Submodule.smul_mem _ _ hh

theorem move_earlier {r : R} (z : V) (h : r ∈ earlier (operations K R y) w S 1 d n) :
    r • z ∈ earlier (operations K V y) w S z d n := by
  induction h using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s,hs,rfl⟩ := hr
    apply Submodule.subset_span
    exact ⟨s,hs,by dsimp only; rw [op_run,op_one]⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ hh => rw [smul_assoc]; exact Submodule.smul_mem _ _ hh

structure Ladder (K : Type) [Field K] [Algebra K R] (H : ℕ → AddSubgroup R)
    (y : ℕ → R) (w : ℕ → ℕ) (S : Finset ℕ) : Prop where
  member : ∀ i ∈ S, y i ∈ H (w i)
  span : ∀ n r, r ∈ H n → r ∈ earlier (operations K R y) w S 1 n (S.card+1)
  comm : ∀ i ∈ S, ∀ j ∈ S, y i*y j-y j*y i ∈ lower (operations K R y) w S 1 (w i+w j) 2
  square : ∀ i ∈ S, y i*y i ∈ lower (operations K R y) w S 1 (w i+w i) 2
  stop : ∃ D, ∀ l : List ℕ, allowed S l → D ≤ wt w l → mon y l = 0

namespace Ladder
variable (h : Ladder K H y w S)
include h

theorem restricted (V : Type) [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower K R V] [SMulCommClass R K V] :
    Restricted (operations K V y) w S := by
  constructor
  · intro i hi j hj z
    have hm := move_lower z (h.comm _ hi _ hj)
    rw [sub_smul,mul_smul,mul_smul] at hm
    exact hm
  · intro i hi z
    have hm := move_lower z (h.square _ hi)
    rw [mul_smul] at hm
    exact hm
  obtain ⟨D,hd⟩ := h.stop
  exact ⟨D,fun l hl hn z => by rw [op_run,hd _ hl hn,zero_smul]⟩

theorem word (hm : ∀ {i j a b}, a ∈ H i → b ∈ H j → a*b ∈ H (i+j))
    (hu : (1:R) ∈ H 0) (l : List ℕ) (hl : allowed S l) : mon y l ∈ H (wt w l) := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    rw [mon,List.map_cons,List.prod_cons,wt_cons]
    exact hm (h.member _ (hl _ (by simp))) (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))

end Ladder
end

end UnitDistance.BinaryTower.DirectGrowth
