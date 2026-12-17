module

public import UnitDistance.BinaryTower.RelationLabels

@[expose] public section

/-! Write every periodic letter as a conjugate of one of the initial letters.
The last generator is the unramified generator minus one. -/
namespace UnitDistance.BinaryTower.Presentation
open Module Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 385000
noncomputable section
open Slope (Weights Anchors atScale)
open Slope.Weights (shiftLetters)

namespace Cycling
variable {R S : Type} [Ring R] [Ring S] {L H r d : ℕ} {C : Cut}

def idx (d i : ℕ) : Fin (d+2) := ⟨i%(d+1), (Nat.mod_lt _ (Nat.succ_pos _)).trans (Nat.lt_succ_self _)⟩
def clock (x : Fin (d+2) → R) := 1+x (Fin.last (d+1))

def orbit (H : ℕ) (x : Fin (d+2) → R) (i : ℕ) :=
  (clock x ^ (H-1))^(i/(d+1)) * x (idx d i) * clock x ^ (i/(d+1))

theorem initial (x : Fin (d+2) → R) (i : ℕ) (hi : i < (d+1)) :
    orbit H x i = x ⟨i,by omega⟩ := by
  simp [orbit,idx,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

theorem mapped (f : R →+* S) (x : Fin (d+2) → R) :
    f ∘ orbit H x = orbit H (f ∘ x) := by
  funext i
  simp [orbit,clock]

theorem orb_weight [Algebra k R] (x : Fin (d+2) → R) (H : ℕ) :
    Weights (fun n => (level x n).toAddSubgroup) (orbit H x) := by
  have hu : clock x ∈ level x 0 :=
    Submodule.add_mem _ (unit x) ((down x (Nat.zero_le _)) (letter x (Fin.last (d+1))))
  have hpow (n : ℕ) : clock x ^ n ∈ level x 0 := by
    induction n with
    | zero => rw [pow_zero]; exact unit x
    | succ n ih =>
      have he := mul (x:=x) (i:=0) (j:=0) ih hu
      rw [pow_succ]; exact he
  refine ⟨unit x,fun _ _ h => down x h,fun ha hb => mul ha hb,?_⟩
  intro i
  rw [orbit,← pow_mul]
  have he := mul (i:=1) (j:=0) (mul (i:=0) (j:=1) (hpow ((H-1)*(i/(d+1)))) (letter x (idx d i))) (hpow (i/(d+1)))
  exact he

theorem killed [Algebra k R] [CharP R 2] (x : Fin (d+2) → R)
    (hn : level x (L+1) = ⊥) (hl : L < 2^r) : clock x ^ (2^r) = 1 := by
  have ht (n : ℕ) : x (Fin.last (d+1)) ^ n ∈ level x n := by
    induction n with
    | zero => rw [pow_zero]; exact unit x
    | succ n ih => rw [pow_succ]; exact mul (x:=x) (i:=n) (j:=1) ih (letter x (Fin.last (d+1)))
  have hz := down x hl (ht _)
  rw [hn] at hz
  rw [clock,add_pow_char_pow_of_commute 2 r (Commute.one_left _),one_pow,
    show x (Fin.last (d+1)) ^ (2^r) = 0 from hz,add_zero]

variable {x : Fin (d+2) → R} (hh : 0 < H) (hc : clock x ^ H = 1)
include hh hc

theorem undo : clock x * clock x ^ (H-1) = 1 ∧ clock x ^ (H-1) * clock x = 1 := by
  rw [← pow_succ',← pow_succ,Nat.sub_add_cancel hh,hc]
  exact ⟨rfl,rfl⟩

def rotate (hh : 0 < H) (hc : clock x ^ H = 1) : R →+* R where
  toFun a := clock x ^ (H-1)*a*clock x
  map_one' := by rw [mul_one,(undo hh hc).2]
  map_zero' := by simp
  map_add' := by intros; simp only [mul_add,add_mul]
  map_mul' := by
    intro a b
    simp only [mul_assoc]
    rw [← mul_assoc (clock x) (clock x^(H-1)),(undo hh hc).1,one_mul]

theorem turn (i : ℕ) : orbit H x (i+(d+1)) = rotate hh hc (orbit H x i) := by
  change orbit H x (i+(d+1)) = clock x ^ (H-1)*orbit H x i*clock x
  rw [orbit,orbit,Nat.add_div_right _ (Nat.succ_pos d),show idx d (i+(d+1))=idx d i by
    apply Fin.ext; simp [idx],pow_succ' (clock x ^ (H-1)),pow_succ (clock x)]
  simp only [mul_assoc]

theorem shifts (i : ℕ) : clock x * orbit H x (i+(d+1)) = orbit H x i * clock x := by
  rw [turn hh hc]
  change clock x * (clock x ^ (H-1)*orbit H x i*clock x) = _
  rw [← mul_assoc,← mul_assoc,(undo hh hc).1,one_mul]

omit hh in
theorem period (i : ℕ) : orbit H x (i+(d+1)*H) = orbit H x i := by
  have hv : (clock x ^ (H-1))^H = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
  rw [orbit,orbit,Nat.add_mul_div_left _ _ (Nat.succ_pos d),show idx d (i+(d+1)*H)=idx d i by
    apply Fin.ext; simp [idx,Nat.add_mul_mod_self_left],pow_add,pow_add,hv,hc,mul_one,mul_one]

theorem rotate_inj : Function.Injective (rotate hh hc) := by
  intro a b he
  have h (z : R) : clock x * rotate hh hc z * clock x ^ (H-1) = z := by
    change clock x * (clock x ^ (H-1)*z*clock x) * clock x ^ (H-1) = z
    rw [← mul_assoc,← mul_assoc,(undo hh hc).1,one_mul,mul_assoc,(undo hh hc).1,mul_one]
  exact (h a).symm.trans ((congrArg (fun z => clock x*z*clock x^(H-1)) he).trans (h b))

end Cycling

end
end UnitDistance.BinaryTower.Presentation
