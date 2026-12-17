module

public import UnitDistance.BinaryTower.DirectPolynomial
public import UnitDistance.BinaryTower.CodeWords

@[expose] public section

/-! Translation is literal addition to each five-bit digit. In the
range used in the identities there is no carry between adjacent digits. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (unpack Poly)
open Trace.Raw Trace.Raw.Code

theorem word_ok {w : ℕ} (h : goodWord w = true) : Good w := by
  simp only [goodWord, decide_eq_true_eq] at h
  exact ⟨h.1,h.2.2⟩

theorem repeat_eq (n : ℕ) : 31*((32^n-1)/31)+1 = 32^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem repeat_step (n : ℕ) : (32^(n+1)-1)/31 = 32*((32^n-1)/31)+1 := by
  have hh := repeat_eq n
  rw [pow_succ]
  omega

theorem pop_letters {x n : ℕ} (hx : Good x) (he : len x = n+1) :
    letters x = letters (x/32) ++ [x%32] := by
  unfold letters
  rw [he,(hx.pop he).2,unpack,List.reverse_cons]
  rfl

theorem translate {x h : ℕ} (hx : Good x)
    (hs : ∀ a ∈ letters x, a+h < 32) :
    Good (offset x h) ∧ len (offset x h) = len x ∧
      letters (offset x h) = (letters x).map (fun a => a+h) := by
  generalize he : len x = n
  induction n generalizing x with
  | zero =>
    rw [hx.empty he,show offset 1 h = 1 from by simp [offset,show len 1 = 0 by decide]]
    exact ⟨⟨by decide,by decide⟩,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hu,hl⟩ := hx.pop he
    have ha := pop_letters hx he
    rw [ha] at hs
    have hd : x%32+h < 32 := hs _ (by simp)
    obtain ⟨hb,hj,hc⟩ := ih hu (fun a h => hs a (List.mem_append_left _ h)) hl
    let y := offset (x/32) h
    have hy : offset x h = y*32 + (x%32+h) := by
      unfold y offset
      rw [he,hl,repeat_step,mul_add,mul_one,mul_left_comm h]
      omega
    have h1 : 32^n ≤ y := hj ▸ lower hb
    have h2 : y < 2*32^n := hj ▸ hb.2
    have h3 : 32^(n+1) ≤ offset x h := by rw [pow_succ,hy]; omega
    have h4 : offset x h < 2*32^(n+1) := by rw [pow_succ,hy]; omega
    have hg := len_eq _ _ h3 h4
    have hgood : Good (offset x h) := ⟨lt_of_lt_of_le (by positivity) h3,by rw [hg]; exact h4⟩
    refine ⟨hgood,hg,?_⟩
    rw [pop_letters hgood hg,ha,List.map_append,List.map_singleton,
      show offset x h / 32 = y from by omega,show offset x h % 32 = x%32+h from by omega]
    exact congrArg (fun a => a ++ [x%32+h]) hc

variable {A : Type*} [Ring A]

theorem translate_read (x : ℕ → A) {w h : ℕ} (hw : Good w)
    (hs : ∀ a ∈ letters w, a+h < 32) :
    read x (offset w h) = read (fun a => x (a+h)) w := by
  rw [Code.read,Code.read,(translate hw hs).2.2,List.map_map]
  rfl

theorem evaluate_multiple (x : ℕ → A) {u v h : ℕ} (hu : Good u) (hv : Good v)
    (p : Poly) (hs : ∀ w ∈ p, Good w ∧ ∀ a ∈ letters w, a+h < 32) :
    evaluate x (p.map fun w => joinWord (joinWord u (offset w h)) v) =
      read x u * evaluate (fun a => x (a+h)) p * read x v := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih =>
    obtain ⟨ha,hd⟩ := hs a (by simp)
    have ht := (translate ha hd).1
    have he := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,evaluate,List.sum_cons] at he ⊢
    rw [read_join (hu.join ht).1 hv,read_join hu ht,translate_read x ha hd,
      mul_add,add_mul,he]

end UnitDistance.BinaryTower.DirectCode
