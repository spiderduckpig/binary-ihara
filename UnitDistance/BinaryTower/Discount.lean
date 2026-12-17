module

public import UnitDistance.BinaryTower.Price
public import UnitDistance.BinaryTower.Filtered

@[expose] public section

/-!
# Adding all simultaneous savings

A row with index i and certified depth r pays for the r-th step of
the delay of coordinate i. Distinct (i,r) pairs are charged at most
once, even if the masks for different values of r are unrelated. The
weight of every unused variable cancels by normalization.
-/

namespace UnitDistance.BinaryTower
open Masks Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem Masks.rate_congr (w v : ℕ → ℚ) (n : ℕ) (M : Family) (s : Finset ℕ)
    (h : Fits M s) (hv : ∀ i ∈ s, w i = v i) :
    rate w n M = rate v n M := by
  induction n generalizing M s with
  | zero => rfl
  | succ n ih =>
    match M with
    | [] => rfl
    | [] :: xs => rfl
    | (a::u)::xs =>
      obtain ⟨hh,ht⟩ := fits_split a _ _ h
      have ha : a ∈ s := h (a::u) (by simp) a (by simp)
      have he : ∀ i ∈ s.erase a, w i = v i := fun i hi => hv _ (mem_erase.mp hi).2
      rw [rate,rate]
      split
      · rfl
      · rw [ih _ _ hh he,ih _ _ ht he,hv a ha]

namespace Bill

def weight (w : ℕ → ℕ) (u : Finset ℕ) : ℕ := ∑ j ∈ u, w j
def total (P : Plan) (w : ℕ → ℕ) (s : Finset ℕ) : ℚ := ∏ j ∈ s, (1 + P.t^(w j))

theorem weight_sum (P : Plan) (w : ℕ → ℕ) (s : Finset ℕ) :
    ∑ u ∈ s.powerset, P.t^(weight w u) = total P w s := by
  simp only [total, prod_one_add,weight, Finset.prod_pow_eq_pow_sum]

abbrev Ticket := Σ _ : ℕ, ℕ
def ticket (x : Row) : Ticket := ⟨x.1,x.2.1-1⟩

def valid (P : Plan) (L : List Row) (N : ℕ) (J S : Finset ℕ) (a w : ℕ → ℕ) : Prop :=
  (L.map ticket).Nodup ∧ range N ⊆ S ∧ (∀ i < N, w i = P.degree i) ∧
    ∀ x ∈ L, x.1 ∈ J ∧ a x.1 = x.2.2.1 ∧ 0 < x.2.1 ∧ Fits x.2.2.2 (range N)

def Delays (L : List Row) (S : Finset ℕ) (g : ℕ → Finset ℕ → ℕ) : Prop :=
  ∀ x ∈ L, ∀ u ∈ S.powerset, Hit x.2.2.2 u → x.2.1 ≤ g x.1 u

def tick (P : Plan) (w a : ℕ → ℕ) (u : Finset ℕ) (k : Ticket) :=
  P.t^(a k.1 + weight w u + k.2)

def earns (P : Plan) (w a : ℕ → ℕ) (x : Row) (u : Finset ℕ) :=
  if Hit x.2.2.2 u then tick P w a u (ticket x) else 0

variable {P : Plan}

theorem per_row {N : ℕ} {J S : Finset ℕ} {a w : ℕ → ℕ} {L : List Row}
    (h : valid P L N J S a w) (x : Row) (hx : x ∈ L) :
    P.charge x * total P w S ≤ (1-P.t) * ∑ u ∈ S.powerset, earns P w a x u := by
  obtain ⟨_,hs,hw,ht⟩ := h
  obtain ⟨_,ha,hr,hf⟩ := ht x hx
  let v (i : ℕ) := P.t^(w i)
  have he : rate P.wt 34 x.2.2.2 = rate v 34 x.2.2.2 :=
    rate_congr _ _ _ _ _ hf (fun i hi => by simp [Plan.wt,v,hw _ (mem_range.mp hi)])
  have hf' : Fits x.2.2.2 S := fun m hm i hi => hs (hf m hm i hi)
  have hv : ∀ i, 0 ≤ v i := fun i => pow_nonneg P.pos.le _
  unfold Plan.charge
  rw [he,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (rate_sound v hv 34 _ _ hf')
    (mul_nonneg (sub_nonneg.mpr P.lt.le) (pow_nonneg P.pos.le _))).trans
  apply le_of_eq
  rw [mul_assoc]
  congr 1
  unfold Masks.mass
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  unfold earns tick ticket
  split
  · dsimp only [v]
    rw [prod_pow_eq_pow_sum, ← pow_add, ha]
    unfold weight
    congr 1
    omega
  · simp

theorem per_mask {N : ℕ} {J S : Finset ℕ} {a w : ℕ → ℕ} {L : List Row}
    {g : ℕ → Finset ℕ → ℕ} (h : valid P L N J S a w) (hg : Delays L S g)
    (u : Finset ℕ) (hu : u ∈ S.powerset) :
    (∑ x ∈ L.toFinset, earns P w a x u) ≤
      ∑ i ∈ J, ∑ j ∈ range (g i u), P.t^(a i + weight w u + j) := by
  let T := L.toFinset.filter fun x => Hit x.2.2.2 u
  have hin : Set.InjOn ticket T := by
    have hh := List.inj_on_of_nodup_map h.1
    intro x hx y hy he
    exact hh (List.mem_toFinset.mp (mem_filter.mp hx).1)
      (List.mem_toFinset.mp (mem_filter.mp hy).1) he
  have ht : T.image ticket ⊆ J.sigma (fun i => range (g i u)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hh⟩ := mem_filter.mp hx
    have hl := List.mem_toFinset.mp hm
    obtain ⟨hj,_,hr,_⟩ := h.2.2.2 x hl
    have hgu := hg x hl u hu hh
    exact mem_sigma.mpr ⟨hj,mem_range.mpr (by dsimp [ticket]; omega)⟩
  have he : (∑ i ∈ J, ∑ j ∈ range (g i u), P.t^(a i+weight w u+j)) =
      ∑ k ∈ J.sigma (fun i => range (g i u)), tick P w a u k := by
    rw [sum_sigma]
    rfl
  rw [he]
  unfold earns
  rw [← sum_filter, ← sum_image hin]
  exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => pow_nonneg P.pos.le _

theorem savings {N : ℕ} {J S : Finset ℕ} {a w : ℕ → ℕ} {L : List Row}
    {g : ℕ → Finset ℕ → ℕ} (h : valid P L N J S a w) (hg : Delays L S g) :
    P.saving L * total P w S ≤
      (1-P.t) * ∑ i ∈ J, ∑ u ∈ S.powerset, ∑ j ∈ range (g i u),
        P.t^(a i + weight w u + j) := by
  have he : P.saving L = ∑ x ∈ L.toFinset, P.charge x := by
    rw [List.sum_toFinset P.charge (List.Nodup.of_map _ h.1)]
    clear h hg
    induction L with
    | nil => rfl
    | cons x xs ih => rw [Plan.saving, List.map_cons, List.sum_cons, ih]
  rw [he,sum_mul]
  refine (sum_le_sum (fun x hx => per_row h x (List.mem_toFinset.mp hx))).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr P.lt.le)
  rw [sum_comm (s := J)]
  exact sum_le_sum (per_mask h hg)

end Bill
end
end UnitDistance.BinaryTower
