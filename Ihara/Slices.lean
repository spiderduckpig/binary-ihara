module

public import Ihara.Mixed

@[expose] public section

/-!
# Lower bound for the mixed space

Restrict the degree in the first variable. On each layer the scalar
interpolation tests realize an arbitrary tuple of functions in the
corresponding degree of the second variable.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable (k P G : Type*) [Field k] [Group P] [Group G]

def column (i : ℕ) : Submodule k (P → G → k) where
  carrier := {v | ∀ y, (fun x => v x y) ∈ low k P i}
  zero_mem' _ := (low k P i).zero_mem
  add_mem' hv hw y := (low k P i).add_mem (hv y) (hw y)
  smul_mem' c _ hv y := (low k P i).smul_mem c (hv y)

theorem column_mono : Monotone (column k P G) :=
  fun _ _ h _ hv y => level_mono (shift k P) h (hv y)

theorem pure_column (i : ℕ) (a : P → k) (b : G → k) (ha : a ∈ low k P i) :
    pureRow a b ∈ column k P G i := by
  intro y
  have he : (fun x => pureRow a b x y) = b y • a := by
    funext x
    exact mul_comm _ _
  rw [he]
  exact (low k P i).smul_mem _ ha

def sliceMap {ι : Type*} (a : ι → List P) : (P → G → k) →ₗ[k] (ι → G → k) where
  toFun v j y := probe k P (a j) (fun x => v x y)
  map_add' v w := by
    funext j y
    exact map_add (probe k P (a j)) (fun x => v x y) (fun x => w x y)
  map_smul' c v := by
    funext j y
    exact map_smul (probe k P (a j)) c (fun x => v x y)

theorem slice_pure {ι : Type*} (a : ι → List P) (u : P → k) (v : G → k)
    (j : ι) (y : G) :
    sliceMap k P G a (pureRow u v) j y = v y * probe k P (a j) u := by
  have h : (fun x => pureRow u v x y) = v y • u := by
    funext x
    exact mul_comm _ _
  change probe k P (a j) (fun x => pureRow u v x y) = _
  rw [h, map_smul, smul_eq_mul]

theorem slice_zero {ι : Type*} {a : ι → List P} {i : ℕ} (ha : ∀ j, (a j).length = i) :
    column k P G i ≤ (sliceMap k P G a).ker := by
  intro v hv
  apply LinearMap.mem_ker.mpr
  funext j y
  exact congrFun ((hv y) (a j) (ha j)) 1

variable [Fintype P] [Fintype G]

theorem normalized_tests (i : ℕ) (hi : 1 ≤ i) :
    ∃ (a : Fin (jump k P i) → List P) (u : Fin (jump k P i) → P → k),
      (∀ j, (a j).length = i) ∧
      (∀ j, u j ∈ low k P (i+1)) ∧ (∀ j, u j 1 = 0) ∧
      ∀ j r, probe k P (a j) (u r) = if r = j then 1 else 0 := by
  obtain ⟨a, ha, _, h⟩ := probe_family k P i
  choose w hw he using fun r : Fin (jump k P i) =>
    h (fun j => if r = j then 1 else 0)
  refine ⟨a, fun j => w j - (fun _ => w j 1), ha,
    fun j => (low k P (i+1)).sub_mem (hw j) (const_low k P _ (by omega)), ?_, ?_⟩
  · intro j
    exact sub_self _
  · intro j r
    have hz : probe k P (a j) (fun _ => w r 1) = 0 :=
      congrFun ((const_low k P (w r 1) hi) (a j) (ha j)) 1
    rw [map_sub, hz, sub_zero, he]

theorem mixed_step (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    jump k P i * dim k G (n+1-i) +
        finrank k ↥(mixed k P G n ⊓ column k P G i) ≤
      finrank k ↥(mixed k P G n ⊓ column k P G (i+1)) := by
  obtain ⟨a,u,ha,hu,h0,hp⟩ := normalized_tests k P i hi
  let F := sliceMap k P G a
  let U := mixed k P G n ⊓ column k P G (i+1)
  have hker : mixed k P G n ⊓ column k P G i ≤ U ⊓ F.ker := by
    intro v hv
    exact ⟨⟨hv.1, column_mono k P G (Nat.le_succ i) hv.2⟩,
      slice_zero k P G ha hv.2⟩
  have him : copies (jump k P i) (low k G (n+1-i)) ≤ U.map F := by
    intro b hb
    have hv (r : Fin (jump k P i)) : pureRow (u r) (b r) ∈ U := by
      have h := mem_copies.mp hb r
      rw [show n+1-i = n-i+1 by omega] at h
      exact ⟨plain_mem (r := i) (s := n-i) (by omega) (hu r) (h0 r) h,
        pure_column k P G _ _ _ (hu r)⟩
    refine ⟨∑ r, pureRow (u r) (b r), U.sum_mem fun r _ => hv r, ?_⟩
    rw [map_sum]
    funext j y
    simp only [F, Finset.sum_apply, slice_pure, hp, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  have h := Nat.add_le_add (Submodule.finrank_mono him) (Submodule.finrank_mono hker)
  rw [rank_copies, rank_restrict U F] at h
  exact h

theorem mixed_lower (n : ℕ) :
    ∑ i ∈ range n, jump k P (i+1) * dim k G (n-i) ≤ finrank k (mixed k P G n) := by
  have h (m : ℕ) (hm : m ≤ n) :
      ∑ i ∈ range m, jump k P (i+1) * dim k G (n-i) ≤
        finrank k ↥(mixed k P G n ⊓ column k P G (m+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := mixed_step k P G n (m+1) (by omega) hm
      rw [Nat.succ_sub_succ_eq_sub] at hstep
      rw [sum_range_succ, add_comm]
      exact (Nat.add_le_add_left (ih (by omega)) _).trans hstep
  exact (h n le_rfl).trans (Submodule.finrank_mono inf_le_left)

end
end Ihara
