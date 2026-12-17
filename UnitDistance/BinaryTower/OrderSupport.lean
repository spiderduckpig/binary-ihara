module

public import UnitDistance.BinaryTower.SeriesDegree

@[expose] public section

/-!
# A word of length n at Taylor order a has weight at most n·a

Fix a common upper bound A on the Taylor orders. Lucas identities use
products with two factors of orders at most A. Induction on the weight
therefore gives the filtration bound ⌈b/A⌉. This works already for
the one-sided series before imposing any of the kept relations.
-/
namespace UnitDistance.BinaryTower.Slope
open Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

def need (A b : ℕ) := (b-1)/A+1

theorem need_mul {A : ℕ} (hA : 0 < A) (b : ℕ) : b ≤ need A b * A := by
  unfold need
  rw [Nat.succ_mul]
  have h := Nat.mod_add_div (b-1) A
  rw [Nat.mul_comm A] at h
  have := Nat.mod_lt (b-1) hA
  omega

theorem need_le {A b m : ℕ} (hA : 0 < A) (hb : 0 < b) (h : b ≤ m*A) :
    need A b ≤ m :=
  (Nat.div_lt_iff_lt_mul hA).mpr (by omega : b-1 < m*A)

theorem need_add {A y z b : ℕ} (hA : 0 < A) (hb : 0 < b) (he : y+z=b) :
    need A b ≤ need A y + need A z := by
  apply need_le hA hb
  rw [Nat.add_mul,← he]
  exact Nat.add_le_add (need_mul hA _) (need_mul hA _)

theorem order_support {A b : ℕ} (hb : A < b) {V : Type*} [AddCommGroup V]
    (q : ℕ → V) (hlow : low b ≤ A → q (low b) = 0)
    (hsame : ∀ i, 2^i ≤ A → ¬ bit (2^i) b → q (2^i) = 0)
    (hjoin : ∀ a c, 0 < a → 0 < c → a ≤ A → c ≤ A → c &&& a = 0 →
      q (a+c) = if bit c b then q a else 0)
    {a : ℕ} (ha : 0 < a) (ha' : a ≤ A) : q a = 0 := by
  have hp (i : ℕ) (hi : 2^i ≤ A) : q (2^i) = 0 := by
    by_cases hu : bit (2^i) b
    · obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
      have hk : k ≤ i := by
        by_contra! ht
        obtain ⟨v,hv⟩ := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show i+1 ≤ k from ht)) m
        rw [show 2^k*m = 2^i*(2*v) by rw [hv,pow_succ,mul_assoc],bit_mul] at hu
        omega
      have hk' := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans hi
      rw [low_mul k (Nat.odd_iff.mp hm)] at hlow
      have h0 := hlow hk'
      by_cases ht : i = k
      · exact ht.symm ▸ h0
      have he := hjoin _ _ (by positivity) (by positivity) hi hk' (clear_distinct (Ne.symm ht))
      have hf := hjoin _ _ (by positivity) (by positivity) hk' hi (clear_distinct ht)
      rw [ite_eq_left ((bit_mul _ _).mpr (Nat.odd_iff.mp hm))] at he
      rw [h0,ite_self,add_comm] at hf
      exact he.symm.trans hf
    exact hsame i hi hu
  let i := a.log2
  have hl : 2^i ≤ a := (Nat.le_log2 ha.ne').mp le_rfl
  have hh : a < 2^(i+1) := Nat.lt_log2_self
  have ht := hp i (hl.trans ha')
  by_cases he : 2^i=a
  · exact he ▸ ht
  let c := a-2^i
  have hc : c < 2^i := by unfold c; rw [pow_succ] at hh; omega
  have hu := hjoin (2^i) c (by positivity) (by unfold c; omega) (by omega) (by omega)
    (clear_smaller hc)
  rw [ht,ite_self,show 2^i+c=a from Nat.add_sub_of_le hl] at hu
  exact hu

variable {R : Type*} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem Weights.support (g : Weights W x) {A : ℕ} (hA : 0 < A) (b : ℕ) :
    ∀ a, 0 < a → a ≤ A → value (series x) a b ∈ W (need A b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a ha ha'
    by_cases hb : A < b
    · have hp : 0 < b := by omega
      let T := W (need A b)
      let f := QuotientAddGroup.mk' T
      have prod (u c : ℕ) (hu : 0 < u) (hw : u ≤ A) (hv : c ≤ A) :
          ∀ i < c, ∀ y z, y+z=b → value (series x) u y * value (series x) (c-i) z ∈ T := by
        intro i hi y z hyz
        by_cases hy : y=0
        · rw [hy,qc_value x hu,qc_zero,zero_mul]
          exact T.zero_mem
        by_cases hz : z=0
        · rw [hz,qc_value x (show 0 < c-i by omega),qc_zero,mul_zero]
          exact T.zero_mem
        exact g.anti (need_add hA hp hyz) (g.mul (ih y (by omega) _ hu hw)
          (ih z (by omega) _ (by omega) (by omega)))
      apply (QuotientAddGroup.eq_zero_iff _).mp
      refine order_support hb (fun i => f (value (series x) i b)) ?_ ?_ ?_ ha ha'
      · intro h
        rw [normalized x hp (by omega),map_zero]
      · intro i hi hn
        have hi' : 0 < 2^i := by positivity
        have h := substitute_self (series x) hi' T (prod _ _ hi' hi hi)
        rw [ite_eq_right hn,sub_zero] at h
        exact (QuotientAddGroup.eq_zero_iff _).mpr h
      · intro u c hu hc hw hv hca
        have h := (QuotientAddGroup.eq_zero_iff _).mpr
          (substitute (series x) hu T (prod _ _ hu hw hv) hca)
        change f (_ - _) = 0 at h
        rw [map_sub,sub_eq_zero] at h
        simpa only [apply_ite f,map_zero] using h
    · have hl : need A b = 1 := by rw [need,Nat.div_eq_of_lt (by omega)]
      rw [hl,qc_value x ha]
      exact g.aug _ _

theorem Weights.finite (g : Weights W x) {L : ℕ} (hn : W (L+1) = ⊥)
    (i b : ℕ) (h : L*2^i < b) : value (series x) (2^i) b = 0 := by
  have hA : 0 < 2^i := by positivity
  have ht : L+1 ≤ need (2^i) b := by
    by_contra! he
    exact h.not_ge ((need_mul hA b).trans (Nat.mul_le_mul_right _ (by omega)))
  have he := g.anti ht (g.support hA b _ hA le_rfl)
  rwa [hn,AddSubgroup.mem_bot] at he

end
end UnitDistance.BinaryTower.Slope
