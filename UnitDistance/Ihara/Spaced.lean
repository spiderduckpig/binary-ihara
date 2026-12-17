module

public import UnitDistance.Ihara.SeriesField

@[expose] public section

/-!
# A valuation basis for the translation extension

If the downstairs values are powers of ν(z)ⁿ, a power of z in each
class modulo n has a different value, even after scaling downstairs.
The proof yields independence, a bound on every term, a reduction
rule and invariance under changes preserving the individual values.
-/
namespace UnitDistance.Ihara.Local
open Finset Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {A E Γ : Type} [Field A] [Field E] [Algebra A E]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation E Γ} {n : ℕ} {z : E}

structure Spaced (A : Type) [Field A] [Algebra A E] (ν : Valuation E Γ)
    (z : E) (n : ℕ) : Prop where
  positive : 0 < n
  large : 1 < ν z
  grid : ∀ x : A, OnGrid ν (ν z ^ n) (algebraMap A E x)

namespace Spaced

def term (z : E) (i : Fin n) (x : A) : E := algebraMap A E x * z ^ i.val

def form (z : E) (n : ℕ) : (Fin n → A) →ₗ[A] E where
  toFun x := ∑ i, term z i (x i)
  map_add' x y := by simp only [term,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [term,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,RingHom.id_apply,
      Algebra.smul_def,mul_sum]

variable (s : Spaced A ν z n)
include s

theorem pos : 0 < ν z := zero_lt_one.trans s.large

theorem ne : z ≠ 0 := ν.ne_zero_iff.mp s.pos.ne'

theorem exponent {i : Fin n} {x : A} (h : x ≠ 0) :
    ∃ m : ℤ, ν (term z i x) = ν z ^ ((i.val : ℤ) + n*m) := by
  obtain ⟨m,hm⟩ := s.grid x ((map_ne_zero_iff _ (algebraMap A E).injective).mpr h)
  refine ⟨m,?_⟩
  rw [term,map_mul,map_pow,hm,zpow_add₀ s.pos.ne',zpow_mul,zpow_natCast,zpow_natCast,mul_comm]

theorem unique {i j : Fin n} {x y : A} (hx : x ≠ 0)
    (h : ν (term z i x) = ν (term z j y)) : i = j := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp [term,s.ne] at h
    exact hx h
  obtain ⟨u,hu⟩ := s.exponent (i:=i) hx
  obtain ⟨v,hv⟩ := s.exponent (i:=j) hy
  rw [hu,hv] at h
  have he := congrArg (fun a : ℤ => a % n) ((zpow_right_strictMono₀ s.large).injective h)
  rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at he
  exact Fin.ext (by omega)

theorem largest (x : Fin n → A) :
    ∃ i : Fin n, ν (form z n x) = ν (term z i (x i)) ∧
      ∀ j, ν (term z j (x j)) ≤ ν (term z i (x i)) := by
  let i₀ : Fin n := ⟨0,s.positive⟩
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image univ (fun j => ν (term z j (x j)))
    ⟨i₀,mem_univ _⟩
  refine ⟨i,?_,fun j => h j (mem_univ _)⟩
  by_cases hx : x i = 0
  · have h0 : ν (term z i (x i)) = 0 := by simp [term,hx]
    exact le_antisymm (ν.map_sum_le h) (h0.trans_le zero_le)
  apply ν.map_sum_eq_of_lt hi
  intro j hj
  obtain ⟨hj,hne⟩ := mem_sdiff.mp hj
  exact (h j hj).lt_of_ne fun he => hne (mem_singleton.mpr (s.unique hx he.symm).symm)

theorem bound (x : Fin n → A) (i : Fin n) : ν (term z i (x i)) ≤ ν (form z n x) := by
  obtain ⟨j,hj,h⟩ := s.largest x
  rw [hj]
  exact h i

theorem injective : Function.Injective (form (A:=A) z n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  have h := s.bound x i
  rw [hx,map_zero] at h
  simpa [term,s.ne] using ν.zero_iff.mp (le_antisymm h zero_le)

theorem small {i : Fin n} {x : A} (hi : i.val ≠ 0) (h : ν (term z i x) ≤ 1) :
    ν (term z i x) < 1 := by
  apply h.lt_of_ne
  intro he
  let j : Fin n := ⟨0,s.positive⟩
  have hh : ν (term z j (1:A)) = ν (term z i x) := by rw [he]; simp [term,j]
  exact hi (congrArg Fin.val (s.unique one_ne_zero hh).symm)

theorem reduce (x : Fin n → A) (h : ν (form z n x) ≤ 1) :
    ∃ a : A, ν (algebraMap A E a) ≤ 1 ∧ ν (form z n x - algebraMap A E a) < 1 := by
  let i : Fin n := ⟨0,s.positive⟩
  have he : term z i (x i) = algebraMap A E (x i) := by simp [term,i]
  refine ⟨x i,he ▸ (s.bound x i).trans h,?_⟩
  change ν (∑ j, term z j (x j) - algebraMap A E (x i)) < 1
  rw [← he,← Finset.sum_erase_eq_sub (mem_univ i)]
  apply ν.map_sum_lt one_ne_zero
  intro j hj
  exact s.small (fun h => (mem_erase.mp hj).1 (Fin.ext h)) ((s.bound x j).trans h)

theorem invariant (x : Fin n → A) (σ : E ≃+* E)
    (ha : ∀ r : A, ν (σ (algebraMap A E r)) = ν (algebraMap A E r))
    (hz : ν (σ z) = ν z) : ν (σ (form z n x)) = ν (form z n x) := by
  have s' : Spaced A (ν.comap σ.toRingHom) z n := by
    refine ⟨s.positive,?_,?_⟩
    · exact s.large.trans_eq hz.symm
    intro r hr
    change ∃ m : ℤ, ν (σ (algebraMap A E r)) = (ν (σ z) ^ n)^m
    rw [ha,hz]
    exact s.grid r hr
  have ht (i : Fin n) :
      (ν.comap σ.toRingHom) (term z i (x i)) = ν (term z i (x i)) := by
    change ν (σ _) = _
    rw [term,map_mul,map_pow,map_mul,map_pow,ha,hz,map_mul,map_pow]
  obtain ⟨i,hi,_⟩ := s.largest x
  obtain ⟨j,hj,_⟩ := s'.largest x
  exact le_antisymm ((hj.trans (ht j)).trans_le (s.bound x j))
    ((hi.trans (ht i).symm).trans_le (s'.bound x i))

end Spaced
end
end UnitDistance.Ihara.Local
