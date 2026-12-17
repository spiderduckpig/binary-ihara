module

public import UnitDistance.Ihara.Eight.ConjugateCut

@[expose] public section

/-!
# The isolated row modulo its predecessors

The space of predecessors is closed under multiplication from the
left, so the quotient is a left module for the coefficient algebra.
After conjugation all lower bit masks vanish on this quotient. The
chosen mask therefore extracts multiples of just the distinguished
row, through the specified half-open interval.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators Finset MulOpposite PowerSeries
open UnitDistance.BinaryTower.Slope (bit bit_mul)
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S i k l a n b v w : ℕ}

private def overRing (R : Submodule K (ι → B)) (hR : RowStable R) : Submodule B (ι → B) where
  carrier := R
  add_mem' := R.add_mem
  zero_mem' := R.zero_mem
  smul_mem' := hR

private theorem pass_T {V : Type} [AddCommGroup V] [Module B V] (φ : (ι → B) →ₗ[B] V)
    (x : ℕ → B) (z : ℕ → ι → B) (l v : ℕ) :
    φ (T x l z v) = T x l (φ ∘ z) v := by
  simp only [T_apply,map_sum,map_smul,Function.comp_apply]

theorem companion_bit (hk : k ≤ i) (hd : k < i → 2^(k+1) ∣ b)
    (he : k = i → b = 3*2^i) :
    2^k ∣ b + 2^k ∧ (bit (2^k) (b + 2^k) ↔ k ≠ i) := by
  rcases hk.eq_or_lt with h|h
  · rw [h,he h,show 3*2^i + 2^i = 2^i*4 by ring,bit_mul]
    exact ⟨dvd_mul_right _ _,by omega⟩
  obtain ⟨m,rfl⟩ := hd h
  rw [pow_succ,mul_assoc,← Nat.mul_succ,bit_mul]
  exact ⟨dvd_mul_right _ _,by omega⟩

theorem T_mem_prior (K : Type) [Field K] [Algebra K B] (x : ℕ → B)
    (a v : ℕ) {z : ℕ → ι → B} (hz : ∀ u, z u ∈ earlier K D S i w) :
    T x a z v ∈ earlier K D S i w := by
  rw [T_apply]
  exact Submodule.sum_mem _ (fun u _ => isolate_stable _ _ _ _ _ _ _ (hz u))

variable [CharP B 2] (h : Laws F x D S) (hk : k ≤ i)
    (hb : cut.a*2^i + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
include h hk hb hd he

theorem isolate_low (hl : l < k) (v : ℕ) :
    isolated x D i (b+2^k) l v ∈ earlier K D S i (b+2^k) := by
  by_cases hv : v < b + 2^k + 2^l
  · rw [isolated,ite_eq_right ((hl.trans_le hk).ne),add_zero,
      T_before _ (fun _ hu => upper_below D i hu) (companion_bit hk hd he).1 hl hv]
    exact Submodule.zero_mem _
  have hj : 2^l * 2 ≤ 2^k := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hl
  exact isolate_threshold h (hl.trans_le hk).le hb (by omega) (by omega)

theorem isolate (hn : n < 2*2^k) :
    isolated x D i (b+2^k) k (b+2^k+n) -
      unop (coeff n (P x).inv) • D i (b+2^k) ∈ earlier K D S i (b+2^k) := by
  let w := b + 2^k
  let z := upper D i w
  let R := earlier K D S i w
  let φ := (overRing R (isolate_stable K D S i w)).mkQ
  have hφ (y : ι → B) : φ y = 0 ↔ y ∈ R := Submodule.Quotient.mk_eq_zero _
  have hbelow (u : ℕ) (hu : u < w) : (φ ∘ z) u = 0 := by
    rw [Function.comp_apply,show z u = 0 from upper_below _ _ hu,map_zero]
  have hl (l : ℕ) (hlk : l < k) : T x (2^l) (φ ∘ z) = 0 := by
    funext v
    rw [← pass_T]
    apply (hφ _).mpr
    have he' := isolate_low h hk hb hd he hlk v
    rw [isolated,ite_eq_right (hlk.trans_le hk).ne,add_zero] at he'
    exact he'
  obtain ⟨hw,hbit⟩ := companion_bit hk hd he
  have hmain := isolate_series hbelow hw hbit hl hn
  rw [← pass_T] at hmain
  simp only [Function.comp_apply,show z w = D i w from upper_ge _ _ le_rfl] at hmain
  apply (hφ _).mp
  change φ (isolated x D i w k (w+n) - unop (coeff n (P x).inv) • D i w) = 0
  rw [map_sub,sub_eq_zero,map_smul,isolated,Pi.add_apply,map_add]
  by_cases hki : k = i <;> simpa only [hki,ite_true,ite_false,Pi.zero_apply,
    map_zero,Function.comp_apply] using hmain

theorem isolate_kernel (ha : a ≤ k) (hv : b + 3*2^k ≤ v) :
    T x (2^a) (isolated x D i (b+2^k) k) v ∈ earlier K D S i (b+2^k) := by
  rcases ha.eq_or_lt with h'|h'
  · subst a
    by_cases hki : k = i
    · rw [isolated,ite_eq_left hki,map_add,T_idem,Pi.add_apply,module_twice B]
      exact Submodule.zero_mem _
    have hhi := isolate_high h hk hb hv
    rw [isolated,ite_eq_right hki,add_zero] at hhi
    rw [isolated,ite_eq_right hki,add_zero,T_idem]
    exact hhi
  have hl (u : ℕ) : T x (2^a) (upper D i (b+2^k)) u ∈ earlier K D S i (b+2^k) := by
    have hu := isolate_low h hk hb hd he h' u
    rw [isolated,ite_eq_right (h'.trans_le hk).ne,add_zero] at hu
    exact hu
  rw [isolated,map_add,T_comm,Pi.add_apply]
  refine Submodule.add_mem _ (T_mem_prior K x _ _ hl) ?_
  split
  · exact hl _
  rw [map_zero,Pi.zero_apply]
  exact Submodule.zero_mem _

end
end UnitDistance.Ihara.Eight
