module

public import UnitDistance.BinaryTower.Depth

@[expose] public section

/-! Coefficientwise lower bounds for the weighted Gauss valuation. -/
namespace UnitDistance.BinaryTower.Slope.Depth
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section

variable {E : Type*} [Field E] (D : Depth E) (r : ℤ)

def Lower (k : ℤ) (P : PowerSeries E) : Prop :=
  ∀ i : ℕ, D.Over (k - r*i) (coeff i P)

def Bounded (P : PowerSeries E) := ∃ k, D.Lower r k P

theorem lower_zero (k : ℤ) : D.Lower r k 0 := by
  intro i; rw [map_zero]; exact D.zero _

theorem lower_C {a : E} {k : ℤ} (h : D.Over k a) : D.Lower r k (PowerSeries.C a) := by
  intro i
  rw [coeff_C]
  split
  · subst i; simpa
  · exact D.zero _

theorem lower_one : D.Lower r 0 1 := by simpa using D.lower_C r D.unit.over

theorem bounded_C (a : E) : D.Bounded r (PowerSeries.C a) :=
  ⟨_,D.lower_C r (D.cover a)⟩

variable {D r} {m n : ℤ} {P Q : PowerSeries E}

theorem Lower.weaken (h : D.Lower r m P) (he : n ≤ m) : D.Lower r n P :=
  fun i => (h i).weaken (by omega)

theorem Lower.add (h : D.Lower r m P) (g : D.Lower r m Q) : D.Lower r m (P+Q) := by
  intro i; rw [map_add]; exact (h i).add (g i)

theorem Lower.sub (h : D.Lower r m P) (g : D.Lower r m Q) : D.Lower r m (P-Q) := by
  intro i; rw [map_sub]; exact (h i).sub (g i)

theorem lower_sum {ι : Type*} {s : Finset ι} {f : ι → PowerSeries E}
    (h : ∀ i ∈ s, D.Lower r m (f i)) : D.Lower r m (∑ i ∈ s, f i) := by
  intro i
  rw [map_sum]
  exact over_sum fun j hj => h j hj i

theorem weights (m n r : ℤ) {i j a : ℕ} (h : i+j=a) :
    m-r*i+(n-r*j) = m+n-r*a := by subst a; push_cast; ring

theorem Lower.mul (h : D.Lower r m P) (g : D.Lower r n Q) : D.Lower r (m+n) (P*Q) := by
  intro i
  rw [coeff_mul]
  apply over_sum
  intro a ha
  have he := (h a.1).mul (g a.2)
  rwa [weights _ _ _ (mem_antidiagonal.mp ha)] at he

theorem Lower.pow (h : D.Lower r m P) (i : ℕ) : D.Lower r (i*m) (P^i) := by
  induction i with
  | zero => simpa using D.lower_one r
  | succ i ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

theorem Bounded.add (h : D.Bounded r P) (g : D.Bounded r Q) : D.Bounded r (P+Q) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨min m n,(hm.weaken (min_le_left _ _)).add (hn.weaken (min_le_right _ _))⟩

theorem Bounded.sub (h : D.Bounded r P) (g : D.Bounded r Q) : D.Bounded r (P-Q) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨min m n,(hm.weaken (min_le_left _ _)).sub (hn.weaken (min_le_right _ _))⟩

theorem Bounded.mul (h : D.Bounded r P) (g : D.Bounded r Q) : D.Bounded r (P*Q) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨m+n,hm.mul hn⟩

theorem Bounded.pow (h : D.Bounded r P) (i : ℕ) : D.Bounded r (P^i) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨_,hm.pow i⟩

theorem lower_pos {k : ℤ} (hr : 0 ≤ r) (h₀ : constantCoeff P = 0)
    (h : ∀ i, 0 < i → D.Over k (coeff i P)) : D.Lower r (k+r) P := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [coeff_zero_eq_constantCoeff_apply,h₀]; exact D.zero _
  have h' : r ≤ r * i := le_mul_of_one_le_right hr (by exact_mod_cast hi)
  exact (h _ hi).weaken (by omega)

end
end UnitDistance.BinaryTower.Slope.Depth
