module

public import UnitDistance.BinaryTower.GaussLower

@[expose] public section

/-! Multiplicativity at the exact rational cutoff. Even in the case of
infinitely many ties, discreteness gives a minimum and we use the first
coefficient attaining it. -/
namespace UnitDistance.BinaryTower.Slope.Depth
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

variable {E : Type*} [Field E] (D : Depth E) (r : ℤ)

def Sharp (m : ℤ) (P : PowerSeries E) : Prop := D.Lower r m P ∧ ¬ D.Lower r (m+1) P

variable {D r} {m n : ℤ} {P Q : PowerSeries E}

theorem Sharp.bound (hp : D.Sharp r m P) (h : D.Lower r n P) : n ≤ m := by
  by_contra! hh
  exact hp.2 (h.weaken (by omega))

theorem Sharp.upper (hp : D.Sharp r m P) (i : ℕ) (h : coeff i P ≠ 0) :
    m ≤ D.v (coeff i P) + r*i := by
  have := hp.1 i h
  omega

theorem Bounded.sharp (hp : D.Bounded r P) (hP : P ≠ 0) : ∃ m, D.Sharp r m P := by
  have he : ∃ i : ℕ, coeff i P ≠ 0 := by
    by_contra! h
    apply hP
    ext n; rw [h,map_zero]
  obtain ⟨i,hi⟩ := he
  have hh : ∃ b : ℤ, ∀ m : ℤ, D.Lower r m P → m ≤ b := by
    refine ⟨D.v (coeff i P)+r*i,fun m h => ?_⟩
    have := h i hi
    omega
  obtain ⟨m,hm,hb⟩ := Int.exists_greatest_of_bdd hh hp
  exact ⟨m,hm,fun hn => by have := hb _ hn; omega⟩

theorem Sharp.first (h : D.Sharp r m P) :
    ∃ i : ℕ, D.At (m-r*i) (coeff i P) ∧
      ∀ k : ℕ, k < i → D.Over (m+1-r*k) (coeff k P) := by
  classical
  have he : ∃ i : ℕ, ¬ D.Over (m+1-r*i) (coeff i P) := not_forall.mp h.2
  refine ⟨Nat.find he,exact_iff.mpr ⟨h.1 _,?_⟩,fun k hk => ?_⟩
  · rw [show m-r*(Nat.find he : ℤ)+1 = m+1-r*(Nat.find he : ℤ) by ring]
    exact Nat.find_spec he
  · exact not_not.mp (Nat.find_min he hk)

theorem Sharp.mul (hp : D.Sharp r m P) (hq : D.Sharp r n Q) : D.Sharp r (m+n) (P*Q) := by
  obtain ⟨i,hi,hip⟩ := hp.first
  obtain ⟨j,hj,hjq⟩ := hq.first
  have ht : D.At (m+n-r*↑(i+j : ℕ)) (coeff (i+j) (P*Q)) := by
    rw [coeff_mul]
    apply at_sum (i:=(i,j)) (mem_antidiagonal.mpr rfl)
    · have he := hi.mul hj
      rwa [weights m n r (show i+j=i+j from rfl)] at he
    rintro ⟨u,v⟩ huv hne
    have he : u+v=i+j := mem_antidiagonal.mp huv
    by_cases hu : u < i
    · have hh := (hip u hu).mul (hq.1 v)
      rw [weights _ _ _ he] at hh
      exact hh.weaken (by omega)
    · have hv : v < j := by
        by_contra! h
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      have hh := (hp.1 u).mul (hjq v hv)
      rw [weights _ _ _ he] at hh
      exact hh.weaken (by omega)
  refine ⟨hp.1.mul hq.1,fun h => (exact_iff.mp ht).2 ?_⟩
  exact (h (i+j)).weaken (by omega)

theorem Sharp.prod {ι : Type*} {s : Finset ι} {f : ι → PowerSeries E} {a : ι → ℤ}
    (h : ∀ i ∈ s, D.Sharp r (a i) (f i)) :
    D.Sharp r (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty]
    refine ⟨D.lower_one r,fun h => (exact_iff.mp D.unit).2 ?_⟩
    simpa using h 0
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Sharp.sub (h : D.Sharp r m P) (g : D.Lower r (m+1) Q) : D.Sharp r m (P-Q) := by
  refine ⟨h.1.sub (g.weaken (by omega)),fun ht => h.2 ?_⟩
  simpa only [sub_add_cancel] using ht.add g

end
end UnitDistance.BinaryTower.Slope.Depth
