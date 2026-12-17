module

public import UnitDistance.BinaryTower.CutRing

@[expose] public section

/-! A root modulo twice the precision is close to exactly one label
when each product of the other differences is nonzero at the lower
precision. No assumption on the number of labels is needed. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial

variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]

def off (x : I → R) (i : I) : R := ∏ j ∈ univ.erase i, (x i - x j)

def labelPoly (x : I → R) : R[X] := ∏ i, (X - C (x i))

theorem off_map {S : Type} [CommRing S] (f : R →+* S) (x : I → R) (i : I) :
    f (off x i) = off (f ∘ x) i := by simp [off,map_prod]

omit [DecidableEq I] in
theorem label_map {S : Type} [CommRing S] (f : R →+* S) (x : I → R) :
    (labelPoly x).map f = labelPoly (f ∘ x) := by
  simp [labelPoly,Polynomial.map_prod]

theorem labels_injective {x : I → R} (hs : ∀ i, off x i ≠ 0) :
    Function.Injective x := by
  intro i j he
  by_contra h
  apply hs i
  exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩) (sub_eq_zero.mpr he)

variable [IsDomain R] [IsDiscreteValuationRing R] {m : ℕ} {x : I → R}

theorem nearest [Nonempty I] (hs : ∀ i, off (red m ∘ x) i ≠ 0) (y : R)
    (hy : red (m+m) (∏ j, (y-x j)) = 0) :
    ∃ i, red m y = red m (x i) := by
  obtain ⟨i,hi,hmax⟩ := univ.exists_max_image (fun j => addVal R (y-x j)) univ_nonempty
  have hd : (∏ j ∈ univ.erase i, (y-x j)) ∣ off x i := by
    apply prod_dvd_prod_of_dvd
    intro j _
    have he := addVal_le_iff_dvd.mp (hmax j (mem_univ _))
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (dvd_refl (y-x j)) he
  have hne : red m (∏ j ∈ univ.erase i, (y-x j)) ≠ 0 := by
    intro h
    apply hs i
    rw [← off_map]
    exact red_dvd hd h
  rw [← mul_prod_erase _ _ hi] at hy
  refine ⟨i,sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact red_factor hy hne

variable {p : R[X]}

theorem root_label [Nonempty I] (hs : ∀ i, off (red m ∘ x) i ≠ 0)
    (hp : p.map (red (m+m)) = labelPoly (red (m+m) ∘ x)) {y : R} (hy : p.IsRoot y) :
    ∃ i, red m y = red m (x i) := by
  apply nearest hs
  have hh := congrArg (eval (red (m+m) y)) hp
  rw [eval_map,eval₂_at_apply,show eval y p = 0 from hy,map_zero] at hh
  simpa [labelPoly,eval_prod,map_prod] using hh.symm

theorem root_unique (hs : ∀ i, off (red m ∘ x) i ≠ 0)
    (hp : p.map (red m) = labelPoly (red m ∘ x))
    {y z : R} (hy : p.IsRoot y) (hz : p.IsRoot z)
    {i : I} (hy' : red m y = red m (x i)) (hz' : red m z = red m (x i)) : y = z := by
  by_contra hne
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hy
  have hqz : q.eval z = 0 := by
    have hh : eval z p = 0 := hz
    rw [hq,eval_mul,eval_sub,eval_X,eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have hh : q.map (red m) = ∏ j ∈ univ.erase i, (X-C (red m (x j))) := by
    apply (monic_X_sub_C (red m (x i))).isRegular.1
    rw [hq,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hy'] at hp
    exact hp.trans (mul_prod_erase _ (fun j => X-C (red m (x j))) (mem_univ i)).symm
  have he := congrArg (eval (red m z)) hh
  rw [eval_map,eval₂_at_apply,hqz,map_zero,hz'] at he
  exact hs i (by simpa [off,eval_prod] using he.symm)

end
end UnitDistance.BinaryTower.Ramification.Compare
