module

public import UnitDistance.BinaryTower.GaussProduct

@[expose] public section

/-! The analytic part of the last-break bound. An estimate for the
orbit polynomial and one exact coefficient force equality in each
of the individual factor estimates. -/
namespace UnitDistance.BinaryTower.Slope.Depth
open PowerSeries Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

variable {E ι : Type*} [Field E] [Fintype ι] {D : Depth E}
    {r u : ℤ} {Y : PowerSeries E} {x : ι → E}

def orbit (Y : PowerSeries E) (x : ι → E) :=
  ∏ i, (Y - PowerSeries.C (x i))

def Control (D : Depth E) (r u : ℤ) (Y : PowerSeries E) (x : ι → E) :=
  ∀ m : ℤ, m ≤ 0 → D.Lower r m Y →
    D.Lower r (u+r+(Fintype.card ι : ℤ)*m) (orbit Y x)

theorem Control.integral (hc : D.Control r u Y x) (hp : 0 < u+r)
    (hx : ∀ i, D.Over 0 (x i)) (hy : D.Bounded r Y) : D.Lower r 0 Y := by
  by_cases hz : Y = 0
  · rw [hz]; exact D.lower_zero _ _
  obtain ⟨m,hm⟩ := hy.sharp hz
  by_cases hn : 0 ≤ m
  · exact hm.1.weaken hn
  have hs (i : ι) (_ : i ∈ (univ : Finset ι)) :
      D.Sharp r m (Y - PowerSeries.C (x i)) :=
    hm.sub ((D.lower_C r (hx i)).weaken (by omega))
  have hh := (Sharp.prod hs).bound (hc m (by omega) hm.1)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  omega

variable [DecidableEq ι] (o : ι)

theorem orbit_linear (h : constantCoeff Y = x o) :
    coeff 1 (orbit Y x) = coeff 1 Y * ∏ i ∈ univ.erase o, (x o - x i) := by
  rw [orbit,← mul_prod_erase _ _ (mem_univ o),coeff_one_mul]
  simp [h,map_prod,coeff_C]

theorem orbit_depth (h : constantCoeff Y = x o)
    (he : D.At u (coeff 1 (orbit Y x))) :
    coeff 1 Y ≠ 0 ∧ (∀ i, i ≠ o → x o - x i ≠ 0) ∧
      D.v (coeff 1 Y) + ∑ i ∈ univ.erase o, D.v (x o - x i) = u := by
  rw [orbit_linear o h] at he
  obtain ⟨hy,hp⟩ := mul_ne_zero_iff.mp he.1
  have hi (i : ι) (hne : i ≠ o) : x o - x i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hp) i (mem_erase.mpr ⟨hne,mem_univ _⟩)
  have ht : D.At (∑ i ∈ univ.erase o, D.v (x o - x i))
      (∏ i ∈ univ.erase o, (x o - x i)) :=
    at_prod fun i hei => ⟨hi i (mem_erase.mp hei).1,rfl⟩
  exact ⟨hy,hi,((At.mul (show D.At _ (coeff 1 Y) from ⟨hy,rfl⟩) ht).2).symm.trans he.2⟩

theorem orbit_bound (hc : D.Control r u Y x) (hp : 0 < u+r)
    (hx : ∀ i, D.Over 0 (x i)) (hy : D.Bounded r Y)
    (h : constantCoeff Y = x o) (he : D.At u (coeff 1 (orbit Y x))) :
    ∀ i, i ≠ o → (∑ j ∈ univ.erase o, D.v (x o - x j)) + D.v (x o - x i) ≤ u+r := by
  classical
  obtain ⟨hy₁,hneq,hval⟩ := orbit_depth o h he
  have hl := hc 0 le_rfl (hc.integral hp hx hy)
  rw [mul_zero,add_zero] at hl
  have h₁ (i : ι) : coeff 1 (Y - PowerSeries.C (x i)) = coeff 1 Y := by simp [coeff_C]
  have hf (i : ι) : ∃ m, D.Sharp r m (Y - PowerSeries.C (x i)) := by
    apply (hy.sub (D.bounded_C r (x i))).sharp
    intro hz
    apply hy₁
    rw [← h₁ i,hz,map_zero]
  choose m hm using hf
  have hs := (Sharp.prod (s:=univ) (fun i _ => hm i)).bound hl
  have hu (i : ι) : m i ≤ D.v (coeff 1 Y) + r := by
    have hh := (hm i).upper 1 (by rwa [h₁])
    simpa only [h₁,Nat.cast_one,mul_one] using hh
  have hd (j : ι) (hj : j ∈ univ.erase o) : m j ≤ D.v (x o-x j) := by
    have hh : coeff 0 (Y - PowerSeries.C (x j)) = x o-x j := by
      rw [coeff_zero_eq_constantCoeff_apply,map_sub,h,constantCoeff_C]
    have hh' := (hm j).upper 0 (by rw [hh]; exact hneq j (mem_erase.mp hj).1)
    simpa only [hh,Nat.cast_zero,mul_zero,add_zero] using hh'
  rw [← add_sum_erase _ m (mem_univ o)] at hs
  intro i hi
  have hsum := sum_le_sum hd
  have hsum' : (∑ j ∈ univ.erase o, m j) = ∑ j ∈ univ.erase o, D.v (x o-x j) := by
    have := hu o
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le hd).mp hsum' i
    (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have := hu i
  omega

end
end UnitDistance.BinaryTower.Slope.Depth
