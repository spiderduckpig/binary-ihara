module

public import UnitDistance.Ihara.Eight.ConjugateSeries
public import UnitDistance.Ihara.Eight.Rows

@[expose] public section

/-!
# Splits remaining in a single-row Taylor identity

The earlier-row space absorbs every derivative above its cut at a
previous position. The coefficient on the other side of a convolution
vanishes above its own cut. Thus both factors in a surviving split
must lie at or below their respective cuts, including the finite
precision allowance.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators Finset
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [Algebra K B]

def upper (D : ℕ → ℕ → ι → B) (i w : ℕ) : ℕ → ι → B :=
  fun u => if w ≤ u then D i u else 0

def isolated (x : ℕ → B) (D : ℕ → ℕ → ι → B) (i w l : ℕ) : ℕ → ι → B :=
  let z := upper D i w
  T x (2^l) z + if l = i then z else 0

variable {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B}
    {S i k j l a n b v w u p : ℕ}

theorem upper_below (D : ℕ → ℕ → ι → B) (i : ℕ) (hu : u < w) : upper D i w u = 0 :=
  ite_eq_right (not_le.mpr hu)

theorem upper_ge (D : ℕ → ℕ → ι → B) (i : ℕ) (hu : w ≤ u) : upper D i w u = D i u :=
  ite_eq_left hu

theorem isolate_stable (K : Type) [Field K] [Algebra K B]
    (D : ℕ → ℕ → ι → B) (S i w : ℕ) : RowStable (earlier K D S i w) :=
  RowStable.iSup fun _ => RowStable.iSup fun _ =>
    RowStable.iSup fun _ => RowStable.iSup fun _ => row_stable _ _

theorem prior_term (hj : j < i ∨ j = i ∧ u < w) (hu : aboveCut S j u) (a : B) :
    a • D j u ∈ earlier K D S i w :=
  Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem u
    (Submodule.mem_iSup_of_mem hj (Submodule.mem_iSup_of_mem hu ⟨a,rfl⟩)))

variable [CharP B 2] (h : Laws F x D S) (hk : k ≤ i)
include h hk

theorem isolate_into {R : Submodule K (ι → B)} (hR : earlier K D S i w ≤ R)
    (hw : w ≤ v)
    (hleft : ∀ u y, u+y = v → ¬ aboveCut S i u → ¬ aboveCut S k y →
      entry x (2^k) u y • D i u ∈ R)
    (hright : ∀ u y, u+y = v → ¬ aboveCut S i u → ¬ aboveCut S k y →
      entry x (2^i) y u • D k y ∈ R) :
    isolated x D i w k v ∈ R := by
  have h₁ : T x (2^k) (D i) v - T x (2^k) (upper D i w) v ∈ R := by
    rw [T_apply,T_apply,← sum_sub_distrib]
    refine Submodule.sum_mem _ (fun u hu => ?_)
    rw [mem_range] at hu
    by_cases hw' : w ≤ u
    · rw [upper_ge _ _ hw',sub_self]
      exact R.zero_mem
    rw [upper_below _ _ (by omega : u < w),smul_zero,sub_zero]
    by_cases hc : aboveCut S k (v-u)
    · rw [h.pole _ _ _ hc,zero_smul]
      exact R.zero_mem
    by_cases hc' : aboveCut S i u
    · exact hR (prior_term (.inr ⟨rfl,by omega⟩) hc' _)
    exact hleft _ _ (by omega) hc' hc
  by_cases he : k = i
  · subst k
    rw [h.idem] at h₁
    have ha := R.neg_mem h₁
    rw [neg_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (module_twice B _)] at ha
    rw [isolated,ite_eq_left rfl,Pi.add_apply,upper_ge _ _ hw]
    exact ha
  have h₂ : T x (2^k) (D i) v ∈ R := by
    rw [h.comm,T_apply]
    refine Submodule.sum_mem _ (fun y hy => ?_)
    rw [mem_range] at hy
    by_cases hc : aboveCut S i (v-y)
    · rw [h.pole _ _ _ hc,zero_smul]
      exact R.zero_mem
    by_cases hc' : aboveCut S k y
    · exact hR (prior_term (.inl (by omega)) hc' _)
    exact hright _ _ (by omega) hc hc'
  rw [isolated,ite_eq_right he,add_zero]
  simpa only [sub_sub_cancel] using R.sub_mem h₂ h₁

theorem isolate_outside (hw : w ≤ v)
    (hpay : ∀ u y, u+y = v → ¬ aboveCut S i u → ¬ aboveCut S k y → False) :
    isolated x D i w k v ∈ earlier K D S i w :=
  isolate_into h hk le_rfl hw
    (fun u y h₁ h₂ h₃ => (hpay u y h₁ h₂ h₃).elim)
    (fun u y h₁ h₂ h₃ => (hpay u y h₁ h₂ h₃).elim)

variable (hb : cut.a*2^i + 2*S < cut.b*b)
include hb

theorem isolate_threshold (hw : w ≤ v) (hv : b + 3*2^k ≤ v) :
    isolated x D i w k v ∈ earlier K D S i w := by
  apply isolate_outside h hk hw
  intro u y he hu hy
  have ht := Nat.mul_le_mul_right (2^k) cut.hi.le
  rw [Nat.mul_comm 3 cut.b, Nat.mul_assoc] at ht
  have hv' := Nat.mul_le_mul_left cut.b hv
  rw [Nat.mul_add,← he,Nat.mul_add] at hv'
  unfold aboveCut at hu hy
  omega

theorem isolate_high (hv : b + 3*2^k ≤ v) :
    isolated x D i (b+2^k) k v ∈ earlier K D S i (b+2^k) :=
  isolate_threshold h hk hb (by omega) hv

end
end UnitDistance.Ihara.Eight
