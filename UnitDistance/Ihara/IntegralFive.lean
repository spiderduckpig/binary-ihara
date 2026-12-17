module

public import UnitDistance.Ihara.IntegralPair
public import UnitDistance.Ihara.BlockReduction

@[expose] public section

/-!
# The affine order of the seed

The integral closure in a chart where x and 1/D are regular is free
in the 32 squarefree monomials of the five original generators.
-/
namespace UnitDistance.Ihara.Chart
open Seed Residue Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 2000
variable {K M : Type} [Field K] [Algebra k K] [CharP K 2]
  {s : Set K} {x v y e a b c : K}

theorem table_integral (h : Table x v y e a b c)
    (hx : x ∈ normalization s) (hv : v ∈ normalization s) :
    y ∈ normalization s ∧ e ∈ normalization s ∧ a ∈ normalization s ∧
    b ∈ normalization s ∧ c ∈ normalization s := by
  let U := normalization s
  have hB : B x ∈ U := U.add_mem (U.pow_mem hx _) hx
  have hD : D x ∈ U := U.add_mem (U.add_mem (U.pow_mem hx _) hx) U.one_mem
  have hy : y ∈ U := as_integral (by rw [h.hy]; exact U.mul_mem hB hv)
  have ht := U.pow_mem hv 3
  exact ⟨hy,
    as_integral (by
      rw [h.he]
      exact U.mul_mem ht (U.mul_mem hB (U.add_mem hB (U.mul_mem hD hy)))),
    as_integral (by rw [h.ha]; exact U.mul_mem ht (U.mul_mem hB U.one_mem)),
    as_integral (by rw [h.hb]; exact U.mul_mem ht (U.mul_mem hB hx)),
    as_integral (by rw [h.hc]; exact U.mul_mem ht (U.mul_mem hB (U.pow_mem hx _)))⟩

theorem step_iff {f : M → K} {P : M → Prop}
    (S : Subalgebra k K) (hf : Set.range f = S) (hs : ∀ x ∈ s, x ∈ S)
    (hy : y^2+y ∈ S) (hi : Function.Injective (Residue.step f y))
    (hint : y ∈ normalization s)
    (ih : ∀ z, f z ∈ normalization s ↔ P z) (z : Residue.Double M) :
    Residue.step f y z ∈ normalization s ↔ both P z := by
  rw [step_integral S hf hs hy hi hint,ih,ih]
  rfl

theorem five_integral (h : Table x v y e a b c) {f : M → K}
    (S : Subalgebra k K) (hf : Set.range f = S) (hs : ∀ x ∈ s, x ∈ S)
    (hx : x ∈ S) (hv : v ∈ S)
    (hi : Function.Injective (five f y e a b c))
    (ix : x ∈ normalization s) (iv : v ∈ normalization s) :
    ∀ z, five f y e a b c z ∈ normalization s ↔
      Residue.all (fun t => f t ∈ normalization s) z := by
  obtain ⟨iy,ie,ia,ib,ic⟩ := table_integral h ix iv
  have hB : B x ∈ S := S.add_mem (S.pow_mem hx _) hx
  have hD : D x ∈ S := S.add_mem (S.add_mem (S.pow_mem hx _) hx) S.one_mem
  have hu := S.pow_mem hv 3
  have hy : y^2+y ∈ S := by rw [h.hy]; exact S.mul_mem hB hv
  let S1 := extend S y hy
  have L1 : S ≤ S1 := base_le _ _ _
  have he : e^2+e ∈ S1 := by
    rw [h.he]
    exact S1.mul_mem (L1 hu) (S1.mul_mem (L1 hB)
      (S1.add_mem (L1 hB) (S1.mul_mem (L1 hD) (gen_mem _ _ _))))
  let S2 := extend S1 e he
  have L2 : S ≤ S2 := L1.trans (base_le _ _ _)
  have ha : a^2+a ∈ S2 := by rw [h.ha]; exact L2 (S.mul_mem hu (S.mul_mem hB S.one_mem))
  let S3 := extend S2 a ha
  have L3 : S ≤ S3 := L2.trans (base_le _ _ _)
  have hb : b^2+b ∈ S3 := by rw [h.hb]; exact L3 (S.mul_mem hu (S.mul_mem hB hx))
  let S4 := extend S3 b hb
  have L4 : S ≤ S4 := L3.trans (base_le _ _ _)
  have hc : c^2+c ∈ S4 := by rw [h.hc]; exact L4 (S.mul_mem hu (S.mul_mem hB (S.pow_mem hx _)))
  have r1 := range_step S hf y hy
  have r2 := range_step S1 r1 e he
  have r3 := range_step S2 r2 a ha
  have r4 := range_step S3 r3 b hb
  unfold five at hi
  have i4 := step_inj hi
  have i3 := step_inj i4
  have i2 := step_inj i3
  have i1 := step_inj i2
  have s1 := step_iff (P:=fun t => f t ∈ normalization s) S hf hs hy i1 iy (fun _ => Iff.rfl)
  have s2 := step_iff S1 r1 (fun z hz => L1 (hs z hz)) he i2 ie s1
  have s3 := step_iff S2 r2 (fun z hz => L2 (hs z hz)) ha i3 ia s2
  have s4 := step_iff S3 r3 (fun z hz => L3 (hs z hz)) hb i4 ib s3
  exact step_iff S4 r4 (fun z hz => L4 (hs z hz)) hc hi ic s4

theorem seed_order (u : Roots x) (h : Transcendental k x)
    (hs : ∀ y ∈ s, y ∈ Seed.rational x)
    (hx : x ∈ normalization s) (hv : (D x)⁻¹ ∈ normalization s)
    (z : Block (Seed.rational x)) :
    u.form z ∈ normalization s ↔ Residue.all (fun b : Seed.rational x => b.val ∈ normalization s) z :=
  by
    have hf : Set.range (algebraMap (Seed.rational x) K) =
        ((Seed.rational x).toSubalgebra : Set K) := by
      ext a
      exact ⟨by rintro ⟨w,rfl⟩; exact w.property,fun h => ⟨⟨a,h⟩,rfl⟩⟩
    exact five_integral u.table _ hf hs (rational_x x)
      ((Seed.rational x).inv_mem (rational_D x)) (u.form_inj h) hx hv z

end
end UnitDistance.Ihara.Chart
