module

public import UnitDistance.Ihara.ResidueBasis
public import UnitDistance.Ihara.SeedField

@[expose] public section

/-!
# Simultaneous polynomial evaluation in the seed

Evaluating at two systems of roots gives a subalgebra of the product.
This avoids choosing conjugates or extending a valuation during the
construction of the local embeddings.
-/
namespace UnitDistance.Ihara.Seed
open Residue Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure Table {A : Type} [CommRing A] (x v y e a b c : A) : Prop where
  hy : y^2 + y = B x * v
  he : e^2 + e = v^3 * (B x * (B x + D x*y))
  ha : a^2 + a = v^3 * (B x * 1)
  hb : b^2 + b = v^3 * (B x * x)
  hc : c^2 + c = v^3 * (B x * x^2)

namespace Table
variable {A R M : Type} [CommRing A] [Field R] [Algebra R A]
  {x v y e a b c : A}

theorem range (h : Table x v y e a b c) (S : Subalgebra R A)
    {f : M → A} (hf : Set.range f = S) (hx : x ∈ S) (hu : v ∈ S) :
    ∃ T : Subalgebra R A, Set.range (five f y e a b c) = T ∧
      S ≤ T ∧ y ∈ T ∧ e ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T := by
  have hB : B x ∈ S := S.add_mem (S.pow_mem hx _) hx
  have hD : D x ∈ S := S.add_mem (S.add_mem (S.pow_mem hx _) hx) S.one_mem
  have hy : y^2 + y ∈ S := by rw [h.hy]; exact S.mul_mem hB hu
  have hv := S.pow_mem hu 3
  let T := extend S y hy
  have ht : S ≤ T := base_le _ _ _
  apply range_five S hf _ _ _ _ _ hy
  · rw [h.he]
    exact T.mul_mem (ht hv) (T.mul_mem (ht hB)
      (T.add_mem (ht hB) (T.mul_mem (ht hD) (gen_mem _ _ _))))
  · rw [h.ha]
    exact S.mul_mem hv (S.mul_mem hB S.one_mem)
  · rw [h.hb]
    exact S.mul_mem hv (S.mul_mem hB hx)
  · rw [h.hc]
    exact S.mul_mem hv (S.mul_mem hB (S.pow_mem hx _))

theorem product {L : Type} [CommRing L] {x' v' y' e' a' b' c' : L}
    (h : Table x v y e a b c) (g : Table x' v' y' e' a' b' c') :
    Table (x,x') (v,v') (y,y') (e,e') (a,a') (b,b') (c,c') :=
  ⟨Prod.ext h.hy g.hy,Prod.ext h.he g.he,Prod.ext h.ha g.ha,
    Prod.ext h.hb g.hb,Prod.ext h.hc g.hc⟩

end Table

section Linear
variable {F A M : Type} [Field F] [CommRing A] [Algebra F A]
  [AddCommGroup M] [Module F M]

def row (f : M →ₗ[F] A) (y : A) : Double M →ₗ[F] A where
  toFun := Residue.step f y
  map_add' := by
    intro u v
    simp only [Residue.step,Prod.fst_add,Prod.snd_add,map_add]
    ring
  map_smul' := by
    intro r u
    simp only [Residue.step,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,
      smul_add,smul_mul_assoc]

def rows (f : M →ₗ[F] A) (y e a b c : A) : Block M →ₗ[F] A :=
  row (row (row (row (row f y) e) a) b) c

theorem rows_rank [FiniteDimensional F M] :
    finrank F (Block M) = 32*finrank F M := by
  simp only [Block,Double,Module.finrank_prod]
  ring

end Linear

namespace Roots
variable {K : Type} [Field K] [CharP K 2] {x : K} (u : Roots x)

def y := u.w / D x

theorem recover_w : D x * u.y = u.w := mul_div_cancel₀ _ u.hd

theorem table : Table x (D x)⁻¹ u.y u.ze u.z0 u.z1 u.z2 := by
  have hs {z t : K} (h : AS x z t) :
      z^2+z = (D x)⁻¹^3 * (B x*t) := by
    rw [inv_pow,← h,inv_mul_cancel_left₀ (pow_ne_zero 3 u.hd)]
  refine ⟨?_,?_,hs u.h0,hs u.h1,hs u.h2⟩
  · letI : Algebra k K := ZMod.algebra _ 2
    exact first_eq (r:=⟨x,u.w,u.ze,u.z0,u.z1,u.z2⟩) ⟨u.hd,u.hw,u.he,u.h0,u.h1,u.h2⟩
  · rw [u.recover_w]
    exact hs u.he

end Roots
end
end UnitDistance.Ihara.Seed
