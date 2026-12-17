module

public import UnitDistance.BinaryTower.TransportCyclic

@[expose] public section

/-! Any lift whose constant action is trivial can be corrected by
a square into inertia. This uses a nontrivial two-group action
on the constants and the cyclicity of the residue action. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField


section
variable {P : Type} [Group P] (U : Subgroup P)

theorem odd_in {x : P} {n k : ℕ} (h : x^(2^k) = 1) (hx : x^(2*n+1) ∈ U) :
    x ∈ U := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,pow_one] at h
    rw [h]
    exact U.one_mem
  | succ k ih =>
    have he : (x^2)^(2^k) = 1 := by rw [← pow_mul,← pow_succ',h]
    have he' : (x^2)^(2*n+1) ∈ U := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact U.pow_mem hx _
    have hh := U.pow_mem (ih he he') n
    rw [pow_succ,pow_mul] at hx
    simpa only [inv_mul_cancel_left] using U.mul_mem (U.inv_mem hh) hx

variable {G L : Type} [Group G] [Group L] [Finite G] [IsCyclic L]
    (j : G →* L) (f : G →* P)

theorem cyclic_square (hp : IsPGroup 2 P) (hj : j.ker ≤ U.comap f)
    (hne : ∃ y, f y ∉ U) {x : G} (hx : f x ∈ U) :
    ∃ u ∈ j.ker, ∃ v : G, x = u*v^2 := by
  let : Finite j.range := Finite.of_surjective j.rangeRestrict j.rangeRestrict_surjective
  obtain ⟨v,hv⟩ := IsCyclic.exists_generator (α:=j.range)
  obtain ⟨a,ha⟩ := v.property
  have hg (y : G) : ∃ m : ℕ, j a ^m = j y := by
    obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr (hv ⟨j y,y,rfl⟩)
    rw [ha]
    exact ⟨m,congrArg Subtype.val hm⟩
  have hk (y : G) (m : ℕ) (h : j a ^m = j y) : y*(a^m)⁻¹ ∈ j.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,h,mul_inv_cancel]
  obtain ⟨m,hm⟩ := hg x
  rcases Nat.even_or_odd m with ⟨n,hn⟩ | ⟨n,hn⟩
  · have he : (a^n)^2 = a^m := by rw [← pow_mul,mul_two,hn]
    exact ⟨_,hk x m hm,a^n,by rw [he,inv_mul_cancel_right]⟩
  exfalso
  have hh : f (x*(a^m)⁻¹) ∈ U := hj (hk x m hm)
  have hm' : f a ^m ∈ U := by
    simpa only [map_mul,map_inv,inv_mul_cancel_left,inv_inv,map_pow]
      using U.inv_mem (U.mul_mem (U.inv_mem hx) hh)
  obtain ⟨k,hk'⟩ := isPGroup_iff_pow_pow_eq_one.mp hp (f a)
  rw [hn] at hm'
  have hA := odd_in U hk' hm'
  obtain ⟨y,hy⟩ := hne
  obtain ⟨l,hl⟩ := hg y
  apply hy
  have hy' : f (y*(a^l)⁻¹) ∈ U := hj (hk y l hl)
  simpa only [map_mul,map_inv,map_pow,inv_mul_cancel_right] using U.mul_mem hy' (U.pow_mem hA l)

end

variable (C M : Type) [Field C] [Field M] [Algebra C M]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional C M] [IsGalois C M]
    {P : Type} [Group P] (f : Gal(M/C) →* P) (U : Subgroup P)

theorem inertia_square (hp : IsPGroup 2 P)
    (hi : ∀ x ∈ localUpperRamificationGroup C M 0, f x ∈ U)
    (hne : ∃ y, f y ∉ U) {x : Gal(M/C)} (hx : f x ∈ U) :
    ∃ u ∈ localUpperRamificationGroup C M 0, ∃ v : Gal(M/C), x = u*v^2 := by
  let B := localCompleteDVF C
  let T := chosenLocalExtensionCompleteDVF C M
  let : Finite B.residueField := by change Finite 𝓀[C]; infer_instance
  let : FiniteDimensional B.residueField T.residueField := residue_fin B T
  let : Finite T.residueField := Module.finite_of_finite B.residueField
  rw [← reduction_ker]
  exact cyclic_square U (reduction C M) f hp (by rw [reduction_ker]; exact hi) hne hx

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
