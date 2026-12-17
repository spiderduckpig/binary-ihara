module

public import UnitDistance.BinaryTower.TransportTower
public import UnitDistance.BinaryTower.DegreeBridge

@[expose] public section

/-! Quotients of equal order that kill inertia have the same
kernel. The proof uses just cyclicity of the residue action. -/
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

open IsLocalRing

section
variable {G H P Q : Type} [Group G] [Group H] [Group P] [Group Q]
    (j : G →* H) {a : G}

theorem power_reflect (p : G →* P) (hp : j.ker ≤ p.ker) {x : G} {m : ℤ}
    (h : j a ^ m = j x) : p a ^ m = p x := by
  have hm : a^m * x⁻¹ ∈ j.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_zpow,map_inv,h,mul_inv_cancel]
  have he := hp hm
  rwa [MonoidHom.mem_ker,map_mul,map_zpow,map_inv,mul_inv_eq_one] at he

theorem order_generator (p : G →* P) (hp : j.ker ≤ p.ker)
    (hs : Function.Surjective p) (ha : ∀ x, ∃ m : ℤ, j a ^m = j x) :
    orderOf (p a) = Nat.card P := by
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro y
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨m,hm⟩ := ha x
  exact ⟨m,power_reflect j p hp hm⟩

theorem cyclic_kernels [IsCyclic H] (p : G →* P) (q : G →* Q)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hp' : j.ker ≤ p.ker) (hq' : j.ker ≤ q.ker)
    (hcard : Nat.card P = Nat.card Q) : p.ker = q.ker := by
  obtain ⟨v,hv⟩ := IsCyclic.exists_generator (α:=j.range)
  obtain ⟨a,ha⟩ := v.property
  have hg (x : G) : ∃ m : ℤ, j a ^m = j x := by
    obtain ⟨m,hm⟩ := hv ⟨j x,x,rfl⟩
    rw [ha]
    exact ⟨m,congrArg Subtype.val hm⟩
  ext x
  obtain ⟨m,hm⟩ := hg x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← power_reflect j p hp' hm,
    ← power_reflect j q hq' hm,← orderOf_dvd_iff_zpow_eq_one,← orderOf_dvd_iff_zpow_eq_one,
    order_generator j p hp' hp hg,order_generator j q hq' hq hg,hcard]

end

variable (F M : Type) [Field F] [Field M] [Algebra F M]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F M] [IsGalois F M]

local notation "B" => localCompleteDVF F
local notation "T" => chosenLocalExtensionCompleteDVF F M
local notation "A" => CompleteDVF.valuationSubring B
local notation "W" => CompleteDVF.valuationSubring T
local notation "γ" => valuationSubringAutOfUniqueExtension
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension F M)
local notation "k" => CompleteDVF.residueField B
local notation "l" => CompleteDVF.residueField T

def reduction : Gal(M/F) →* Gal(l/k) where
  toFun g := { ResidueField.mapEquiv (γ g) with
    commutes' := by
      intro y
      obtain ⟨x,rfl⟩ := (localCompleteDVF F).toDVF.residue_surjective y
      have he : γ g (algebraMap A W x) = algebraMap A W x := Subtype.ext (g.commutes (x:F))
      exact congrArg (residue W) he }
  map_one' := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (chosenLocalExtensionCompleteDVF F M).toDVF.residue_surjective y
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (chosenLocalExtensionCompleteDVF F M).toDVF.residue_surjective y
    rfl

theorem reduction_ker : (reduction F M).ker = localUpperRamificationGroup F M 0 := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    rw [local_upper_zero]
    change g ∈ lowerRamificationGroup
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension F M) 0
    rw [← Nat.cast_zero (R:=ℝ),mem_lowerRamificationGroup_nat_iff]
    intro x
    rw [Nat.zero_add,pow_one]
    change γ g x - x ∈ IsLocalRing.maximalIdeal W
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
    exact DFunLike.congr_fun hg (residue W x)
  intro hg
  apply AlgEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (chosenLocalExtensionCompleteDVF F M).toDVF.residue_surjective y
  exact inertia_residue F M hg x

theorem unramified_kernels {P Q : Type} [Group P] [Group Q]
    (p : Gal(M/F) →* P) (q : Gal(M/F) →* Q)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hp' : localUpperRamificationGroup F M 0 ≤ p.ker)
    (hq' : localUpperRamificationGroup F M 0 ≤ q.ker)
    (hcard : Nat.card P = Nat.card Q) : p.ker = q.ker := by
  let : Finite k := by change Finite 𝓀[F]; infer_instance
  let : FiniteDimensional k l := residue_fin B T
  let : Finite l := Module.finite_of_finite k
  exact cyclic_kernels (reduction F M) p q hp hq (by rw [reduction_ker]; exact hp')
    (by rw [reduction_ker]; exact hq') hcard

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
