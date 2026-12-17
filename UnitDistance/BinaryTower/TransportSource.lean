module

public import UnitDistance.BinaryTower.TransportBreak
public import UnitDistance.BinaryTower.TransportDirect

@[expose] public section

/-! Connect a generated equal-characteristic solution to the
stable comparison after a single tangent coordinate supplies the
Artin–Schreier element. The constants can be given by any embedding
of the specified finite field into the generated field. -/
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

open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates Slope.Coordinates.Place IsLocalRing

section
variable {B E : Type} [Field B] [Fintype B] [Field E] (T : CompleteDVF.{0,0} E)

theorem constant_integral (c : B →+* E) (x : B) : T.valuation (c x) ≤ 1 := by
  by_contra! h
  have hh := pow_lt_pow_right₀ h (Fintype.one_lt_card : 1 < Fintype.card B)
  rw [pow_one,← map_pow,← map_pow,FiniteField.pow_card] at hh
  exact lt_irrefl _ hh

def integral_constants (c : B →+* E) : B →+* T.valuationSubring :=
  { toFun := fun x => ⟨c x,constant_integral T c x⟩
    map_zero' := Subtype.ext (map_zero c)
    map_one' := Subtype.ext (map_one c)
    map_add' := fun x y => Subtype.ext (map_add c x y)
    map_mul' := fun x y => Subtype.ext (map_mul c x y) }

end

variable (k : Type) [Field k] [Fintype k] {E B X : Type} [Field E]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    [Field B] [Fintype B] [CharP B 2]
local notation "P" => Gal(E/Laurent k)

variable (F C D : Type) [Field F] [Field C] [Field D] [Algebra F C] [Algebra C D]
    [Algebra F D] [IsScalarTower F C D]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C]
    [FiniteDimensional F C] [FiniteDimensional F D] [IsGalois F C] [CharZero F]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]
local notation "A" => CompleteDVF.valuationSubring (localCompleteDVF C)


theorem of_pole {d : ℕ} (hd : 2 ≤ d) (hk : Fintype.card k = 2^d)
    (hB : Fintype.card B = (Fintype.card k)^2) (hdeg : Module.finrank F C = 2)
    {Z : Cut} (hz : (Z.a:ℝ)/Z.b < 2) (hc : Limited (E:=E) (laurentBase k) Z)
    (hF : Nat.card (localCompleteDVF F).residueField = Fintype.card k)
    (hC : Nat.card (ResidueField A) = Fintype.card B)
    (h2 : Irreducible (2:(localCompleteDVF F).valuationSubring))
    (c : B →+* E) {Y b : E} (hp : algebraMap (Laurent k) E (s k) * b = 1)
    (hY : Y^(Fintype.card B) + Y = b)
    {u a : X → A} {r : X → D}
    (hunit : ∀ x, IsUnit (u x)) (ha : ∀ x, u x ^86955 = 1 + 2*a x)
    (hr : ∀ x, r x ^2 = algebraMap C D (u x:C)) :
    ∃ T : CompleteDVF.{0,0} E, ∃ α : P → B, (∀ g : P, g Y = Y + c (α g)) ∧
      Relative k T F C D r a (2*d) (integral_constants T c) α ((Z.a:ℝ)/Z.b) := by
  obtain ⟨T,hT,h,ht⟩ := hc
  have hq : Fintype.card B = 2^(2*d) := by rw [hB,hk,← pow_mul,Nat.mul_comm d]
  rw [hq] at hY
  have he : algebraMap (Laurent k) E (s k) * (Y^(2^(2*d)) + Y) = 1 := by rw [hY,hp]
  exact ⟨T,direct k T h F C D hd hk hB hdeg (by positivity) hz ht hF hC h2
    (integral_constants T c) he hunit ha hr⟩

theorem generated_source {d : ℕ} (hd : 2 ≤ d) (hk : Fintype.card k = 2^d)
    (hB : Fintype.card B = (Fintype.card k)^2) (hdeg : Module.finrank F C = 2)
    {Z : Cut} (hz : (Z.a:ℝ)/Z.b < 2) (hc : Limited (E:=E) (laurentBase k) Z)
    (hF : Nat.card (localCompleteDVF F).residueField = Fintype.card k)
    (hC : Nat.card (ResidueField A) = Fintype.card B)
    (h2 : Irreducible (2:(localCompleteDVF F).valuationSubring))
    (c : B →+* E) {R : Type} [Ring R] [CharP R 2] [Finite R] [CharP k 2]
    {x : ℕ → R} {N : ℕ} (w : ground k x N →+* E)
    (hp : algebraMap (Laurent k) E (s k) * w (pole k x N) = 1)
    {Y : E} (hY : Y^(2^(2*d)) + Y = w (pole k x N))
    {u a : X → A} {r : X → D}
    (hunit : ∀ i, IsUnit (u i)) (ha : ∀ i, u i ^86955 = 1 + 2*a i)
    (hr : ∀ i, r i ^2 = algebraMap C D (u i:C)) :
    ∃ T : CompleteDVF.{0,0} E, ∃ α : P → B, (∀ g : P, g Y = Y + c (α g)) ∧
      Relative k T F C D r a (2*d) (integral_constants T c) α ((Z.a:ℝ)/Z.b) := by
  have hq : Fintype.card B = 2^(2*d) := by rw [hB,hk,← pow_mul,Nat.mul_comm d]
  exact of_pole k F C D hd hk hB hdeg hz hc hF hC h2 c hp
    (Y:=Y) (by rw [hq,hY]) hunit ha hr

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
