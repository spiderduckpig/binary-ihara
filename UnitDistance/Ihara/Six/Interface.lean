module

public import UnitDistance.Ihara.IndexCurve
public import UnitDistance.Ihara.SeriesPlace
public import UnitDistance.Ihara.Reduction

@[expose] public section

/-!
# A binary seed and its marked places

A chart includes actual Laurent series embeddings for the entire pole
set of a separating parameter. Two disjoint lists specify which of the
places split and which may ramify. The remaining places may be unramified.
-/
namespace UnitDistance.Ihara.Six
open Curve Seed Triangular Series LaurentSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

structure Slot (K : Type) [Field K] where
  R : Type
  [field : Field R]
  [char : CharP R 2]
  [base : Algebra k R]
  [finite : Finite R]
  loc : K →+* R⸨X⸩

attribute [instance] Slot.field Slot.char Slot.base Slot.finite

namespace Slot
variable {K : Type} [Field K] (u : Slot K)

abbrev P : Place K := place u.loc

theorem prime (h : Nat.card u.R = 2) : Nonempty u.P.Rational := by
  let g := algebraMap k u.R
  have hg : Function.Bijective g := by
    apply g.injective.bijective_of_nat_card_le
    rw [h,Nat.card_eq_fintype_card,ZMod.card]
  let e := RingEquiv.ofBijective g hg
  refine ⟨⟨e.symm.toRingHom.comp (PowerSeries.constantCoeff.comp
    (wholeEquiv u.loc).symm.toRingHom),?_⟩⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (wholeEquiv u.loc).surjective x
  change e.symm (PowerSeries.constantCoeff ((wholeEquiv u.loc).symm (wholeEquiv u.loc y))) = 0
  rw [RingEquiv.symm_apply_apply, (small_iff y).mp hx, map_zero]

end Slot

structure Frame (K : Type) [Field K] [Algebra k K] (I : Type) [Finite I]
    (t : K) (d : ℤ) where
  slot : I → Slot K
  separating : Line.Separating t
  poles : ∀ i, (slot i).P.Pole t
  other_chart : ∀ y ∈ overlap t, (∀ i, val (slot i).R ((slot i).loc y) ≤ 1) → y ∈ other t
  euler : Euler ((Place.read fun i => (slot i).P).domRestrict (affine t)) d

structure SeedData (S : Type) (f : S → ℕ) (n : ℕ := 10) (g₀ : ℕ := 5) where
  K : Type
  [field : Field K]
  [char : CharP K 2]
  [base : Algebra k K]
  I : Type
  [finite : Finite I]
  t : K
  frame : Frame K I t g₀
  positive : 0 < n
  split : Fin n ↪ I
  split_card : ∀ i, Nat.card (frame.slot (split i)).R = 2
  wild : S ↪ I
  wild_card : ∀ i, Nat.card (frame.slot (wild i)).R = 2 ^ f i
  disjoint : ∀ i j, split i ≠ wild j

attribute [instance] SeedData.field SeedData.char SeedData.base SeedData.finite

namespace SeedData
variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)

abbrev R (i : s.I) := (s.frame.slot i).R
abbrev loc (i : s.I) := (s.frame.slot i).loc
abbrev P (i : s.I) := (s.frame.slot i).P

def points (i : Fin n) : (s.P (s.split i)).Rational :=
  Classical.choice ((s.frame.slot (s.split i)).prime (s.split_card i))

theorem genus : Witness s.t (g₀+1) n :=
  Place.index_witness s.frame.poles s.frame.other_chart s.frame.euler s.frame.separating
    s.positive s.split s.points (by simp)

theorem index :
    FiniteDimensional k (Place.Space s.P ⧸ (affine s.t).map (Place.read s.P)) ∧
      (finrank k (Place.Space s.P ⧸ (affine s.t).map (Place.read s.P)) : ℤ) = g₀+1 :=
  Place.index_genus s.frame.poles s.frame.other_chart s.frame.euler (s.points ⟨0,s.positive⟩)

theorem approximation : Function.Surjective ((Place.read s.P).domRestrict (overlap s.t)) :=
  (Place.parts s.frame.poles s.frame.other_chart s.index.1).approximation

end SeedData

end
end UnitDistance.Ihara.Six
