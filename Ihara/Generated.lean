module

public import Ihara.Separating
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range

@[expose] public section

/-!
# Separating finite sets in an Artin–Schreier ring

Start with the invariant ring, close under ring operations and take
preimages under D. Any finite set of generators can be enlarged to a
finite set on which a nonidentity action has a unit coordinate difference.
-/

namespace Ihara.Resolution

noncomputable section
set_option autoImplicit false

variable {k Γ R : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [CommRing R]
    (E : Resolution k Γ R)

def Generated : Prop :=
  ∀ S : Subring R, (∀ a, (∀ x, E.act x a = a) → a ∈ S) →
    (∀ a, E.D a ∈ S → a ∈ S) → ∀ a, a ∈ S

def Detects (s : Set R) : Prop :=
  ∀ x, (∀ a ∈ s, ¬ IsUnit (E.act x a - a)) → ∀ a ∈ s, E.act x a = a

def Covered (a : R) : Prop :=
  ∃ s : Set R, s.Finite ∧ E.Detects s ∧ a ∈ s

theorem detects_union {s t : Set R} (hs : E.Detects s) (ht : E.Detects t) :
    E.Detects (s ∪ t) := by
  intro x h a ha
  rcases ha with ha | ha
  · exact hs x (fun u hu => h u (.inl hu)) a ha
  · exact ht x (fun u hu => h u (.inr hu)) a ha

theorem covered_of_fix {s : Set R} (hs : s.Finite) (hd : E.Detects s)
    {a : R} (hf : ∀ x, (∀ z ∈ s, E.act x z = z) → E.act x a = a) :
    E.Covered a := by
  refine ⟨insert a s,hs.insert _,?_,Set.mem_insert _ _⟩
  intro x h
  have hh := hd x (fun z hz => h z (Set.mem_insert_of_mem _ hz))
  rintro z (rfl | hz)
  · exact hf x hh
  · exact hh z hz

theorem covered_of_invariant {a : R} (ha : ∀ x, E.act x a = a) :
    E.Covered a :=
  E.covered_of_fix Set.finite_empty (by intro _ _ _ h; exact h.elim) (fun x _ => ha x)

theorem covered_bin {a b : R} (ha : E.Covered a) (hb : E.Covered b)
    (f : R → R → R) (hf : ∀ x, E.act x (f a b) = f (E.act x a) (E.act x b)) :
    E.Covered (f a b) := by
  obtain ⟨s,hs,hd,h⟩ := ha
  obtain ⟨t,ht,he,h'⟩ := hb
  apply E.covered_of_fix (hs.union ht) (E.detects_union hd he)
  intro x hx
  rw [hf,hx a (.inl h),hx b (.inr h')]

def coveredRing : Subring R where
  carrier := {a | E.Covered a}
  one_mem' := E.covered_of_invariant (fun x => map_one (E.act x))
  zero_mem' := E.covered_of_invariant (fun x => map_zero (E.act x))
  add_mem' ha hb := E.covered_bin ha hb (· + ·) (fun x => map_add (E.act x) _ _)
  mul_mem' ha hb := E.covered_bin ha hb (· * ·) (fun x => map_mul (E.act x) _ _)
  neg_mem' := by
    rintro a ⟨s,hs,hd,h⟩
    apply E.covered_of_fix hs hd
    intro x hx
    rw [map_neg,hx a h]

theorem covered_lift {a : R} (ha : E.Covered (E.D a)) : E.Covered a := by
  obtain ⟨s,hs,hd,h⟩ := ha
  refine ⟨insert a s,hs.insert _,?_,Set.mem_insert _ _⟩
  intro x hx
  have hh := hd x (fun z hz => hx z (Set.mem_insert_of_mem _ hz))
  have he : E.D (E.act x a - a) = 0 := by
    rw [map_sub,E.comm,hh _ h,sub_self]
  obtain ⟨c,hc⟩ := (E.exactness _).mp he
  have hz : c = 0 := by
    by_contra hn
    apply hx a (Set.mem_insert _ _)
    rw [← hc]
    exact (isUnit_iff_ne_zero.mpr hn).map E.scalar
  have hf : E.act x a = a := sub_eq_zero.mp (hc.symm.trans (by rw [hz,map_zero]))
  rintro z (rfl | h')
  · exact hf
  · exact hh z h'

theorem finite_detects (hg : E.Generated) (s : Finset R) :
    ∃ t : Set R, t.Finite ∧ E.Detects t ∧ ∀ z ∈ s, z ∈ t := by
  classical
  have hall : ∀ a, E.Covered a :=
    hg E.coveredRing (fun _ => E.covered_of_invariant) (fun _ => E.covered_lift)
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅,Set.finite_empty,by intro _ _ _ h; exact h.elim,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨t,ht,hd,h⟩ := ih
    obtain ⟨u,hu,he,h'⟩ := hall a
    refine ⟨u ∪ t, hu.union ht, E.detects_union he hd, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hs
    · exact .inl h'
    · exact .inr (h z hs)

def saturated (s : Set R) : Set R :=
  ⋃ a ∈ s, Set.range (fun x => E.act x a)

theorem saturated_mem {s : Set R} {a : R} (ha : a ∈ s) (x : Γ) :
    E.act x a ∈ E.saturated s := Set.mem_iUnion₂.mpr ⟨a,ha,x,rfl⟩

theorem saturated_stable {s : Set R} {a : R} (ha : a ∈ E.saturated s) (x : Γ) :
    E.act x a ∈ E.saturated s := by
  obtain ⟨b,hb,y,rfl⟩ := Set.mem_iUnion₂.mp ha
  rw [← E.mul]
  exact E.saturated_mem hb _

theorem saturated_detects {s : Set R} (hs : E.Detects s) : E.Detects (E.saturated s) := by
  intro x hx z hz
  obtain ⟨a,ha,y,rfl⟩ := Set.mem_iUnion₂.mp hz
  have he (b : R) (hb : b ∈ s) : ¬ IsUnit (E.act (y⁻¹ * x * y) b - b) := by
    intro h
    have hh := h.map (E.act y)
    rw [map_sub,← E.mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,E.mul] at hh
    exact hx _ (E.saturated_mem hb y) hh
  have h := congrArg (E.act y) (hs _ he a ha)
  rwa [← E.mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,E.mul] at h

theorem saturated_finite [CompactSpace Γ] {s : Set R} (hs : s.Finite) :
    (E.saturated s).Finite :=
  hs.biUnion fun a _ => (E.smooth a).range_finite

end
end Ihara.Resolution
