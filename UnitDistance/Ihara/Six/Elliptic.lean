module

public import UnitDistance.Ihara.Six.First
public import UnitDistance.Ihara.Six.Masks

@[expose] public section

/-!
# The elliptic seed over a split prime

For y²+y = x³+x take both places over a finite nonrational prime
where the equation splits. All other slots of the chart are rational.
Over x⁴+x³+1 the residue of y can be x³+x² or x³+x²+1.
-/
namespace UnitDistance.Ihara.Elliptic
open Six Seed Series Curve LaurentSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

structure SplitPrime (d : ℕ) where
  p : Point
  degree : p.d = d
  y : p.R
  equation : y^2+y = ell p.a
  nonlinear : 1 < d

abbrev Quartic := SplitPrime 4

theorem quartic : Nonempty Quartic := by
  obtain ⟨p,hp,ht⟩ := Six.Closed.exists_point 4 25 9
    [(0,4,1),(1,10,7),(7,2,1)] (by decide +kernel)
  have h := Certificate.congr ht (Code.carry 12 12 ^^^ 12) 10 6 (by decide +kernel)
  rw [Code.eval_add,Code.eval_carry,← pow_two,Six.Closed.ell_eq] at h
  exact ⟨⟨p,hp,Code.eval p.a 12,h,by decide⟩⟩

abbrev Degree : Bool → ℕ := fun _ => 4
abbrev Five := Option (Bool × Bool)

def five : Fin 5 ≃ Five := Fintype.equivOfCardEq (by simp [Five])

namespace SplitPrime
variable {d : ℕ} (q : SplitPrime d)

def pt : Option Bool → Point
  | none => q.p
  | some b => bitPoint b

def residue : (i : Option Bool) → (q.pt i).R
  | none => q.y
  | some _ => 0

theorem residue_eq (i : Option Bool) :
    (q.residue i)^2+q.residue i = ell (q.pt i).a := by
  cases i with
  | none => exact q.equation
  | some b => exact (bitFiber b).first

theorem distinct : Function.Injective (fun i => (q.pt i).poly) := by
  have hne (b : Bool) : q.p.poly ≠ (bitPoint b).poly := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    rw [q.p.degree,q.degree,(bitPoint b).degree] at hd
    exact q.nonlinear.ne hd.symm
  rintro (_|b) (_|c) h
  · rfl
  · exact (hne c h).elim
  · exact (hne b h.symm).elim
  · exact congrArg some (bit_injective h)

def support : Support (Option Bool) := ⟨q.pt,q.distinct⟩

def lift (i : Option Bool) :
    {w : (q.pt i).R⸨X⸩ // w^2+w = (q.pt i).value (ell indet) ∧ Red w (q.residue i)} :=
  Classical.indefiniteDescription _ (by
    have h := red_ell (q.pt i).reduces
    rw [ell,← map_pow,← map_add] at h
    exact Family.solve h (q.residue_eq i))

abbrev line := q.support.initial

def models : q.line.Models (ell indet)
  | none => (Classical.choice infinity_ram).model (by decide)
  | some i => Family.split (q.lift i).val (q.lift i).property.1 (q.lift i).property.2.bound

abbrev Places := q.line.Above q.models

theorem smooth (i : Option (Option Bool)) (h : i ≠ none) : (q.models i).n = 0 := by
  cases i with
  | none => contradiction
  | some i => rfl

theorem affine : ell indet ∈ Curve.affine q.support.t := by
  have hx := q.support.affine_indet
  exact (normalization _).add_mem ((normalization _).pow_mem hx 3) hx

theorem euler : 2 * (-1 : ℤ) + q.line.correction q.models none = 0 := by
  change 2 * (-1 : ℤ) + (finrank k (Fin 2 → k) : ℤ) = 0
  rw [finrank_pi,Fintype.card_fin]
  norm_num

def chart : Frame cubic.L q.Places (cubic.ι q.support.t) 0 :=
  q.line.rise cubic q.models none q.smooth q.affine q.euler

def encode : Five ⊕ Bool → q.Places
  | .inl none => ⟨none,()⟩
  | .inl (some (b,c)) => ⟨some (some b),c⟩
  | .inr c => ⟨some none,c⟩

def decode : q.Places → Five ⊕ Bool
  | ⟨none,_⟩ => .inl none
  | ⟨some (some b),c⟩ => .inl (some (b,c))
  | ⟨some none,c⟩ => .inr c

def labels : Five ⊕ Bool ≃ q.Places where
  toFun := q.encode
  invFun := q.decode
  left_inv := by rintro ((_ | ⟨b,c⟩)|c) <;> rfl
  right_inv := by
    rintro ⟨i,j⟩
    cases i with
    | none => rfl
    | some i => cases i <;> rfl

def data : SeedData Bool (fun _ => d) 5 0 where
  K := cubic.L
  I := q.Places
  t := cubic.ι q.support.t
  frame := q.chart
  positive := by decide
  split := ⟨fun j => q.labels (.inl (five j)),fun _ _ h =>
    five.injective (Sum.inl.inj (q.labels.injective h))⟩
  split_card := by
    intro j
    change Nat.card (q.chart.slot (q.labels (.inl (five j)))).R = 2
    rcases five j with _|⟨b,c⟩ <;> exact Nat.card_zmod 2
  wild := ⟨fun j => q.labels (.inr j),fun _ _ h => Sum.inr.inj (q.labels.injective h)⟩
  wild_card := fun _ => q.p.size.trans (congrArg (fun d => 2^d) q.degree)
  disjoint := by
    intro i j h
    have he : Sum.inl (five i) = (Sum.inr j : Five ⊕ Bool) := q.labels.injective h
    contradiction

theorem coverage (i : q.data.I) :
    (∃ j, q.data.split j = i) ∨ ∃ j, q.data.wild j = i := by
  obtain ⟨j,rfl⟩ := q.labels.surjective i
  rcases j with j|j
  · obtain ⟨j,rfl⟩ := five.surjective j
    exact .inl ⟨j,rfl⟩
  · exact .inr ⟨j,rfl⟩

end SplitPrime

namespace Quartic
abbrev labels (q : Quartic) := SplitPrime.labels q
abbrev data (q : Quartic) : SeedData Bool Degree 5 0 := SplitPrime.data q
theorem coverage (q : Quartic) (i : q.data.I) :
    (∃ j, q.data.split j = i) ∨ ∃ j, q.data.wild j = i := SplitPrime.coverage q i
end Quartic

theorem full : ∃ s : SeedData Bool (fun _ => 4) 5 0,
    ∀ i, (∃ j, s.split j = i) ∨ ∃ j, s.wild j = i := by
  obtain ⟨q⟩ := quartic
  exact ⟨q.data,q.coverage⟩

theorem seed : Nonempty (SeedData Bool (fun _ => 4) 5 0) := by
  obtain ⟨s,_⟩ := full
  exact ⟨s⟩

theorem curve : Curve.HasCurve 1 5 := by
  obtain ⟨s⟩ := seed
  exact ⟨s.K,s.field,s.base,s.t,s.genus⟩

end
end UnitDistance.Ihara.Elliptic
