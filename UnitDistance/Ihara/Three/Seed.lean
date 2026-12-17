module

public import UnitDistance.Ihara.Six.Elliptic

@[expose] public section

/-!
# One degree-seven place on the binary elliptic curve

The prime x⁷+x+1 splits in y²+y=x³+x. Mark the branch with residue
y=x⁶+x⁵+x²+x as wild. Its translate by one is the only auxiliary slot.
-/
namespace UnitDistance.Ihara.Three
open Six Elliptic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

theorem degreeSeven : Nonempty (SplitPrime 7) := by
  obtain ⟨p,hp,ht⟩ := Six.Closed.exists_point 7 131 3
    [(0,63,1),(0,9,1),(2,97,3),(0,37,5),(2,75,11),(2,121,15)] (by decide +kernel)
  have h := Seed.Certificate.congr ht (Code.carry 102 102 ^^^ 102) 10 40 (by decide +kernel)
  rw [Code.eval_add,Code.eval_carry,← pow_two,Six.Closed.ell_eq] at h
  exact ⟨⟨p,hp,Code.eval p.a 102,h,by decide⟩⟩

variable {d : ℕ} (q : SplitPrime d)

/-- Keep the full chart and select one branch of the split prime for ramification. -/
def mark : SeedData Unit (fun _ => d) 5 0 where
  K := q.data.K
  I := q.data.I
  t := q.data.t
  frame := q.data.frame
  positive := q.data.positive
  split := q.data.split
  split_card := q.data.split_card
  wild := ⟨fun _ => q.data.wild false,fun _ _ _ => Subsingleton.elim _ _⟩
  wild_card := fun _ => q.data.wild_card false
  disjoint := fun i _ => q.data.disjoint i false

theorem auxiliary (i : (mark q).I) :
    (i ∉ Set.range (mark q).wild ∧ i ∉ Set.range (mark q).split) ↔ i = q.data.wild true := by
  constructor
  · intro h
    rcases q.coverage i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (h.2 ⟨j,rfl⟩).elim
    cases j with
    | false => exact (h.1 ⟨(),rfl⟩).elim
    | true => rfl
  · rintro rfl
    constructor
    · rintro ⟨_,h⟩
      exact (by decide : false ≠ true) (q.data.wild.injective h)
    · rintro ⟨j,h⟩
      exact q.data.disjoint j true h

theorem full : ∃ s : SeedData Unit (fun _ => 7) 5 0, ∃ j : s.I,
    Nat.card (s.R j) = 128 ∧
    ∀ i, (i ∉ Set.range s.wild ∧ i ∉ Set.range s.split) ↔ i = j := by
  obtain ⟨p⟩ := degreeSeven
  exact ⟨mark p,p.data.wild true,p.data.wild_card true,auxiliary p⟩

theorem seed : Nonempty (SeedData Unit (fun _ => 7) 5 0) := by
  obtain ⟨s,_⟩ := full
  exact ⟨s⟩

end
end UnitDistance.Ihara.Three
