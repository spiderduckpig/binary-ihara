module

public import UnitDistance.Ihara.Genus.Columns
public import UnitDistance.Ihara.Genus.Concrete
public import UnitDistance.Ihara.Pairing.Main

@[expose] public section

/-!
# Sum of the two local lattice deficits over the prime field

The relative dimensions are signed. Only the sum for the two dual
frames is bounded at a single place. After restriction of scalars the
residue degree enters exactly once.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.Tuples _root_.Ihara.Ram _root_.Ihara.Index
open Curve Six Sites LaurentSeries Module
open scoped Classical Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

section
variable {R E G T J : Type} [Field R] [CharP R 2] [Algebra F R] [Finite R] [Field E]
    [Algebra R⸨X⸩ E] [FiniteDimensional R⸨X⸩ E] [IsGalois R⸨X⸩ E]
    [Group G] [MulAction G T] [Fintype T] [Fintype J]
    {r : Gal(E/R⸨X⸩) →* G} (A B : (J → R⸨X⸩) ≃ₗ[R⸨X⸩] space r T)

theorem local_cost {D : ℚ} (hD : TraceBound R⸨X⸩ (order R E) D) (hp : Paired A B) :
    ∃ a b : ℤ,
      Rel ((Pairing.lattice r A).restrictScalars F) ((Pairing.standard R J).restrictScalars F) a ∧
      Rel ((Pairing.lattice r B).restrictScalars F) ((Pairing.standard R J).restrictScalars F) b ∧
      0 ≤ a+b ∧ ((a+b : ℤ) : ℚ) ≤ (Fintype.card J : ℚ) * ((finrank F R : ℚ) * D) := by
  obtain ⟨a,b,ha,hb,hn,hc⟩ := Pairing.paired r A B hD hp
  refine ⟨_,_,ha.restrict F,hb.restrict F,?_,?_⟩
  · rw [← mul_add]
    exact mul_nonneg (by positivity) hn
  · rw [← mul_add,Int.cast_mul,Int.cast_natCast]
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (finrank F R))).trans_eq (by ring)
end

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i)) (C : Cover (places s M) 2)
    {J : Type}

def actual (A : Coordinates C ⊥ J) (i : s.I) : Submodule F (J → (s.R i)⸨X⸩) :=
  (Pairing.lattice (action C i (M i).σ)
    ((A.localBasis i).trans (evaluate C ⊥ i (concrete s M i)))).restrictScalars F

theorem actual_iff (A : Coordinates C ⊥ J) (i : s.I) (z : J → (s.R i)⸨X⸩) :
    z ∈ actual s M C A i ↔ ∀ q,
      (order (s.R i) (M i).E).AtLeast 0 (C.modelValue ⊥ i (concrete s M i) q (A.localBasis i z)) :=
  Iff.rfl

variable [Fintype J] (A : Frames C ⊥ J)

theorem slot_cost (i : s.I) :
    ∃ a b : ℤ,
      Rel (actual s M C A.left i) (ordinary s J i) a ∧
      Rel (actual s M C A.right i) (ordinary s J i) b ∧
      0 ≤ a+b ∧ ((a+b : ℤ) : ℚ) ≤
        (Fintype.card J : ℚ) * ((finrank F (s.R i) : ℚ) * (M i).b) :=
  local_cost (R:=s.R i) (E:=(M i).E) (r:=action C i (M i).σ)
    ((A.left.localBasis i).trans (evaluate C ⊥ i (concrete s M i)))
    ((A.right.localBasis i).trans (evaluate C ⊥ i (concrete s M i)))
    (M i).trace (evaluate_paired C ⊥ i (concrete s M i) (A.paired i))

variable [Fintype s.I]

def cost : ℚ := ∑ i, (finrank F (s.R i) : ℚ) * (M i).b

theorem total_cost :
    ∃ a b : ℤ,
      Rel (Submodule.pi Set.univ (actual s M C A.left)) (LinearMap.ker (baseParts s J)) a ∧
      Rel (Submodule.pi Set.univ (actual s M C A.right)) (LinearMap.ker (baseParts s J)) b ∧
      0 ≤ a+b ∧ ((a+b : ℤ) : ℚ) ≤ (Fintype.card J : ℚ) * cost s M := by
  choose a b ha hb hn hc using slot_cost s M C A
  rw [ker_baseParts]
  refine ⟨_,_,Rel.pi ha, Rel.pi hb,?_,?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => hn i
  · rw [← Finset.sum_add_distrib,Int.cast_sum,cost,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hc i)

end
end UnitDistance.Ihara.Genus
