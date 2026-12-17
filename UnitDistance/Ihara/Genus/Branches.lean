module

public import UnitDistance.Ihara.Genus.Values
public import UnitDistance.Ihara.Genus.Affine
public import Ihara.ModelTests

@[expose] public section

/-!
# Actual places above the poles of the parameter

Choose one representative per local orbit on the embeddings. Its
stabilizer gives the branch field. At a split pole every embedding
supplies a separate rational branch.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.Ram _root_.Ihara.asClosure _root_.Ihara.Tuples
open Curve Six Sites LaurentSeries
open scoped Classical Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

section
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [CharP k 2]
    (w : OrderFn E) (T : IntermediateField k E) (loc : L →+* T)

def makePlace : Place L where
  L := T
  base := by
    let _ : CharP T 2 := charP_of_injective_algebraMap (algebraMap k T).injective 2
    exact ZMod.algebra _ 2
  Γ := (valuationRing w).ValueGroup
  ν := (valuationRing w).valuation.comap T.val.toRingHom
  loc := loc

theorem makePlace_iff (x : T) :
    (makePlace w T loc).ν x ≤ 1 ↔ w.AtLeast 0 x.val := valuation_iff w _

theorem makePole {t : L} (h : ¬ w.AtLeast 0 (loc t).val) :
    (makePlace w T loc).Pole t :=
  pole_of_order _ w T.val.toRingHom (makePlace_iff w T loc) h
end

section
variable {R E K L : Type} [Field R] [CharP R 2] [Field E] [Field K] [Field L]
    [Algebra R⸨X⸩ E] [FiniteDimensional R⸨X⸩ E] [IsGalois R⸨X⸩ E]

omit [CharP R 2] in
theorem regular_base_iff (x : R⸨X⸩) :
    (order R E).AtLeast 0 (algebraMap R⸨X⸩ E x) ↔ Series.val R x ≤ 1 :=
  (Pairing.regular_base x).trans (order_nonneg_iff x)

def splitRational (T : IntermediateField R⸨X⸩ E) (loc : L →+* T)
    (e : R⸨X⸩ ≃ₐ[R⸨X⸩] T) {p : K →+* R⸨X⸩} (r : (Series.place p).Rational) :
    (makePlace (order R E) T loc).Rational :=
  liftRational (makePlace (order R E) T loc) (Series.place p) e.symm.toRingEquiv.toRingHom (by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [makePlace_iff]
    change (order R E).AtLeast 0 (e y).val ↔ Series.val R (e.symm (e y)) ≤ 1
    rw [e.symm_apply_apply]
    have he : e y = algebraMap R⸨X⸩ T y := by
      exact e.commutes y
    rw [he]
    exact regular_base_iff y) r
end

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i)) (C : Cover (places s M) 2)

abbrev Layer := ↥(subfield C ⊥)
abbrev Slot := C.G ⧸ (⊥ : Subgroup C.G)
abbrev Mark := Σ i, C.Branches ⊥ i

def rep (i : s.I) (b : C.Branches ⊥ i) : Slot s M C :=
  point (C.localMap i) (Slot s M C) b

def branchPlace (i : s.I) (b : C.Branches ⊥ i) : Place (Layer s M C) :=
  makePlace (order (s.R i) (M i).E)
    (C.modelField ⊥ i (M i).σ (rep s M C i b))
    (C.branchEmbedding ⊥ i (concrete s M i) (rep s M C i b))

def poles (j : Mark s M C) := branchPlace s M C j.1 j.2

theorem pole (j : Mark s M C) :
    (poles s M C j).Pole (parameter s M C ⊥) := by
  obtain ⟨i,b⟩ := j
  apply makePole
  change ¬ (order (s.R i) (M i).E).AtLeast 0
    (C.modelEmbedding ⊥ i (concrete s M i) (rep s M C i b)
      (algebraMap s.K (subfield C ⊥) s.t))
  rw [C.modelEmbedding_base]
  exact fun h => (s.frame.poles i).large.not_ge ((regular_base_iff (s.loc i s.t)).mp h)

theorem integral_iff (i : s.I) (x : C.tuples ⊥ i) :
    (∀ q, (order (s.R i) (M i).E).AtLeast 0 (C.modelValue ⊥ i (concrete s M i) q x)) ↔
    ∀ b, (branchPlace s M C i b).ν (C.modelProduct ⊥ i (concrete s M i) x b) ≤ 1 := by
  let w := order (s.R i) (M i).E
  have hi (g : (M i).P) (y : (M i).E) (h : w.AtLeast 0 y) :
      w.AtLeast 0 ((M i).σ g y) := by
    apply w.atLeast_zero.mpr
    rw [show w = order (s.R i) (M i).E from rfl,order_aut]
    exact w.atLeast_zero.mp h
  exact (C.model_test ⊥ i (concrete s M i) (w.AtLeast 0) hi x).trans
    (forall_congr' fun _ => (makePlace_iff _ _ _ _).symm)

def rational (j : Fin n) [Subsingleton (M (s.split j)).P]
    (b : C.Branches ⊥ (s.split j)) : (branchPlace s M C (s.split j) b).Rational :=
  splitRational _ _ (C.splitField ⊥ (s.split j) (concrete s M (s.split j))
    (rep s M C (s.split j) b)) (s.points j)

end
end UnitDistance.Ihara.Genus
