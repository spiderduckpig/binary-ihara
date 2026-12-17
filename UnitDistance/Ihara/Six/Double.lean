module

public import UnitDistance.Ihara.Six.Family

@[expose] public section

/-!
# Transfer of the chart across one Artin–Schreier extension

The trace and norm give the test on the second chart. The local
triangular criterion gives the Euler characteristic with just the
digits at the unique ramified place as correction.
-/
namespace UnitDistance.Ihara.Six.Frame
open Seed Series Curve LaurentSeries Module Triangular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {K I : Type} [Field K] [CharP K 2] [Algebra k K] [Finite I]
    {t f : K} {d : ℤ} (s : Frame K I t d)

abbrev P (i : I) := (s.slot i).P
abbrev V := ∀ i : I, (s.slot i).R⸨X⸩

def parts : s.V →ₗ[k] Place.Space s.P :=
  LinearMap.piMap fun i => (s.P i).part

def diagonal : affine t →ₗ[k] s.V := LinearMap.pi fun i =>
  ((overF (s.slot i).loc).toLinearMap).domRestrict (affine t)

omit [CharP K 2] in
theorem parts_zero (x : s.V) : s.parts x = 0 ↔ ∀ i, val (s.slot i).R (x i) ≤ 1 :=
  ⟨fun h i => ((s.P i).part_zero _).mp (congrFun h i),
    fun h => funext fun i => ((s.P i).part_zero _).mpr (h i)⟩

omit [CharP K 2] in
theorem parts_onto : Function.Surjective s.parts := by
  intro v
  choose x hx using fun i => (s.P i).B.mkQ_surjective (v i)
  exact ⟨x, funext hx⟩

abbrev Models (f : K) := ∀ i : I, Family ((s.slot i).loc f)

variable (u : Quad f) [Algebra k u.L] (m : s.Models f)

abbrev Above := Σ i, (m i).J
def nextSlot (a : s.Above m) : Slot u.L := (m a.1).up u a.2

abbrev nextP (a : s.Above m) := (s.nextSlot u m a).P

theorem next_other (hf : f ∈ affine t) (y : u.L) (hy : y ∈ overlap (u.ι t))
    (h : ∀ a, val (s.nextSlot u m a).R ((s.nextSlot u m a).loc y) ≤ 1) :
    y ∈ other (u.ι t) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := u.bij.2 y
  have hr (i : I) (j : (m i).J) :
      val (m i).N ((m i).incl ((s.slot i).loc a) +
        (m i).incl ((s.slot i).loc b) * (m i).z j) ≤ 1 := by
    rw [← (m i).pair u]
    exact h ⟨i,j⟩
  apply u.reciprocal
  · exact s.other_chart b ((u.overlap_iff hf a b).mp hy).2
      (fun i => (m i).bound (hr i))
  · apply s.other_chart _ (u.regular hf hy)
    intro i
    simp only [map_add (s.slot i).loc,map_pow (s.slot i).loc,map_mul (s.slot i).loc]
    exact (m i).norm (hr i)

def adjust : s.V →ₗ[k] s.V :=
  LinearMap.piMap fun i => LinearMap.mulRight k (m i).shift

def image : s.V × s.V →ₗ[k] Place.Space (s.nextP u m) :=
  LinearMap.pi fun a =>
    (s.nextP u m a).part.comp
      ((overF (m a.1).incl).toLinearMap.comp
          ((LinearMap.proj a.1).comp (LinearMap.fst k s.V s.V)) +
        (LinearMap.mulRight k ((m a.1).z a.2)).comp
          ((overF (m a.1).incl).toLinearMap.comp
            ((LinearMap.proj a.1).comp (LinearMap.snd k s.V s.V))))

omit [CharP K 2] in
theorem image_onto : Function.Surjective (s.image u m) := by
  intro v
  choose w hw using fun a => (s.nextP u m a).B.mkQ_surjective (v a)
  choose x y h using fun i => (m i).onto (fun j => w ⟨i,j⟩)
  refine ⟨(x,y),?_⟩
  funext a
  rw [← hw]
  exact ((s.nextP u m a).part_eq _ _).mpr (by
    rw [Valuation.map_sub_swap]
    exact h _ _)

theorem image_zero (x y : s.V) :
    s.image u m (x,y) = 0 ↔ s.parts (x+s.adjust m y) = 0 ∧
      ∀ i, val (s.slot i).R (y i / param (s.slot i).R ^ (m i).n) ≤ 1 := by
  rw [s.parts_zero,← forall_and]
  constructor
  · intro h i
    apply ((m i).test (x i) (y i)).mp
    intro j
    exact ((s.nextP u m ⟨i,j⟩).part_zero _).mp (congrFun h ⟨i,j⟩)
  · intro h
    funext ⟨i,j⟩
    exact ((s.nextP u m ⟨i,j⟩).part_zero _).mpr (((m i).test _ _).mpr (h i) j)

theorem image_diag (hf : f ∈ affine t) (x y : affine t) :
    s.image u m (s.diagonal x,s.diagonal y) =
      (Place.read (s.nextP u m)).domRestrict (affine (u.ι t)) (u.affineMap hf (x,y)) := by
  funext ⟨i,j⟩
  exact congrArg (s.nextP u m ⟨i,j⟩).part ((m i).pair u j x.val y.val).symm

variable (i : I) (hm : ∀ j, j ≠ i → (m j).n = 0)

abbrev correction : ℕ := finrank k (Fin (m i).n → (s.slot i).R)

include hm in
theorem euler_up (hf : f ∈ affine t) :
    Euler ((Place.read (s.nextP u m)).domRestrict (affine (u.ι t)))
      (2*d + s.correction m i) := by
  classical
  obtain ⟨jet,hs,hk⟩ := (m i).jets
  apply Euler.lattice s.parts (jet.comp (LinearMap.proj i)) (s.adjust m)
    s.diagonal (u.affineMap hf) _ (s.image u m)
    (u.affine_bij hf) s.parts_onto _ (s.image_onto u m) _ (s.image_diag u m hf) s.euler
  · intro r
    obtain ⟨b,hb,he⟩ := hs r
    refine ⟨Function.update (0 : s.V) i b,(s.parts_zero _).mpr ?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; simpa
      · simp [Function.update_of_ne hj]
    · change jet (Function.update (0 : s.V) i b i) = r
      simpa
  · intro x y
    rw [s.image_zero,s.parts_zero (x + s.adjust m y),s.parts_zero y]
    apply and_congr_right
    intro _
    change _ ↔ jet (y i) = 0 ∧ _
    constructor
    · intro h
      refine ⟨((hk _).mp (h i)).1,?_⟩
      intro j
      by_cases hj : j = i
      · subst j; exact ((hk _).mp (h i)).2
      · simpa [hm j hj] using h j
    · rintro ⟨he,hb⟩ j
      by_cases hj : j = i
      · subst j; exact (hk _).mpr ⟨he,hb _⟩
      · simpa [hm j hj] using hb j

def rise (hm : ∀ j, j ≠ i → (m j).n = 0) (hf : f ∈ affine t) {e : ℤ}
    (he : 2*d + s.correction m i = e) :
    Frame u.L (s.Above m) (u.ι t) e where
  slot := s.nextSlot u m
  separating := s.separating.extend
  poles a := (m a.1).pole u (s.poles a.1) a.2
  other_chart := s.next_other u m hf
  euler := he ▸ s.euler_up u m i hm hf

end
end UnitDistance.Ihara.Six.Frame
