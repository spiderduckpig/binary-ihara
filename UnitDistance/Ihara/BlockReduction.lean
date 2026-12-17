module

public import UnitDistance.Ihara.SeedEmbedding
public import UnitDistance.Ihara.Approximation
public import UnitDistance.Ihara.AllFibers

@[expose] public section

/-!
# Reduction of the five-step coordinate system
-/
namespace UnitDistance.Ihara.Residue
open Series Seed LaurentSeries Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800

section
variable {M N : Type} {P : M → Prop} {R : M → N → Prop}

def both (P : M → Prop) (z : Double M) := P z.1 ∧ P z.2
def all (P : M → Prop) := both (both (both (both (both P))))

def link (R : M → N → Prop) (z : Double M) (w : Double N) := R z.1 w.1 ∧ R z.2 w.2
def links (R : M → N → Prop) := link (link (link (link (link R))))

theorem both_exists (h : ∀ z, P z → ∃ w, R z w) :
    ∀ z, both P z → ∃ w, link R z w := by
  intro z hz
  obtain ⟨a,ha⟩ := h z.1 hz.1
  obtain ⟨b,hb⟩ := h z.2 hz.2
  exact ⟨(a,b),ha,hb⟩

theorem all_exists (h : ∀ z, P z → ∃ w, R z w) :
    ∀ z, all P z → ∃ w, links R z w :=
  both_exists (both_exists (both_exists (both_exists (both_exists h))))

theorem link_surj (h : ∀ w, ∃ z, R z w) : ∀ w, ∃ z, link R z w := by
  intro w
  obtain ⟨a,ha⟩ := h w.1
  obtain ⟨b,hb⟩ := h w.2
  exact ⟨(a,b),ha,hb⟩

theorem links_surj (h : ∀ w, ∃ z, R z w) : ∀ w, ∃ z, links R z w :=
  link_surj (link_surj (link_surj (link_surj (link_surj h))))

variable {F : Type} [Field F] [AddCommGroup M] [Module F M] {p : F}

theorem both_eventually (h : ∀ z, ∀ᶠ n : ℕ in atTop, P (p^n • z)) :
    ∀ z, ∀ᶠ n : ℕ in atTop, both P (p^n • z) :=
  fun z => (h z.1).and (h z.2)

theorem all_eventually (h : ∀ z, ∀ᶠ n : ℕ in atTop, P (p^n • z)) :
    ∀ z, ∀ᶠ n : ℕ in atTop, all P (p^n • z) :=
  both_eventually (both_eventually (both_eventually (both_eventually (both_eventually h))))

variable [Zero N]

theorem both_zero (h : ∀ z, R (p • z) 0 → P z) : ∀ z, link R (p • z) 0 → both P z :=
  fun z hz => ⟨h z.1 hz.1,h z.2 hz.2⟩

theorem all_zero (h : ∀ z, R (p • z) 0 → P z) : ∀ z, links R (p • z) 0 → all P z :=
  both_zero (both_zero (both_zero (both_zero (both_zero h))))

end

variable {I K M N : Type} [Field K]

theorem red_step {R : M → N → Prop} {f : M → K⸨X⸩} {g : N → I → K}
    {y : K⸨X⸩} {v : I → K} {i : I}
    (hf : ∀ z w, R z w → Red (f z) (g w i)) (hy : Red y (v i)) :
    ∀ z w, link R z w → Red (step f y z) (step g v w i) :=
  fun z w h => (hf _ _ h.1).add ((hf _ _ h.2).mul hy)

variable [CharP K 2] [Algebra k K] {d : ℕ} {p : Polynomial k}
  {q : Family I K d p} {t : K⸨X⸩}

abbrev Chart (q : Family I K d p) (t : K⸨X⸩) :=
  ∀ i : I, Regular t (first q.r i) (q.r i).ze (q.r i).z0 (q.r i).z1 (q.r i).z2

def baseRelation (q : Family I K d p) (f : M → K⸨X⸩) (z : M) (r : q.F) :=
  Red (f z) r.val

theorem red_five (u : Chart q t) (f : M → K⸨X⸩) (i : I) :
    ∀ z w, links (baseRelation q f) z w →
      Red (five f (u i).roots.y (u i).roots.ze (u i).roots.z0 (u i).roots.z1
        (u i).roots.z2 z) (eval q.diagonal q.r w i) := by
  have h (z : M) (w : q.F) (hz : baseRelation q f z w) : Red (f z) (q.diagonal w i) := hz
  have h1 := red_step (v:=first q.r) (y:=(u i).roots.y) h
    ⟨(u i).Y,(u i).hy,(u i).ry⟩
  have h2 := red_step (v:=fun j => (q.r j).ze) (y:=(u i).roots.ze) h1
    ⟨(u i).E,(u i).he,(u i).re⟩
  have h3 := red_step (v:=fun j => (q.r j).z0) (y:=(u i).roots.z0) h2
    ⟨(u i).A,(u i).h0,(u i).r0⟩
  have h4 := red_step (v:=fun j => (q.r j).z1) (y:=(u i).roots.z1) h3
    ⟨(u i).B',(u i).h1,(u i).r1⟩
  exact red_step (v:=fun j => (q.r j).z2) (y:=(u i).roots.z2) h4
    ⟨(u i).G,(u i).h2,(u i).r2⟩

theorem step_zero [Zero M] {A : Type} [CommRing A] {f : M → A} (h : f 0 = 0) (y : A) :
    step f y 0 = 0 := by
  change f 0 + f 0 * y = 0
  rw [h,zero_mul,add_zero]

theorem eval_zero (q : Family I K d p) : eval q.diagonal q.r 0 = 0 :=
  step_zero (step_zero (step_zero (step_zero (step_zero (map_zero q.diagonal) _) _) _) _) _

end
end UnitDistance.Ihara.Residue
