module

public import UnitDistance.BinaryTower.NearRoots

@[expose] public section

/-! Transport the Galois action via two precisions. At higher precision
the orbit polynomial splits. At lower precision its labels are
separated. The action on the true roots then determines a faithful
action on the truncated image of the source ring. -/
namespace UnitDistance.BinaryTower.Ramification.Compare
open ValuationTheory IsDiscreteValuationRing IsLocalRing Finset
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section

open Polynomial

variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] [IsDomain R] [IsDiscreteValuationRing R]

structure Labels (m : ℕ) (p : R[X]) (x : I → CutRing R m) : Prop where
  inj : Function.Injective x
  close : ∀ y, p.IsRoot y → ∃ i, red m y = x i
  unique : ∀ {y z}, p.IsRoot y → p.IsRoot z → red m y = red m z → y = z

theorem labels [Nonempty I] {m : ℕ} {p : R[X]} {x : I → CutRing R (m+m)}
    (hp : p.map (red (m+m)) = labelPoly x)
    (hs : ∀ i, off (dropTo (Nat.le_add_right m m) ∘ x) i ≠ 0) :
    Labels m p (dropTo (Nat.le_add_right m m) ∘ x) := by
  choose y hy using fun i => red_surj _ (x i)
  have he : red (m+m) ∘ y = x := funext hy
  rw [← he] at hp hs ⊢
  have hs' : ∀ i, off (red m ∘ y) i ≠ 0 := hs
  refine ⟨labels_injective hs',fun _ h => root_label hs' hp h,?_⟩
  intro a b ha hb hab
  obtain ⟨i,hi⟩ := root_label hs' hp ha
  have hp' : p.map (red m) = labelPoly (red m ∘ y) := by
    have hh := congrArg (Polynomial.map (dropTo (Nat.le_add_right m m))) hp
    rw [Polynomial.map_map,label_map] at hh
    exact hh
  exact root_unique hs' hp' ha hb hi (hab.symm.trans hi)

variable {S A : Type} [CommRing S] [CommRing A] [Algebra A S]
    {H G : Type} [Group H] [Group G] [Fintype H] [DecidableEq H]
    {m : ℕ} {p : R[X]} {s : S} {b : R}
    (u : H → S ≃+* S) (v : G → R ≃+* R) (φ : S →+* CutRing R m)

theorem extend_match (hgen : Algebra.adjoin A {s} = ⊤) {g : G} {h : H}
    (hc : ∀ a : A, through m (v g) (φ (algebraMap A S a)) = φ (u h (algebraMap A S a)))
    (hb : through m (v g) (φ s) = φ (u h s)) :
    ∀ t : S, through m (v g) (φ t) = φ (u h t) := by
  intro t
  have ht : t ∈ Algebra.adjoin A {s} := hgen.symm ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (p:=fun z _ => through m (v g) (φ z) = φ (u h z))
    ?_ hc ?_ ?_ ht
  · rintro _ rfl; exact hb
  · intro a b _ _ ha hb; rw [map_add,map_add,ha,hb,map_add,map_add]
  · intro a b _ _ ha hb; rw [map_mul,map_mul,ha,hb,map_mul,map_mul]

theorem action_injection
    (hgen : Algebra.adjoin A {s} = ⊤)
    (hu : ∀ h k a, u (h*k) a = u h (u k a))
    (hv : ∀ g l a, v (g*l) a = v g (v l a))
    (hu₁ : ∀ a, u 1 a = a)
    (hc : ∀ g h (a : A), through m (v g) (φ (algebraMap A S a)) = φ (u h (algebraMap A S a)))
    (hr : ∀ g a, p.IsRoot a → p.IsRoot (v g a))
    (hfaith : ∀ g, (∀ a, p.IsRoot a → v g a = a) → g = 1)
    (hb : red m b = φ s) (hroot : p.IsRoot b)
    (hx : Labels m p (fun h => φ (u h s))) :
    ∃ f : G →* H, Function.Injective f ∧
      ∀ g t, through m (v g) (φ t) = φ (u (f g) t) := by
  choose f hf using fun g => hx.close _ (hr g b hroot)
  have hm (g : G) (t : S) : through m (v g) (φ t) = φ (u (f g) t) := by
    apply extend_match u v φ hgen (hc g (f g)) _ t
    rw [← hb,through_red]
    exact hf g
  have hmul (g l : G) : f (g*l) = f g*f l := by
    apply hx.inj
    change φ (u _ s) = φ (u _ s)
    rw [hu,← hm,← hm,← hm,← hb,through_red,through_red,through_red,hv]
  let F : G →* H := MonoidHom.mk' f hmul
  refine ⟨F,?_,hm⟩
  apply (injective_iff_map_eq_one F).mpr
  intro g hg
  change f g = 1 at hg
  apply hfaith g
  intro a ha
  apply hx.unique (hr g _ ha) ha
  obtain ⟨h,hh⟩ := hx.close _ ha
  change red m a = φ (u h s) at hh
  rw [← through_red,hh,hm,hg,hu₁]

end
end UnitDistance.BinaryTower.Ramification.Compare
