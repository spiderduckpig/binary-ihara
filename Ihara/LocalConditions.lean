module

public import Ihara.Restriction
public import Ihara.Cocycle
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Local conditions and a cocycle separating a fibre

Every local prescription is a quotient map. To require splitting take the
trivial local quotient. A strict deficit at a single filtration level produces
an admissible cocycle that separates two elements of the same global fibre.
-/

namespace Ihara

open Module
noncomputable section
set_option autoImplicit false

variable {k Γ G I : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [Group G]
    {P : I → Type} [∀ i, Group (P i)]

structure Places (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    {I : Type} (P : I → Type) [∀ i, Group (P i)] where
  H : I → Type
  [group : ∀ i, Group (H i)]
  [top : ∀ i, TopologicalSpace (H i)]
  r : ∀ i, H i →* Γ
  continuous : ∀ i, Continuous (r i)
  e : ∀ i, H i →* P i
  onto : ∀ i, Function.Surjective (e i)
  lc : ∀ i, IsLocallyConstant (e i)

attribute [instance] Places.group Places.top

structure Cover (A : Places Γ P) (p : ℕ) where
  G : Type
  [group : Group G]
  [fintype : Fintype G]
  isP : IsPGroup p G
  ρ : Γ →* G
  onto : Function.Surjective ρ
  lc : IsLocallyConstant ρ
  f : ∀ i, P i →* G
  agrees : ∀ i x, f i (A.e i x) = ρ (A.r i x)

attribute [instance] Cover.group Cover.fintype

variable (k) {D H : Type} [Group D] [Group H] [TopologicalSpace H]

def inflate (f : D →* G) (e : H →* D) (he : IsLocallyConstant e)
    (θ : H →* G) (ht : ∀ x, f (e x) = θ x) (n : ℕ) :
    cocycles k f n →ₗ[k] crossed θ (low k G n) where
  toFun a := ⟨fun x => a.val (e x),he.comp a.val,fun x => a.property.1 (e x),by
    intro x y
    funext g
    simp only [map_mul,a.property.2,Pi.add_apply,shift_apply,ht]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inflate_inj (f : D →* G) (e : H →* D) (he : IsLocallyConstant e)
    (θ : H →* G) (ht : ∀ x, f (e x) = θ x) (n : ℕ) (hs : Function.Surjective e) :
    Function.Injective (inflate k f e he θ ht n) := by
  intro a b h
  apply Subtype.ext
  funext d
  obtain ⟨x,rfl⟩ := hs d
  exact congrFun (congrArg Subtype.val h) x

variable {k}

theorem descends {ρ : Γ →* G} (hρ : Function.Surjective ρ) (hl : IsLocallyConstant ρ)
    {n : ℕ} (a : crossed ρ (low k G n)) (h : ∀ x y, ρ x = ρ y → a.val x = a.val y) :
    a ∈ (inflate k (MonoidHom.id G) ρ hl ρ (fun _ => rfl) n).range := by
  obtain ⟨s,hs⟩ := hρ.hasRightInverse
  refine ⟨⟨fun g => a.val (s g),fun g => a.property.2.1 _,?_⟩,?_⟩
  · intro u v g
    have he := h (s (u*v)) (s u*s v) (by rw [map_mul,hs u,hs v,hs (u*v)])
    simp only [he,a.property.2.2,Pi.add_apply,shift_apply,hs u,MonoidHom.id_apply]
  · apply Subtype.ext
    exact funext fun x => h _ _ (hs (ρ x))

namespace Cover

variable {A : Places Γ P} {p : ℕ} (C : Cover A p)

def prescribe (k : Type) [Field k] (n : ℕ) :
    (∀ i, cocycles k (C.f i) n) →ₗ[k] (∀ i, crossed (C.ρ.comp (A.r i)) (low k C.G n)) :=
  LinearMap.piMap fun i => inflate k (C.f i) (A.e i) (A.lc i) _ (C.agrees i) n

theorem prescribe_inj (k : Type) [Field k] (n : ℕ) :
    Function.Injective (C.prescribe k n) := by
  intro a b h
  funext i
  exact inflate_inj k (C.f i) _ (A.lc i) _ (C.agrees i) n (A.onto i) (congrFun h i)

variable [Fintype I] [∀ i, Fintype (P i)] [ContinuousMul Γ]

theorem separates {c n : ℕ} (h : Loss c (resScalar k A.r A.continuous))
    (h₂ : ScalarH2 k Γ)
    (hn : z k (MonoidHom.id C.G) n + c * dim k C.G n < ∑ i, z k (C.f i) n) :
    ∃ a : crossed C.ρ (low k C.G n), ∃ d : ∀ i, cocycles k (C.f i) n,
      (∀ i x, (d i).val (A.e i x) = a.val (A.r i x)) ∧
      ∃ x y, C.ρ x = C.ρ y ∧ a.val x ≠ a.val y := by
  by_contra hno
  have he := res_low A.r A.continuous C.ρ C.lc h h₂ n
  let old := inflate k (MonoidHom.id C.G) C.ρ C.lc C.ρ (fun _ => rfl) n
  have hs : ∀ a, res A.r A.continuous C.ρ (low k C.G n) a ∈ (C.prescribe k n).range →
      a ∈ old.range := by
    rintro a ⟨d,hd⟩
    apply descends C.onto C.lc a
    intro x y hxy
    by_contra hy
    exact hno ⟨a,d,fun i u => congrFun (congrArg Subtype.val (congrFun hd i)) u,x,y,hxy,hy⟩
  have hl := he.dim_bound (C.prescribe k n) (C.prescribe_inj k n) old hs
  rw [Module.finrank_pi_fintype] at hl
  exact (not_lt_of_ge hl) hn

end Cover
end
end Ihara
