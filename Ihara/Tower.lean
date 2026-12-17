module

public import Ihara.Enlarge
public import Ihara.Extensions
public import Mathlib.Algebra.Group.PUnit

@[expose] public section

/-!
# Towers with prescribed local quotients

Two scalar hypotheses on the global group and restriction map imply the
existence of arbitrarily large admissible finite p-quotients. In the two
specializations below the splitting conditions are explicit trivial groups.
-/

namespace Ihara

noncomputable section
set_option autoImplicit false

variable {Γ I : Type} [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] {p : ℕ}

def firstCover (A : Places Γ P) (p : ℕ) : Cover A p where
  G := Unit
  isP := IsPGroup.of_subsingleton _ _
  ρ := 1
  onto x := ⟨1,Subsingleton.elim _ _⟩
  lc := IsLocallyConstant.const 1
  f := fun _ => 1
  agrees _ _ := rfl

def Unbounded (A : Places Γ P) (p : ℕ) : Prop :=
  ∀ m : ℕ, ∃ C : Cover A p, m < Fintype.card C.G

variable [Fintype I] [∀ i, Fintype (P i)] [Fact p.Prime]

def Deficit (k : Type) [Field k] {I : Type} [Fintype I]
    (P : I → Type) [∀ i, Group (P i)] [∀ i, Fintype (P i)] (c : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (f : ∀ i, P i →* G),
    ∃ n, z k (MonoidHom.id G) n + c * dim k G n < ∑ i, z k (f i) n

variable [ContinuousMul Γ] {A : Places Γ P}

theorem next_cover {c : ℕ}
    (h : Loss c (resScalar (ZMod p) A.r A.continuous)) (h₂ : ScalarH2 (ZMod p) Γ)
    (hd : Deficit (ZMod p) P c) (C : Cover A p) : ∃ D : Cover A p, C.Larger D := by
  obtain ⟨n,hn⟩ := hd C.G C.f
  obtain ⟨a,d,he,hxy⟩ := C.separates h h₂ hn
  exact C.enlarge a d he hxy

theorem unbounded_of_deficit {c : ℕ}
    (h : Loss c (resScalar (ZMod p) A.r A.continuous)) (h₂ : ScalarH2 (ZMod p) Γ)
    (hd : Deficit (ZMod p) P c) : Unbounded A p := by
  intro m
  induction m with
  | zero => exact ⟨firstCover A p,Fintype.card_pos⟩
  | succ m ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD,_⟩ := next_cover h h₂ hd C
    exact ⟨D,lt_of_le_of_lt hC hD⟩

theorem unbounded_of_test {c : ℕ}
    (h : Loss c (resScalar (ZMod p) A.r A.continuous)) (h₂ : ScalarH2 (ZMod p) Γ)
    {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (H : I → ℚ) (hH : ∀ v, 0 < H v) (hl : ∀ v, H v ≤ hilbert (ZMod p) (P v) t)
    (hneg : test c t H ≤ 0) : Unbounded A p :=
  unbounded_of_deficit h h₂ (fun _ _ _ f => deficit (ZMod p) f c ht ht' H hH hl hneg)

/-- Add b marked places required to split completely. -/
def marked {I : Type} (P : I → Type) (b : ℕ) : I ⊕ Fin b → Type :=
  Sum.elim P (fun _ => Unit)

instance markedGroup {I : Type} {P : I → Type} [∀ i, Group (P i)]
    {b : ℕ} (i : I ⊕ Fin b) : Group (marked P b i) := by
  cases i with
  | inl v => exact inferInstanceAs (Group (P v))
  | inr _ => exact inferInstanceAs (Group Unit)

instance markedFinite {I : Type} {P : I → Type} [∀ i, Fintype (P i)]
    {b : ℕ} (i : I ⊕ Fin b) : Fintype (marked P b i) := by
  cases i with
  | inl v => exact inferInstanceAs (Fintype (P v))
  | inr _ => exact inferInstanceAs (Fintype Unit)

theorem Deficit.mark {k : Type} [Field k] {c : ℕ} (hd : Deficit k P c) (b : ℕ) :
    Deficit k (marked P b) c := by
  intro G _ _ f
  obtain ⟨n,hn⟩ := hd G (fun i => f (.inl i))
  refine ⟨n,?_⟩
  rw [Fintype.sum_sum_type]
  exact lt_of_lt_of_le hn (Nat.le_add_right _ _)

namespace Binary

theorem tower {A : Places Γ (marked PlaceGroup 96)}
    (h : Loss 112 (resScalar (ZMod 2) A.r A.continuous)) (h₂ : ScalarH2 (ZMod 2) Γ) :
    Unbounded A 2 := by
  have hd : Deficit (ZMod 2) PlaceGroup 112 := fun _ _ _ f => finite_obstruction f
  exact unbounded_of_deficit h h₂ (hd.mark 96)

end Binary

namespace Ternary

theorem tower {P : Site → Type} [∀ i, Group (P i)] [∀ i, Fintype (P i)]
    {A : Places Γ (marked P 567)}
    (h : Loss 608 (resScalar (ZMod 3) A.r A.continuous)) (h₂ : ScalarH2 (ZMod 3) Γ)
    (C : ∀ v : Site, Factor (ZMod 3) 17 (second (start v)))
    (π : ∀ v, P v →* Extension (C v)) (hπ : ∀ v, Function.Surjective (π v)) :
    Unbounded A 3 := by
  have hd : Deficit (ZMod 3) P 608 := fun _ _ _ f => finite_obstruction C π hπ f
  exact unbounded_of_deficit h h₂ (hd.mark 567)

end Ternary
end
end Ihara
