module

public import UnitDistance.Ihara.Higher.Requests
public import UnitDistance.Ihara.Index.Coefficients

@[expose] public section

/-!
# Local derivations versus global dimension

Absence of any strictly larger admissible cover forces a simultaneous
inequality at every level of the augmentation filtration.
-/
namespace UnitDistance.Ihara.Higher.Envelope
open Module
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 2400

variable {k Γ I : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
    {P : I → Type} [∀ i, Group (P i)] {T : Places Γ P}
    (C : Cover T 2) (M : ∀ i, Model k (P i)) [Algebra (ZMod 2) k]

theorem restricted {n : ℕ} (no : ¬ ∃ D : Cover T 2, C.Larger D)
    (a : crossed C.ρ (U (q C.f M) n))
    (ha : res T.r T.continuous C.ρ (U (q C.f M) n) a ∈ (requests C M n).range) :
    a ∈ (inflateOld (q C.f M) (onto C.f M) C.ρ C.lc n).range := by
  obtain ⟨d,hd⟩ := ha
  have hmatch : ∀ i x, values C M (d i) (T.e i x) = a.val (T.r i x) :=
    fun i u => congrFun (congrArg Subtype.val (congrFun hd i)) u
  have hf : ∀ x y, C.ρ x = C.ρ y → a.val x = a.val y := by
    intro x y hxy
    by_contra hne
    exact no (Index.enlarge C ⟨a.val,shrink _ C.ρ a (onto C.f M)⟩
      (fun i => localCocycle C M (d i)) hmatch ⟨x,y,hxy,hne⟩)
  obtain ⟨v,hv⟩ := potential _ C.ρ C.onto a hf
  exact in_old C.ρ C.lc C.f M C.onto a v hv (reads_of_agrees C M a v hv d hmatch)

variable [Fintype I] [∀ i, Fintype (P i)] [ContinuousMul Γ]

theorem budget_nat {c : ℕ} (h : Loss c (resScalar k T.r T.continuous))
    (h₂ : ScalarH2 k Γ) (no : ¬ ∃ D : Cover T 2, C.Larger D) (n : ℕ) :
    (∑ i, finrank k (Request C M i n)) + 1 ≤
      finrank k (B C.f M ⧸ F (q C.f M) (n+1)) +
        c * finrank k (B C.f M ⧸ F (q C.f M) n) := by
  have he := res_loss T.r T.continuous C.ρ C.lc h h₂
    (invariant _ (onto C.f M) n) (sub_low _ (onto C.f M) n)
  let : ∀ i, FiniteDimensional k (M i).R := fun i => Model.finite (M i)
  let : ∀ i, AddCommGroup ↥(Request C M i n) := fun i =>
    Module.addCommMonoidToAddCommGroup k
  have : ∀ i, FiniteDimensional k (Request C M i n) := fun i =>
    Module.Finite.of_injective (Request C M i n).subtype (Submodule.subtype_injective _)
  have hl := he.dim_bound (Z := ∀ i, Request C M i n) (D := old (q C.f M) n)
    (requests C M n) (requests_inj C M n)
    (inflateOld (q C.f M) (onto C.f M) C.ρ C.lc n) (restricted C M (n := n) no)
  rw [Module.finrank_pi_fintype,rank_U _ (onto C.f M)] at hl
  rw [← old_dim C.f M]
  omega

end
end UnitDistance.Ihara.Higher.Envelope
