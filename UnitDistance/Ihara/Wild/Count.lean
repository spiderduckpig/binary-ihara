module

public import UnitDistance.Ihara.Wild.Period

@[expose] public section

/-!
# A depth bound before choosing the local field

The unrestricted finite word algebra bounds the dimension of every
crossed Taylor algebra at the same depth. Count Frobenius-fixed entries
in the latter by the roots of X^q-X. The result applies over arbitrary
characteristic two fields, with no assumption that the field is finite.
-/

namespace UnitDistance.Ihara.Wild
open UnitDistance.BinaryTower
open Presentation Presentation.Cycling
open Ramification.Compare.Transport
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 195000
set_option maxRecDepth 3000
noncomputable section

variable {d m r : ℕ} {C : Cut}
    {M G : Type} [Field M] [Algebra k M] [CharP M 2] [Group G]

def trunc (d m : ℕ) : Set (Free (Fin (d+2))) :=
  ↑(level (X : Fin (d+2) → Free (Fin (d+2))) (m+1))

def width (d m : ℕ) := Module.finrank k (AlgebraOf (trunc d m))

theorem width_le (d : ℕ) (C : Cut) (m r : ℕ) :
    Module.finrank k (Fiber d C m r) ≤ width d m := by
  let : Finite (AlgebraOf (trunc d m)) := finite_quotient _ (n:=m+1) (fun _ h => h)
  let p := project (constraints d C m (2^r))
  let f := descend (trunc d m) p (fun x hx => vanishes _ (.inl hx))
  apply LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap)
  intro y
  obtain ⟨x,rfl⟩ := onto (constraints d C m (2^r)) y
  exact ⟨project (trunc d m) x,rfl⟩

def imageBound (d m : ℕ) := (2 ^ ((d+1)*2^m)) ^ width d m

def depth (d m : ℕ) := m * 2 ^ imageBound d m + imageBound d m + 1

theorem le_depth (d m : ℕ) : m ≤ depth d m := by
  have h : m ≤ m * 2 ^ imageBound d m := Nat.le_mul_of_pos_right _ (by positivity)
  rw [depth]
  omega

private theorem finite_roots (M : Type) [Field M] {q : ℕ} (hq : 1 < q) :
    ∃ S : Finset M, S.card ≤ q ∧ ∀ z : M, z^q = z → z ∈ S := by
  let p : Polynomial M := Polynomial.X^q - Polynomial.X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero M hq
  refine ⟨p.roots.toFinset,?_,?_⟩
  · exact le_trans (Multiset.toFinset_card_le _) ((Polynomial.card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq M hq).le)
  intro z hz
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp,Polynomial.IsRoot.def]
  simp only [p,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,hz,sub_self]

theorem image_card_of_width {R : Type} [Ring R] [Algebra k R] [Finite R]
    (p : G →* Ext M R) (hb : Module.finrank k R ≤ width d m)
    (h : ∀ g, (Tensor.Φ _ M)^[(d+1)*2^m] (p g) = p g) :
    Nat.card (G ⧸ p.ker) ≤ imageBound d m := by
  let P := G ⧸ p.ker
  let B := Module.finBasis k R
  let q := 2 ^ ((d+1)*2^m)
  have hq : 1 < q := (show 1 ≤ (d+1)*2^m by exact (by positivity : 0 < (d+1)*2^m)).trans_lt
    Nat.lt_two_pow_self
  obtain ⟨S,hS,hs⟩ := finite_roots M hq
  let p' := QuotientGroup.lift p.ker p le_rfl
  have fixed (z : P) (i : Fin (Module.finrank k R)) :
      Tensor.entry R (B.coord i) M (p' z) ∈ S := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective p.ker z
    apply hs
    change Tensor.entry R (B.coord i) M (p g) ^ (2 ^ ((d+1)*2^m)) = _
    rw [← Tensor.entry_iterate,h]
    rfl
  let e : P → (Fin (Module.finrank k R) → ↥S) :=
    fun z i => ⟨Tensor.entry R (B.coord i) M (p' z),fixed z i⟩
  have hi : Function.Injective e := by
    intro x y hh
    have eq : p' x = p' y := by
      rw [← Tensor.rebuild R B (p' x),← Tensor.rebuild R B (p' y)]
      exact Finset.sum_congr rfl (fun i _ =>
        congrArg (fun a : M => a ⊗ₜ[k] B i) (congrArg Subtype.val (congrFun hh i)))
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective p.ker x
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective p.ker y
    change p g = p t at eq
    rwa [MonoidHom.eq_iff (QuotientGroup.mk' p.ker),QuotientGroup.ker_mk',← MonoidHom.eq_iff]
  refine (Nat.card_le_card_of_injective e hi).trans ?_
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by omega) hb)

theorem image_card (p : G →* Space M d C m r)
    (h : ∀ g, (Tensor.Φ _ M)^[(d+1)*2^m] (p g) = p g) :
    Nat.card (G ⧸ p.ker) ≤ imageBound d m :=
  image_card_of_width p (width_le d C m r) h

end
end UnitDistance.Ihara.Wild
