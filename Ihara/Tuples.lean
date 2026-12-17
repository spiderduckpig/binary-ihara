module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Local tuples and branches

The absolute Galois group of F acts on a set X through a homomorphism
to a permutation group, and acts on an ambient field Ψ over F. Evaluation
of equivariant functions X → Ψ at orbit representatives identifies their
algebra with the product of the fixed fields of the stabilizers.
-/

namespace Ihara.Tuples
noncomputable section
set_option autoImplicit false

variable {F Ψ G : Type} [Field F] [Field Ψ] [Algebra F Ψ] [Group G]
    (r : Gal(Ψ/F) →* G) (X : Type) [MulAction G X]

def space : Subalgebra F (X → Ψ) where
  carrier := {a | ∀ (σ : Gal(Ψ/F)) x, σ (a x) = a (r σ • x)}
  zero_mem' σ _ := map_zero σ
  one_mem' σ _ := map_one σ
  add_mem' ha hb σ x := by rw [Pi.add_apply,Pi.add_apply,map_add,ha σ x,hb σ x]
  mul_mem' ha hb σ x := by rw [Pi.mul_apply,Pi.mul_apply,map_mul,ha σ x,hb σ x]
  algebraMap_mem' a σ _ := σ.commutes a

theorem action (a : space r X) (σ : Gal(Ψ/F)) (x : X) :
    σ (a.val x) = a.val (r σ • x) := a.property σ x

def orbitRel : Setoid X where
  r x y := ∃ σ, r σ • x = y
  iseqv := by
    constructor
    · intro x
      exact ⟨1,by rw [map_one,one_smul]⟩
    · rintro x _ ⟨σ,rfl⟩
      exact ⟨σ⁻¹,by rw [map_inv,inv_smul_smul]⟩
    · rintro x _ _ ⟨σ,rfl⟩ ⟨τ,rfl⟩
      exact ⟨τ*σ,by rw [map_mul,mul_smul]⟩

abbrev Branch := Quotient (orbitRel r X)

def point (i : Branch r X) : X := i.out

def branch (x : X) : Branch r X := Quotient.mk _ x

theorem branch_point (i : Branch r X) : branch r X (point r X i) = i := Quotient.out_eq i

theorem branch_eq (x y : X) :
    branch r X x = branch r X y ↔ ∃ σ, r σ • x = y :=
  ⟨Quotient.exact,@Quotient.sound X (orbitRel r X) x y⟩

theorem covers (x : X) : ∃ σ, r σ • point r X (branch r X x) = x :=
  (branch_eq r X _ _).mp (branch_point r X _)

theorem branch_smul (σ : Gal(Ψ/F)) (x : X) :
    branch r X (r σ • x) = branch r X x := ((branch_eq r X _ _).mpr ⟨σ,rfl⟩).symm

def stabilizer (x : X) : Subgroup Gal(Ψ/F) := (MulAction.stabilizer G x).comap r

theorem stabilizes (x : X) (σ : Gal(Ψ/F)) : σ ∈ stabilizer r X x ↔ r σ • x = x :=
  Iff.rfl

def fixed (x : X) : IntermediateField F Ψ := IntermediateField.fixedField (stabilizer r X x)

theorem fixed_iff (x : X) (b : Ψ) :
    b ∈ fixed r X x ↔ ∀ σ, r σ • x = x → σ b = b := IntermediateField.mem_fixedField_iff _ _

def atPoint (x : X) : space r X →ₐ[F] fixed r X x where
  toFun a := ⟨a.val x,(fixed_iff r X _ _).mpr fun σ h =>
    (action r X a σ x).trans (congrArg a.val h)⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def read : space r X →ₐ[F] (∀ i : Branch r X, fixed r X (point r X i)) :=
  AlgHom.pi fun i => atPoint r X (point r X i)

theorem read_injective : Function.Injective (read r X) := by
  intro a b h
  apply Subtype.ext
  funext x
  obtain ⟨σ,hσ⟩ := covers r X x
  have he : a.val (point r X (branch r X x)) = b.val (point r X (branch r X x)) :=
    congrArg Subtype.val (congrFun h (branch r X x))
  exact calc
    a.val x = σ (a.val (point r X (branch r X x))) := by rw [action,hσ]
    _ = σ (b.val (point r X (branch r X x))) := congrArg σ he
    _ = b.val x := by rw [action,hσ]

theorem transport (b : ∀ i : Branch r X, fixed r X (point r X i))
    (i j : Branch r X) (σ τ : Gal(Ψ/F)) (h : r σ • point r X i = r τ • point r X j) :
    σ (b i).val = τ (b j).val := by
  have he : i = j := by
    have h' := congrArg (branch r X) h
    rwa [branch_smul,branch_smul,branch_point,branch_point] at h'
  subst j
  apply τ.symm_apply_eq.mp
  exact (fixed_iff r X _ _).mp (b i).property (τ⁻¹ * σ)
    (by rw [map_mul,map_inv,mul_smul,h,inv_smul_smul])

theorem read_surjective : Function.Surjective (read r X) := by
  intro b
  choose s hs using covers r X
  let a (x : X) := s x (b (branch r X x)).val
  have ha : a ∈ space r X := by
    intro σ x
    exact transport r X b _ _ (σ * s x) (s (r σ • x))
      (by rw [map_mul,mul_smul,hs,hs])
  refine ⟨⟨a,ha⟩,?_⟩
  funext i
  apply Subtype.ext
  exact transport r X b _ i (s (point r X i)) 1 (by rw [hs,map_one,one_smul])

def product : space r X ≃ₐ[F] (∀ i : Branch r X, fixed r X (point r X i)) :=
  AlgEquiv.ofBijective (read r X) ⟨read_injective r X,read_surjective r X⟩

theorem product_apply (a : space r X) (i : Branch r X) :
    (product r X a i).val = a.val (point r X i) := rfl

end
end Ihara.Tuples
