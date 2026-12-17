module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Selecting a full set of scalar tests

On a pair of nested subspaces, a separating family contains an interpolating
subfamily of size equal to the dimension jump. The family itself can be infinite.
-/

namespace Ihara

open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem rank_restrict [FiniteDimensional k V] (U : Submodule k V) (f : V →ₗ[k] W) :
    finrank k (U.map f) + finrank k ↥(U ⊓ f.ker) = finrank k U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  have eq : (f.comp U.subtype).ker = (U ⊓ f.ker).comap U.subtype := by
    ext u
    simp
  rw [range_comp, Submodule.range_subtype, eq,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : U ⊓ f.ker ≤ U)).finrank_eq] at h
  exact h

/-- A product of identical subspaces in the ambient space of tuples. -/
def copies (n : ℕ) (S : Submodule k V) : Submodule k (Fin n → V) :=
  Submodule.pi Set.univ (fun _ => S)

@[simp] theorem mem_copies {n : ℕ} {S : Submodule k V} {v : Fin n → V} :
    v ∈ copies n S ↔ ∀ i, v i ∈ S := by
  simp [copies, Submodule.mem_pi]

theorem rank_copies [FiniteDimensional k V] (n : ℕ) (S : Submodule k V) :
    finrank k (copies n S) = n * finrank k S := by
  let e : copies n S ≃ₗ[k] (Fin n → S) :=
    { toFun := fun x i => ⟨x.val i, (mem_copies.mp x.property) i⟩
      invFun := fun x => ⟨fun i => (x i).val, mem_copies.mpr fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

theorem select_tests [FiniteDimensional k V] {ι : Type*} (r : ι → V →ₗ[k] k)
    (L U : Submodule k V) (hle : L ≤ U)
    (hker : ∀ v ∈ U, (∀ i, r i v = 0) ↔ v ∈ L)
    (n : ℕ) (hr : finrank k U = n + finrank k L) :
    ∃ a : Fin n → ι,
      (∀ v ∈ U, (∀ i, r (a i) v = 0) → v ∈ L) ∧
      ∀ y : Fin n → k, ∃ v ∈ U, ∀ i, r (a i) v = y i := by
  classical
  induction n generalizing U with
  | zero =>
    have he : L = U := Submodule.eq_of_le_of_finrank_eq hle (by simpa using hr.symm)
    refine ⟨Fin.elim0, fun v hv _ => he.symm ▸ hv, fun _ => ⟨0, U.zero_mem, ?_⟩⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    have hx : ∃ v ∈ U, v ∉ L := by
      by_contra! hn
      have he := Submodule.finrank_mono (show U ≤ L from fun v hv => hn v hv)
      omega
    obtain ⟨v, hv, hvl⟩ := hx
    have hh := mt (hker v hv).mp hvl
    obtain ⟨i, hi⟩ := not_forall.mp hh
    have onto (x : k) : ∃ w ∈ U, r i w = x := by
      refine ⟨(x * (r i v)⁻¹) • v, U.smul_mem _ hv, ?_⟩
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi, mul_one]
    have him : U.map (r i) = ⊤ := by
      exact top_unique fun x _ => onto x
    let T := U ⊓ (r i).ker
    have hl : L ≤ T := fun w hw => ⟨hle hw, mem_ker.mpr ((hker w (hle hw)).mpr hw i)⟩
    have ht : finrank k T = n + finrank k L := by
      have he := rank_restrict U (r i)
      rw [him, finrank_top, finrank_self] at he
      unfold T
      omega
    obtain ⟨a, ha, hb⟩ := ih T hl (fun w hw => hker w hw.1) ht
    let b : Fin (n+1) → ι := Fin.cons i a
    refine ⟨b, ?_, ?_⟩
    · intro w hw hz
      apply ha w ⟨hw, mem_ker.mpr (by simpa [b] using hz 0)⟩
      intro j
      simpa [b] using hz j.succ
    · intro y
      obtain ⟨w, hw, hy⟩ := onto (y 0)
      obtain ⟨z, hz, he⟩ := hb (fun j => y j.succ - r (a j) w)
      refine ⟨z + w, U.add_mem hz.1 hw, ?_⟩
      intro j
      refine Fin.cases ?_ (fun m => ?_) j
      · have h0 := mem_ker.mp (show z ∈ (r i).ker from hz.2)
        simp [b, h0, hy]
      · simp [b, he m]

end
end Ihara
