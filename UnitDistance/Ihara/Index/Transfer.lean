module

public import UnitDistance.Ihara.Index.Coefficients
public import Ihara.PrincipalParts

@[expose] public section

/-!
# The restriction index after extending scalars

A finite family of local requests over the larger field is contained in
the span of a finite family of scalar requests. Extend a matching for
the latter and impose the original requests by a pullback. This keeps
the kernel directions that contribute to the index.
-/

namespace UnitDistance.Ihara.Index

open Module
open _root_.Ihara
noncomputable section
set_option autoImplicit false

variable {F k : Type} [Field F] [Field k]

/-- Restricting the request space leaves the loss estimate unchanged,
even when the map parametrizing the requests has a kernel. -/
private theorem pullback {A B : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {m j c : ℕ} {f : A →ₗ[k] B}
    {b : Params k m →ₗ[k] B} {g : Params k j →ₗ[k] B}
    (h : Nonempty (Matching f g c)) (hle : b.range ≤ g.range) :
    Nonempty (Matching f b c) := by
  obtain ⟨u⟩ := h
  obtain ⟨s,hs⟩ := section_on_range g
  let W := Params k u.n × Params k m
  let x : W →ₗ[k] Params k u.n := LinearMap.fst k _ _
  let y : W →ₗ[k] Params k m := LinearMap.snd k _ _
  let q := u.y.comp x - (s.comp b).comp y
  refine matching_by_two_tests (u.x.comp x) y q ⊥ ?_ ?_ ?_
  · simp only [W,finrank_prod,dim_params,finrank_bot]
    have := u.enough
    omega
  · intro v hv
    change u.y (x v) - s (b (y v)) = 0 at hv
    rw [Submodule.mem_bot,sub_eq_zero,LinearMap.comp_apply,u.agrees,sub_eq_zero.mp hv]
    exact hs _ (hle ⟨_,rfl⟩)
  · intro v hv hx hy
    change u.y (x v) - s (b (y v)) = 0 at hv
    rw [hy,map_zero,map_zero,sub_zero] at hv
    exact Prod.ext (u.faithful (x v) hx hv) hy

variable {Γ I : Type} [Group Γ] [TopologicalSpace Γ]
    {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

private def mapChar (f : F →+ k) (a : chars F Γ) : chars k Γ :=
  ⟨fun x => f (a.val x),a.property.1.comp f,by
    intro x y
    simp only [a.property.2,map_add]⟩

private def extendChar (k : Type) [Field k] [Algebra F k] (a : chars F Γ) : chars k Γ :=
  mapChar (algebraMap F k).toAddMonoidHom a

private def extendFamily (k : Type) [Field k] [Algebra F k]
    (v : ∀ i, chars F (H i)) : ∀ i, chars k (H i) :=
  fun i => extendChar k (v i)

/-- Collect the coordinate characters of all basis requests into one test. -/
private theorem finite_requests (F : Type) [Field F] [Algebra F k]
    [Finite I] [∀ i, CompactSpace (H i)] {m : ℕ}
    (b : Params k m →ₗ[k] (∀ i, chars k (H i))) :
    ∃ (j : ℕ) (v : Fin j → ∀ i, chars F (H i)),
      b.range ≤ (Fintype.linearCombination k (fun t => extendFamily k (v t))).range := by
  let e := Pi.basisFun k (Fin m)
  let S : Set k := ⋃ t, ⋃ i, Set.range (b (e t) i).val
  have hS : S.Finite := Set.finite_iUnion fun t =>
    Set.finite_iUnion fun i => (b (e t) i).property.1.range_finite
  obtain ⟨n,u,l,hu⟩ := coordinates F hS
  let a (t : Fin m) (d : Fin n) (i : I) : chars F (H i) :=
    mapChar (l d).toAddMonoidHom (b (e t) i)
  let E := Fintype.equivFin (Fin m × Fin n)
  let v := fun z => a (E.symm z).1 (E.symm z).2
  refine ⟨_,v,?_⟩
  let R := (Fintype.linearCombination k (fun z => extendFamily k (v z))).range
  have ha (t : Fin m) (d : Fin n) : extendFamily k (a t d) ∈ R := by
    refine ⟨Pi.single (E (t,d)) 1,?_⟩
    rw [Fintype.linearCombination_apply_single,one_smul]
    simp only [v,Equiv.symm_apply_apply]
  have he (t : Fin m) : b (e t) ∈ R := by
    have heq : (∑ d, u d • extendFamily k (a t d)) = b (e t) := by
      funext i
      apply Subtype.ext
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,Submodule.coe_sum,Submodule.coe_smul,smul_eq_mul]
      exact hu _ (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨i,Set.mem_range_self x⟩⟩)
    rw [← heq]
    exact R.sum_mem fun d _ => R.smul_mem _ (ha t d)
  rintro _ ⟨w,rfl⟩
  rw [← e.sum_repr w,map_sum]
  refine R.sum_mem fun t _ => ?_
  rw [map_smul]
  exact R.smul_mem _ (he t)

variable [Algebra F k]

private theorem extendFamily_comb (k : Type) [Field k] [Algebra F k] {j : ℕ}
    (v : Fin j → ∀ i, chars F (H i)) (w : Params F j) :
    extendFamily k (Fintype.linearCombination F v w) =
      Fintype.linearCombination k (fun t => extendFamily k (v t))
        (fun t => algebraMap F k (w t)) := by
  funext i
  apply Subtype.ext
  funext g
  change algebraMap F k ((Fintype.linearCombination F v w i).val g) = _
  simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul,smul_eq_mul,map_sum,map_mul]
  rfl

/-- A relation with coefficients in the larger field yields a relation
in each scalar coordinate. -/
private theorem project_sum {n : ℕ} (w : Params k n) (l : k →ₗ[F] F) (v : Fin n → F)
    (h : ∑ i, w i * algebraMap F k (v i) = 0) :
    ∑ i, l (w i) * v i = 0 := by
  have he := congrArg l h
  rw [map_sum,map_zero] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (w i),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

variable {r : ∀ i, H i →* Γ} {hr : ∀ i, Continuous (r i)}

/-- Extend every column of the matching. Projecting arbitrary relations
back to the ground field proves joint injectivity of the two maps. -/
private theorem extend_matching (k : Type) [Field k] [Algebra F k] {j c : ℕ}
    (v : Fin j → ∀ i, chars F (H i))
    (h : Nonempty (Matching (resScalar F r hr) (Fintype.linearCombination F v) c)) :
    Nonempty (Matching (resScalar k r hr)
      (Fintype.linearCombination k (fun t => extendFamily k (v t))) c) := by
  obtain ⟨u⟩ := h
  let e := Pi.basisFun F (Fin u.n)
  let X := fun i => extendChar k (u.x (e i))
  let Y := fun i t => algebraMap F k (u.y (e i) t)
  refine ⟨⟨u.n,u.enough,Fintype.linearCombination k X,Fintype.linearCombination k Y,?_,?_⟩⟩
  · intro w
    rw [Fintype.linearCombination_apply k X,Fintype.linearCombination_apply k Y,
      map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul]
    refine congrArg (w i • ·) ?_
    change extendFamily k (resScalar F r hr (u.x (e i))) = _
    rw [u.agrees]
    exact extendFamily_comb k v (u.y (e i))
  · intro w hx hy
    have hw (l : k →ₗ[F] F) : (fun i => l (w i)) = (0 : Params F u.n) := by
      apply u.faithful
      · apply Subtype.ext
        funext g
        rw [← e.sum_repr (fun i => l (w i)),map_sum]
        have he := congrArg (fun a : chars k Γ => a.val g) hx
        simp only [e,Pi.basisFun_repr,Fintype.linearCombination_apply,map_smul,
          Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at he ⊢
        exact project_sum w l (fun i => (u.x (e i)).val g) he
      · funext t
        rw [← e.sum_repr (fun i => l (w i)),map_sum]
        have he := congrFun hy t
        simp only [e,Pi.basisFun_repr,Fintype.linearCombination_apply,map_smul,
          Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
        exact project_sum w l (fun i => u.y (e i) t) he
    funext i
    exact (forall_dual_apply_eq_zero_iff F (w i)).mp fun l => congrFun (hw l) i

/-- The scalar restriction index bound ascends a field extension. Only the
local groups need to be compact. -/
theorem loss_baseChange (k : Type) [Field k] [Algebra F k]
    [Finite I] [∀ i, CompactSpace (H i)] {c : ℕ}
    (h : Loss c (resScalar F r hr)) : Loss c (resScalar k r hr) := by
  intro m b
  obtain ⟨j,v,hv⟩ := finite_requests F b
  exact pullback (extend_matching k v (h j _)) hv

theorem loss (k : Type) [Field k] [Algebra (ZMod 2) k]
    [Finite I] [∀ i, CompactSpace (H i)] {c : ℕ}
    (h : Loss c (resScalar (ZMod 2) r hr)) : Loss c (resScalar k r hr) :=
  loss_baseChange k h

end
end UnitDistance.Ihara.Index
