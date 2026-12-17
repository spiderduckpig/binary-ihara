module

public import UnitDistance.BinaryTower.DiagonalLift

@[expose] public section

/-! Choose vectors and duals one augmentation layer at a time.
We only extend functionals on the quotient, preserving their order. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {U G : Type} [Group U] [Group G] {d e : ℕ}

theorem pair [Fintype U] (i : ℕ) :
    ∃ (e : ℕ) (a : Fin e → A k U) (φ : Fin e → Form U),
      e = layer U i ∧ (∀ r, a r ∈ power k U i) ∧
      (∀ j, power k U (i+1) ≤ LinearMap.ker (φ j)) ∧
      ∀ j r, φ j (a r) = if j = r then 1 else 0 := by
  let T := power k U i
  let V := power k U (i+1)
  let X := T.map V.mkQ
  let e := finrank k X
  let b := Module.finBasis k X
  have h (j : Fin e) : ∃ a ∈ T, V.mkQ a = X.subtype (b j) := (b j).property
  choose a ha ha' using h
  choose ψ hψ using (fun j : Fin e => LinearMap.exists_extend (b.coord j))
  refine ⟨e,a,fun j => (ψ j).comp V.mkQ,?_,ha,?_,?_⟩
  · have hh := SixGrowth.rank_map T V.mkQ
    rw [Submodule.ker_mkQ,inf_eq_right.mpr (show V ≤ T from power_succ_le k U i)] at hh
    change finrank k (T.map V.mkQ) = finrank k T - finrank k V
    exact (Nat.eq_sub_of_add_eq hh)
  · intro j x hx
    change ψ j (V.mkQ x) = 0
    rw [show V.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]
  · intro j r
    change ψ j (V.mkQ (a r)) = _
    rw [ha',← LinearMap.comp_apply,hψ,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]

def slice (d : ℕ) (G : Type) [Group G] (f : U →* G) (L : Submodule k (Vec d U))
    (i : ℕ) : Submodule k (Grid d U G) where
  carrier := {z | z ∈ bundle f ⊤ L ∧ ∀ φ : Form U, power k U i ≤ LinearMap.ker φ → z φ = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun φ hφ => by
    rw [LinearMap.add_apply,hx.2 φ hφ,hy.2 φ hφ,add_zero]⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1,fun φ hφ => by
    rw [LinearMap.smul_apply,hx.2 φ hφ,smul_zero]⟩

theorem slice_le (f : U →* G) (L : Submodule k (Vec d U)) (i : ℕ) :
    slice d G f L (i+1) ≤ slice d G f L i :=
  fun _ hz => ⟨hz.1,fun φ hφ => hz.2 φ ((power_succ_le k U i).trans hφ)⟩

def sample (φ : Fin e → Form U) (W : Submodule k (Vec d G)) :
    Grid d U G →ₗ[k] (Fin e → Vec d G ⧸ W) where
  toFun z j := W.mkQ (z (φ j))
  map_add' _ _ := by funext j; exact map_add W.mkQ _ _
  map_smul' _ _ := by funext j; exact map_smul W.mkQ _ _

def copies {X : Type} [AddCommGroup X] [Module k X] (e : ℕ) (S : Submodule k X) :=
  Submodule.pi (Set.univ : Set (Fin e)) (fun _ => S)

def unpack {X : Type} [AddCommGroup X] [Module k X] (e : ℕ) (S : Submodule k X) :
    copies e S ≃ₗ[k] (Fin e → S) where
  toFun a i := ⟨a.val i,a.property i trivial⟩
  invFun v := ⟨fun i => v i,fun i _ => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copies_rank {X : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (e : ℕ) (S : Submodule k X) :
    finrank k (copies e S) = e*finrank k S := by
  rw [(unpack e S).finrank_eq,finrank_pi_fintype]
  simp

end
end UnitDistance.BinaryTower.Induce
