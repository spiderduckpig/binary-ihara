module

public import UnitDistance.Ihara.EulerTransfer
public import Ihara.IndexChange

@[expose] public section

/-!
# Euler indices under a change of principal parts

On the same ambient space of local vectors compare two surjective maps
to principal parts. The signed difference of the two Euler indices is
the relative index of their kernels, including the change of global
functions regular on both charts.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara.Index Triangular Module LinearMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k A V W U : Type} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

theorem jump_ker {f : A →ₗ[k] W} {n : ℕ} :
    Jump ⊥ (ker f) n ↔ FiniteDimensional k (ker f) ∧ finrank k (ker f) = n :=
  Jump.bot_iff

theorem jump_coker {f : A →ₗ[k] V} {p : V →ₗ[k] W}
    (hp : Function.Surjective p) {n : ℕ} :
    Jump (ker p ⊔ range f) ⊤ n ↔
      FiniteDimensional k (Q (p.comp f)) ∧ finrank k (Q (p.comp f)) = n := by
  have he : (range (p.comp f)).comap p = ker p ⊔ range f := by
    rw [LinearMap.range_comp,Submodule.comap_map_eq,sup_comm]
  rw [← Jump.top_iff,← he]
  exact ⟨fun h => Jump.of_comap p hp (by rwa [Submodule.comap_top]),
    fun h => by simpa only [Submodule.comap_top] using h.comap p hp⟩

theorem change {f : A →ₗ[k] V} {p : V →ₗ[k] W} {q : V →ₗ[k] U}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    {a d : ℤ} (hr : Rel (ker q) (ker p) a) (h : Euler (p.comp f) d) :
    Euler (q.comp f) (d+a) := by
  obtain ⟨L,m,n,hq',hp',rfl⟩ := hr
  obtain ⟨u,v,hu,hv,he⟩ := hq'.change f
  obtain ⟨x,y,hx,hy,hg⟩ := hp'.change f
  rw [← LinearMap.ker_comp] at hu hx
  have hk := (jump_ker.mpr ⟨h.kernel,rfl⟩).rel
  have hc := ((jump_coker (f:=f) hp).mpr ⟨h.coker,rfl⟩).rel
  obtain ⟨j,hj,hj'⟩ := ((hk.trans hx.rel.symm).trans hu.rel).as_jump bot_le
  obtain ⟨l,hl,hl'⟩ := ((hv.rel.symm.trans hy.rel).trans hc).as_jump le_top
  obtain ⟨hk',hjk⟩ := jump_ker.mp hj
  obtain ⟨hc',hlc⟩ := (jump_coker (f:=f) hq).mp hl
  have hd := h.difference
  exact ⟨hk',hc',by omega⟩

theorem multiple {f : A →ₗ[k] V} {d : ℤ} (h : Euler f d) (J : Type) [Fintype J] :
    Euler (LinearMap.piMap (fun _ : J => f)) (Fintype.card J * d) := by
  classical
  let g := LinearMap.piMap (fun _ : J => f)
  have hker : ker g = Submodule.pi Set.univ (fun _ : J => ker f) := by
    ext x
    exact ⟨fun hx i _ => congrFun (mem_ker.mp hx) i,fun hx => funext fun i => hx i trivial⟩
  have hrange : range g = Submodule.pi Set.univ (fun _ : J => range f) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩ i _
      exact ⟨a i,rfl⟩
    · intro hx
      choose a ha using fun i => (show ∃ y, f y = x i from hx i trivial)
      exact ⟨a,funext ha⟩
  have hbot : Submodule.pi Set.univ (fun _ : J => (⊥ : Submodule k A)) = ⊥ := by
    ext x
    exact ⟨fun hx => funext fun i => hx i trivial,fun hx i _ => congrFun (show x = 0 from hx) i⟩
  have hk := Jump.pi (fun _ : J => (jump_ker (f:=f)).mpr ⟨h.kernel,rfl⟩)
  have hc := Jump.pi (fun _ : J =>
    (Jump.top_iff (A:=range f)).mpr ⟨h.coker,rfl⟩)
  rw [hbot,← hker] at hk
  rw [Submodule.pi_top,← hrange] at hc
  obtain ⟨hK,hk'⟩ := Jump.bot_iff.mp hk
  obtain ⟨hQ,hc'⟩ := Jump.top_iff.mp hc
  refine ⟨hK,hQ,?_⟩
  change (finrank k ((J → V) ⧸ range g) : ℤ) - finrank k (ker g) = _
  rw [hc',hk',← h.difference]
  simp [mul_sub]

theorem unique {f : A →ₗ[k] V} {d d' : ℤ} (h : Euler f d) (h' : Euler f d') :
    d = d' := h.difference.symm.trans h'.difference

end
end UnitDistance.Ihara.Genus
