module

public import Ihara.Difference
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Submodules of the regular function representation

Every nonzero invariant subspace of a finite difference level admits a
one-dimensional trivial quotient. Scalar characters and cocycles are
defined by their equations and local constancy.
-/

namespace Ihara

open Module
noncomputable section
set_option autoImplicit false

variable {k G : Type} [Field k] [Group G]

def Invariant (U : Submodule k (G → k)) : Prop :=
  ∀ g v, v ∈ U → shift k G g v ∈ U

theorem low_invariant (n : ℕ) : Invariant (low k G n) := by
  intro g v hv
  cases n with
  | zero =>
    rw [low, level_zero, Submodule.mem_bot] at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    have hh := level_mono (shift k G) (Nat.le_succ n) ((mem_step _ _ v).mp hv g)
    simpa only [diff_apply,sub_add_cancel] using (low k G (n+1)).add_mem hh hv

structure TrivialQuotient (U : Submodule k (G → k)) where
  proj : (G → k) →ₗ[k] k
  unitVec : G → k
  mem : unitVec ∈ U
  one : proj unitVec = 1
  fixed : ∀ g v, v ∈ U → proj (shift k G g v) = proj v

theorem trivial_quotient {U : Submodule k (G → k)} (hne : U ≠ ⊥)
    {n : ℕ} (hn : U ≤ low k G n) : Nonempty (TrivialQuotient U) := by
  classical
  induction n with
  | zero =>
    rw [low,level_zero] at hn
    exact (hne (bot_unique hn)).elim
  | succ n ih =>
    by_cases hl : U ≤ low k G n
    · exact ih hl
    obtain ⟨x,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hl
    obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
    refine ⟨⟨f,(f x)⁻¹ • x,U.smul_mem _ hx,?_,?_⟩⟩
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hf]
    · intro g v hv
      have he : f (diff (shift k G) g v) ∈ (low k G n).map f :=
        ⟨_,(mem_step _ _ v).mp (hn hv) g,rfl⟩
      rwa [hz,Submodule.mem_bot,diff_apply,map_sub,sub_eq_zero] at he

namespace TrivialQuotient

variable {U : Submodule k (G → k)} (Q : TrivialQuotient U)

def lower : Submodule k (G → k) := U ⊓ Q.proj.ker

theorem lower_le : Q.lower ≤ U := inf_le_left

theorem lower_invariant (hU : Invariant U) : Invariant Q.lower := by
  intro g v hv
  refine ⟨hU g v hv.1, LinearMap.mem_ker.mpr ?_⟩
  rw [Q.fixed g v hv.1]
  exact LinearMap.mem_ker.mp hv.2

theorem dimension [Fintype G] : finrank k U = finrank k Q.lower + 1 := by
  have hs : U.map Q.proj = ⊤ := by
    apply top_unique
    intro c _
    refine ⟨c • Q.unitVec, U.smul_mem c Q.mem, ?_⟩
    rw [map_smul,Q.one,smul_eq_mul,mul_one]
  have h := rank_restrict U Q.proj
  rw [hs,finrank_top,finrank_self,add_comm] at h
  exact h.symm

end TrivialQuotient

/-- Induction through invariant submodules with trivial successive quotients. -/
theorem induction_low [Fintype G] (M : Submodule k (G → k) → Prop)
    (hzero : M ⊥) (hstep : ∀ U, Invariant U → ∀ Q : TrivialQuotient U, M Q.lower → M U)
    {U : Submodule k (G → k)} (hU : Invariant U)
    {n : ℕ} (hn : U ≤ low k G n) : M U := by
  suffices ∀ d : ℕ, ∀ V : Submodule k (G → k), Invariant V → V ≤ low k G n →
      finrank k V < d → M V from this _ U hU hn (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ d ih =>
    intro V hV hv hd
    by_cases hz : V = ⊥
    · rwa [hz]
    obtain ⟨Q⟩ := trivial_quotient hz hv
    refine hstep V hV Q (ih _ (Q.lower_invariant hV) (Q.lower_le.trans hv) ?_)
    rw [Q.dimension] at hd
    omega

variable (k) (H : Type) [Group H] [TopologicalSpace H]

def chars : Submodule k (H → k) where
  carrier := {a | IsLocallyConstant a ∧ ∀ x y, a (x*y) = a x + a y}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨ha.1.comp₂ hb.1 (· + ·), ?_⟩
    intro x y
    simp only [Pi.add_apply,ha.2,hb.2,add_add_add_comm]
  smul_mem' := by
    intro c a ha
    refine ⟨ha.1.comp (c • ·), ?_⟩
    intro x y
    simp only [Pi.smul_apply,ha.2,smul_add]

variable {k H}

def crossed (ρ : H →* G) (U : Submodule k (G → k)) : Submodule k (H → G → k) where
  carrier := {a | IsLocallyConstant a ∧ (∀ x, a x ∈ U) ∧
    ∀ x y, a (x*y) = a x + shift k G (ρ x) (a y)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ => U.zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨ha.1.comp₂ hb.1 (· + ·),fun g => U.add_mem (ha.2.1 g) (hb.2.1 g),?_⟩
    intro x y
    simp only [Pi.add_apply,ha.2.2,hb.2.2,map_add,add_add_add_comm]
  smul_mem' := by
    intro c a ha
    refine ⟨ha.1.comp (c • ·),fun g => U.smul_mem c (ha.2.1 g),?_⟩
    intro x y
    simp only [Pi.smul_apply,ha.2.2,map_smul,smul_add]

namespace TrivialQuotient

variable {U : Submodule k (G → k)} (Q : TrivialQuotient U) (ρ : H →* G)

def incl : crossed ρ Q.lower →ₗ[k] crossed ρ U :=
  Submodule.inclusion (fun _ hv =>
    ⟨hv.1,fun g => (hv.2.1 g).1,hv.2.2⟩)

def onCrossed : crossed ρ U →ₗ[k] chars k H where
  toFun a := ⟨fun x => Q.proj (a.val x), a.property.1.comp Q.proj, by
    intro x y
    simp only [a.property.2.2,map_add,Q.fixed _ _ (a.property.2.1 _)]⟩
  map_add' a b := Subtype.ext (funext fun x => map_add Q.proj (a.val x) (b.val x))
  map_smul' c a := Subtype.ext (funext fun x => map_smul Q.proj c (a.val x))

theorem incl_injective : Function.Injective (Q.incl ρ) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : crossed ρ U => a.val) h)

theorem on_incl (a : crossed ρ Q.lower) : Q.onCrossed ρ (Q.incl ρ a) = 0 := by
  apply Subtype.ext
  funext x
  change Q.proj (a.val x) = 0
  exact LinearMap.mem_ker.mp (a.property.2.1 x).2

theorem exact_middle {a : crossed ρ U} (h : Q.onCrossed ρ a = 0) :
    a ∈ LinearMap.range (Q.incl ρ) := by
  refine ⟨⟨a.val,a.property.1,fun x => ⟨a.property.2.1 x,?_⟩,a.property.2.2⟩,rfl⟩
  have he := congrFun (congrArg Subtype.val h) x
  change Q.proj (a.val x) = 0 at he
  exact LinearMap.mem_ker.mpr he

end TrivialQuotient
end
end Ihara
