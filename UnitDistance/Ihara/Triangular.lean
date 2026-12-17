module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

/-!
# The change of genus in a quadratic step

Project away the first coefficient and the residue obstructions. On both
the first and last coefficient the principal-parts map is f. The middle
component records the residue of the second coefficient at ramified places.
The only correction is the dimension of the old kernel. The ambient
affine function and principal-parts spaces may both be infinite.
-/
namespace UnitDistance.Ihara.Triangular
open LinearMap Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {k A V R : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup V] [Module k V] [AddCommGroup R] [Module k R]
    (f : A →ₗ[k] V) (l : A →ₗ[k] V) (m : A →ₗ[k] R)

/-- The map in coordinates on the larger field. -/
def step : A × A →ₗ[k] (V × R) × V where
  toFun p := ((f p.1 + l p.2,m p.2),f p.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
    rw [add_add_add_comm (f x.1)]
  map_smul' c x := by simp [smul_add]

abbrev Q := V ⧸ LinearMap.range f
abbrev Q' := ((V × R) × V) ⧸ LinearMap.range (step f l m)

def tailMap : Q' f l m →ₗ[k] Q f :=
  (LinearMap.range (step f l m)).liftQ
    ((LinearMap.range f).mkQ.comp (LinearMap.snd k (V × R) V)) (by
      rintro _ ⟨⟨a,b⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,rfl⟩)

theorem tail_apply (u : (V × R) × V) :
    tailMap f l m ((LinearMap.range (step f l m)).mkQ u) =
      (LinearMap.range f).mkQ u.2 := rfl

theorem tail_surjective : Function.Surjective (tailMap f l m) := by
  intro x
  obtain ⟨y,rfl⟩ := (LinearMap.range f).mkQ_surjective x
  exact ⟨(LinearMap.range (step f l m)).mkQ (0,y),rfl⟩

variable (s : Q f →ₗ[k] V) (hs : (LinearMap.range f).mkQ.comp s = LinearMap.id)

def headMap : Q f × R →ₗ[k] Q' f l m where
  toFun u := (LinearMap.range (step f l m)).mkQ ((s u.1,u.2),0)
  map_add' x y := by
    rw [← map_add]
    simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,add_zero]
  map_smul' c x := by
    rw [← map_smul]
    simp

def obstruction : LinearMap.ker f →ₗ[k] Q f × R :=
  (((LinearMap.range f).mkQ.comp l).prod m).domRestrict (LinearMap.ker f)

include hs

theorem head_exact : LinearMap.ker (headMap f l m s) = LinearMap.range (obstruction f l m) := by
  ext u
  constructor
  · intro hu
    have hmem : ((s u.1,u.2),0) ∈ LinearMap.range (step f l m) :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hu)
    obtain ⟨⟨a,b⟩,he⟩ := hmem
    change ((f a + l b,m b),f b) = ((s u.1,u.2),0) at he
    obtain ⟨hp,hb⟩ := Prod.mk.inj he
    obtain ⟨ha,hm⟩ := Prod.mk.inj hp
    refine ⟨⟨b,hb⟩,Prod.ext ?_ hm⟩
    change (LinearMap.range f).mkQ (l b) = u.1
    have h0 : (LinearMap.range f).mkQ (f a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
    have he' := congrArg (LinearMap.range f).mkQ ha
    rw [map_add,h0,zero_add,show (LinearMap.range f).mkQ (s u.1) = u.1 from
      LinearMap.congr_fun hs u.1] at he'
    exact he'
  · rintro ⟨⟨b,hb⟩,rfl⟩
    let x := (LinearMap.range f).mkQ (l b)
    have hmem : s x - l b ∈ LinearMap.range f := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (LinearMap.range f).mkQ _ = 0
      rw [map_sub,show (LinearMap.range f).mkQ (s x) = x from LinearMap.congr_fun hs x]
      exact sub_self _
    obtain ⟨a,ha⟩ := hmem
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨(a,b),?_⟩
    change ((f a + l b,m b),f b) = ((s x,m b),0)
    rw [ha,sub_add_cancel,show f b = 0 from hb]

theorem tail_exact : LinearMap.ker (tailMap f l m) = LinearMap.range (headMap f l m s) := by
  ext u
  constructor
  · intro hu
    obtain ⟨⟨⟨x,r⟩,y⟩,rfl⟩ := (LinearMap.range (step f l m)).mkQ_surjective u
    have hy : y ∈ LinearMap.range f := (Submodule.Quotient.mk_eq_zero _).mp
      (LinearMap.mem_ker.mp hu)
    obtain ⟨b,rfl⟩ := hy
    let t := (LinearMap.range f).mkQ (x - l b)
    have hmem : x - l b - s t ∈ LinearMap.range f := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (LinearMap.range f).mkQ _ = 0
      rw [map_sub,show (LinearMap.range f).mkQ (s t) = t from LinearMap.congr_fun hs t]
      exact sub_self _
    obtain ⟨a,ha⟩ := hmem
    refine ⟨(t,r-m b),?_⟩
    change (LinearMap.range (step f l m)).mkQ ((s t,r-m b),0) =
      (LinearMap.range (step f l m)).mkQ ((x,r),f b)
    symm
    rw [← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨(a,b),?_⟩
    change ((f a + l b,m b),f b) = ((x-s t,r-(r-m b)),f b - 0)
    rw [ha,sub_sub_cancel,sub_zero]
    congr 2
    abel
  · rintro ⟨⟨a,r⟩,rfl⟩
    exact (show (LinearMap.range f).mkQ 0 = 0 from map_zero _)

omit hs in
theorem injective_obstruction
    (h : ∀ a b, step f l m (a,b) = 0 → b = 0) :
    Function.Injective (obstruction f l m) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  rintro ⟨b,hb⟩ h0
  have he := LinearMap.mem_ker.mp h0
  have hmem : l b ∈ LinearMap.range f :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst he)
  obtain ⟨a,ha⟩ := hmem
  apply Subtype.ext
  apply h (-a) b
  have hm : m b = 0 := congrArg Prod.snd he
  change ((f (-a)+l b,m b),f b) = ((0,0),0)
  rw [map_neg,ha,neg_add_cancel,hm,show f b = 0 from hb]

omit hs in
theorem index_formula [FiniteDimensional k (Q f)] [FiniteDimensional k R]
    [FiniteDimensional k (LinearMap.ker f)]
    (h : ∀ a b, step f l m (a,b) = 0 → b = 0) :
    FiniteDimensional k (Q' f l m) ∧
    finrank k (Q' f l m) + finrank k (LinearMap.ker f) =
      2 * finrank k (Q f) + finrank k R := by
  obtain ⟨r,hr⟩ := (LinearMap.range f).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range f).range_mkQ
  have hh := head_exact f l m r hr
  have ht := tail_exact f l m r hr
  have hs' := tail_surjective f l m
  letI : FiniteDimensional k (Q' f l m) := Module.Finite.of_exact
    (LinearMap.exact_iff.mpr ht) hs'
  have h1 := (headMap f l m r).finrank_range_add_finrank_ker
  rw [hh,LinearMap.finrank_range_of_inj (injective_obstruction f l m h),
    Module.finrank_prod] at h1
  have h2 := (tailMap f l m).finrank_range_add_finrank_ker
  rw [ht,LinearMap.range_eq_top.mpr hs',finrank_top] at h2
  exact ⟨inferInstance,by omega⟩

end
end UnitDistance.Ihara.Triangular
