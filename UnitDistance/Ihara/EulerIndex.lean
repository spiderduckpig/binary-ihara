module

public import UnitDistance.Ihara.PrincipalStep

@[expose] public section

/-!
# Euler characteristic without an intermediate constant-field hypothesis

Counting kernels along with cokernels allows quadratic steps to be
composed before proving the constant-field assertion for the final field.
-/
namespace UnitDistance.Ihara.Triangular
open Module LinearMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {k A V R : Type} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup R] [Module k R]
  (f : A →ₗ[k] V) (l : A →ₗ[k] V) (m : A →ₗ[k] R)

structure Euler (f : A →ₗ[k] V) (n : ℤ) : Prop where
  kernel : FiniteDimensional k (ker f)
  coker : FiniteDimensional k (Q f)
  difference : (finrank k (Q f) : ℤ) - finrank k (ker f) = n

def includeFirst : ker f →ₗ[k] ker (step f l m) :=
  (LinearMap.inl k A A).comp (ker f).subtype |>.codRestrict _ (by
    intro a
    change ((f a.val + l 0,m 0),f 0) = ((0,0),0)
    rw [mem_ker.mp a.property,map_zero,map_zero,map_zero,add_zero])

def projectLast : ker (step f l m) →ₗ[k] ker f :=
  (LinearMap.snd k A A).comp (ker (step f l m)).subtype |>.codRestrict _ (by
    intro z
    exact congrArg Prod.snd (mem_ker.mp z.property))

theorem first_injective : Function.Injective (includeFirst f l m) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun z : ker (step f l m) => z.val.1) hab)

theorem first_exact : ker (projectLast f l m) = range (includeFirst f l m) := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hab⟩ := z
    have hb : b = 0 := congrArg Subtype.val (mem_ker.mp hz)
    subst b
    have ha : f a + l 0 = 0 := congrArg (fun z => z.1.1) (mem_ker.mp hab)
    rw [map_zero,add_zero] at ha
    exact ⟨⟨a,ha⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact mem_ker.mpr (Subtype.ext rfl)

theorem last_exact : range (projectLast f l m) = ker (obstruction f l m) := by
  ext z
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩,rfl⟩
    have hm : m b = 0 := congrArg (fun z => z.1.2) (mem_ker.mp h)
    have ha : f a + l b = 0 := congrArg (fun z => z.1.1) (mem_ker.mp h)
    apply mem_ker.mpr
    refine Prod.ext ?_ hm
    change (range f).mkQ (l b) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-a,by rw [map_neg,neg_eq_of_add_eq_zero_right ha]⟩
  · intro hz
    have he := mem_ker.mp hz
    obtain ⟨a,ha⟩ : l z.val ∈ range f := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst he)
    have hm : m z.val = 0 := congrArg Prod.snd he
    refine ⟨⟨(-a,z.val),?_⟩,Subtype.ext rfl⟩
    change ((f (-a)+l z.val,m z.val),f z.val) = ((0,0),0)
    rw [map_neg,ha,neg_add_cancel,hm,mem_ker.mp z.property]

theorem euler_step {n : ℤ} (h : Euler f n) [FiniteDimensional k R] :
    Euler (step f l m) (2*n + finrank k R) := by
  letI := h.kernel
  letI := h.coker
  have he := first_exact f l m
  have hl := last_exact f l m
  letI : FiniteDimensional k (ker (step f l m)) := by
    let g := (projectLast f l m).rangeRestrict
    have hg : ker g = range (includeFirst f l m) := by
      rw [← he]
      ext z
      exact ⟨fun h => congrArg Subtype.val (mem_ker.mp h),fun h => Subtype.ext (mem_ker.mp h)⟩
    have hs : Function.Surjective g := by
      rintro ⟨_,z,rfl⟩
      exact ⟨z,rfl⟩
    exact Module.Finite.of_exact (LinearMap.exact_iff.mpr hg) hs
  obtain ⟨r,hr⟩ := (range f).mkQ.exists_rightInverse_of_surjective (range f).range_mkQ
  have hh := head_exact f l m r hr
  have ht := tail_exact f l m r hr
  have hs := tail_surjective f l m
  letI : FiniteDimensional k (Q' f l m) :=
    Module.Finite.of_exact (LinearMap.exact_iff.mpr ht) hs
  have h1 := (headMap f l m r).finrank_range_add_finrank_ker
  rw [hh,Module.finrank_prod] at h1
  have h2 := (tailMap f l m).finrank_range_add_finrank_ker
  rw [ht,LinearMap.range_eq_top.mpr hs,finrank_top] at h2
  have h3 := (projectLast f l m).finrank_range_add_finrank_ker
  rw [hl,he,LinearMap.finrank_range_of_inj (first_injective f l m)] at h3
  have h4 := (obstruction f l m).finrank_range_add_finrank_ker
  have h5 := h.difference
  refine ⟨inferInstance,inferInstance,?_⟩
  change (finrank k (Q' f l m) : ℤ) - _ = _
  omega

end
end UnitDistance.Ihara.Triangular
