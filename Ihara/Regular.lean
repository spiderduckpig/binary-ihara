module

public import Ihara.Absolute
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Henselian

@[expose] public section

/-!
# Regular elements at a place

At a Henselian place with finite residue field the classes of integral
right sides form a space of dimension at most one. Conversely a pole
cannot disappear upon applying the Artin–Schreier endomorphism.
-/

namespace Ihara

open Module Polynomial
noncomputable section
set_option autoImplicit false

structure Regular (p : ℕ) (F : Type) [Fact p.Prime] [Field F] [CharP F p] [Module (ZMod p) F] where
  U : Submodule (ZMod p) F
  one : (1 : F) ∈ U
  wp_iff : ∀ x, Absolute.wp p F x ∈ U ↔ x ∈ U
  line : ZMod p →ₗ[ZMod p] F
  lift : ∀ x ∈ U, ∃ c y, x = line c + Absolute.wp p F y

namespace Regular
open Absolute

variable (p : ℕ) [Fact p.Prime]

/-- The cokernel on the residue field has the same dimension as the kernel. -/
theorem residue_span (k : Type) [Field k] [Finite k] [CharP k p] [Module (ZMod p) k] :
    ∃ b : k, ∀ x : k, ∃ (c : ZMod p) (y : k), x = c • b + wp p k y := by
  let D := (wp p k).toZModLinearMap p
  let i := (ZMod.castHom (m := p) dvd_rfl k).toAddMonoidHom.toZModLinearMap p
  have hk : D.ker ≤ i.range := by
    intro x hx
    have h : x^p - x = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨n,hn⟩ := (mem_bot_iff_intCast p k).mp
      ((Subfield.mem_bot_iff_pow_eq_self k p).mpr (sub_eq_zero.mp h))
    exact ⟨n,(map_intCast (ZMod.castHom (m := p) dvd_rfl k) n).trans hn⟩
  have hr : finrank (ZMod p) D.ker ≤ 1 := by
    simpa using (Submodule.finrank_mono hk).trans (LinearMap.finrank_range_le i)
  have hc : finrank (ZMod p) (k ⧸ D.range) ≤ 1 := by
    have := D.finrank_range_add_finrank_ker
    have := D.range.finrank_quotient_add_finrank
    omega
  obtain ⟨b,hb⟩ := finrank_le_one_iff.mp hc
  obtain ⟨b,rfl⟩ := D.range.mkQ_surjective b
  refine ⟨b,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hb (D.range.mkQ x)
  have hm : x - c • b ∈ D.range := by
    rw [← D.range.ker_mkQ,LinearMap.mem_ker,map_sub,map_smul,hc,sub_self]
  obtain ⟨y,hy⟩ := hm
  exact ⟨c,y,by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hy.symm)⟩

variable (A : Type) [CommRing A] [CharP A p] {k : Type} [Field k] (ρ : A →+* k)

theorem lift_zero [Nontrivial A] [HenselianRing A (RingHom.ker ρ)] {a : A} (ha : ρ a = 0) :
    ∃ z, wp p A z = a := by
  let f : A[X] := X^p - (X + C a)
  have hm : f.Monic := by
    apply monic_X_pow_sub
    rw [degree_X_add_C]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hz : f.eval 0 ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker]
    simp [f,zero_pow (Fact.out : p.Prime).ne_zero,ha]
  have hd : IsUnit (Ideal.Quotient.mk (RingHom.ker ρ) (f.derivative.eval 0)) := by
    simp [f,derivative_X_pow,CharP.cast_eq_zero A p]
  obtain ⟨z,hz,_⟩ := HenselianRing.is_henselian f hm 0 hz hd
  have he : z^p - (z + a) = 0 := by
    simpa only [IsRoot.def,f,eval_sub,eval_pow,eval_X,eval_add,eval_C] using hz
  exact ⟨z,by rw [wp_eq,sub_eq_zero.mp he,add_sub_cancel_left]⟩

variable (F : Type) [Field F] [CharP F p] [Module (ZMod p) F] [Algebra A F]

def integralSpace : Submodule (ZMod p) F :=
  AddSubgroup.toZModSubmodule p (algebraMap A F).range.toAddSubgroup

theorem integral_iff (x : F) : x ∈ integralSpace p A F ↔ ∃ a, algebraMap A F a = x := Iff.rfl

variable [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A F]

theorem integral_wp_iff (x : F) : wp p F x ∈ integralSpace p A F ↔ x ∈ integralSpace p A F := by
  rw [integral_iff,integral_iff,wp_eq]
  constructor
  · rintro ⟨a,ha⟩
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    refine ⟨X^p - (X + C a),monic_X_pow_sub ?_,?_⟩
    · rw [degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    · simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C,ha]
      rw [add_comm x (x^p-x),sub_add_cancel,sub_self]
  · rintro ⟨a,rfl⟩
    exact ⟨a^p-a,by rw [map_sub,map_pow]⟩

variable [Finite k] [CharP k p] [HenselianRing A (RingHom.ker ρ)]

theorem integral_span (hρ : Function.Surjective ρ) :
    ∃ b : F, ∀ x ∈ integralSpace p A F, ∃ (c : ZMod p) (y : F), x = c • b + wp p F y := by
  letI := ZMod.algebra A p
  letI := ZMod.algebra k p
  let f := (algebraMap A F).toAddMonoidHom.toZModLinearMap p
  let r := ρ.toAddMonoidHom.toZModLinearMap p
  obtain ⟨b,hb⟩ := residue_span p k
  obtain ⟨b,rfl⟩ := hρ b
  refine ⟨algebraMap A F b,fun x hx => ?_⟩
  obtain ⟨a,rfl⟩ := (integral_iff p A F x).mp hx
  obtain ⟨c,y,he⟩ := hb (ρ a)
  obtain ⟨y,rfl⟩ := hρ y
  have hc : ρ (c • b) = c • ρ b := map_smul r c b
  have hz : ρ (a - c • b - wp p A y) = 0 := by
    rw [map_sub,map_sub,hc,he,add_sub_cancel_left,wp_eq,wp_eq,map_sub,map_pow,sub_self]
  obtain ⟨z,hz⟩ := lift_zero p A ρ hz
  have hu : a = c • b + wp p A (y+z) := by rw [map_add,hz]; abel
  have he' : algebraMap A F (c • b) = c • algebraMap A F b := map_smul f c b
  exact ⟨c,algebraMap A F (y+z),by rw [hu,map_add,he',wp_eq,wp_eq,map_sub,map_pow]⟩

def ofHenselian (hρ : Function.Surjective ρ) : Regular p F where
  U := integralSpace p A F
  one := (integral_iff p A F _).mpr ⟨1,map_one _⟩
  wp_iff := integral_wp_iff p A F
  line := (LinearMap.id (R := ZMod p) (M := ZMod p)).smulRight
    (integral_span p A ρ F hρ).choose
  lift := (integral_span p A ρ F hρ).choose_spec

end Regular
end
end Ihara
