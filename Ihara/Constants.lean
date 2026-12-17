module

public import Ihara.Embedding
public import Ihara.Regular

@[expose] public section

/-!
# Detecting constants at a marked point

On a chart omitting every rational point, evaluation need not be defined
on its affine ring. A single completion in which 1 has no Artin–Schreier
primitive suffices. The functional on the affine ring is then linear.
-/

namespace Ihara

noncomputable section
set_option autoImplicit false

open Absolute

variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [CharP O p] [Module (ZMod p) O]

def constants : ZMod p →ₗ[ZMod p] O :=
  (ZMod.castHom (m := p) dvd_rfl O).toAddMonoidHom.toZModLinearMap p

theorem constants_nat (n : ℕ) : constants p O n = n :=
  map_natCast (ZMod.castHom (m := p) dvd_rfl O) n

theorem constant_detector (L : O →ₗ[ZMod p] O) (h : ∀ z, L z ≠ 1) :
    ∃ ev : O →ₗ[ZMod p] ZMod p, (∀ c, ev (constants p O c) = c) ∧ ∀ z, ev (L z) = 0 := by
  let f := L.range.mkQ.comp (constants p O)
  have hk : f.ker = ⊥ := by
    apply bot_unique
    intro c hc
    apply (Submodule.mem_bot _).mpr
    by_contra h0
    have ho : (1 : ZMod p) ∈ f.ker := by
      simpa only [smul_eq_mul,inv_mul_cancel₀ h0] using f.ker.smul_mem c⁻¹ hc
    have hh : constants p O 1 ∈ L.range :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp ho)
    have hu : constants p O 1 = 1 := map_one (ZMod.castHom (m := p) dvd_rfl O)
    obtain ⟨z,hz⟩ := hh
    exact h z (hz.trans hu)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hk
  refine ⟨g.comp L.range.mkQ,fun c => LinearMap.congr_fun hg c,fun z => ?_⟩
  have hz : L.range.mkQ (L z) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩
  rw [LinearMap.comp_apply,hz,map_zero]

variable (F : Type) [Field F] [CharP F p] [Module (ZMod p) F]

theorem Regular.constants_mem (U : Regular p F) (n : ℕ) : (n : F) ∈ U.U := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact U.U.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact U.U.add_mem ih U.one

/-- No need to evaluate an arbitrary affine function at a pole. -/
theorem no_primitive (A : Type) [CommRing A] [CharP A p] [Algebra A F]
    [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A F] (r : A →+* ZMod p) :
    ∀ z, wp p F z ≠ 1 := by
  intro z hz
  have hu : wp p F z ∈ Regular.integralSpace p A F := by
    rw [hz,Regular.integral_iff]
    exact ⟨1,map_one _⟩
  obtain ⟨a,rfl⟩ := (Regular.integral_iff p A F z).mp ((Regular.integral_wp_iff p A F z).mp hu)
  have he : a^p - a = 1 := by
    apply IsFractionRing.injective A F
    rw [map_sub,map_pow,map_one]
    exact hz
  have hh := congrArg r he
  rw [map_sub,map_pow,map_one,ZMod.pow_card,sub_self] at hh
  exact zero_ne_one hh

end
end Ihara
