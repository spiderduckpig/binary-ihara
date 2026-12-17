module

public import Ihara.Places
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.AdicCompletion.Completeness

@[expose] public section

/-!
# Local data over Laurent series

The regular lattice consists exactly of the embedded power series.
Evaluation at zero is surjective and the kernel is the defining ideal
of the adic topology.
-/

namespace Ihara.Laurent
noncomputable section
set_option autoImplicit false
open PowerSeries LaurentSeries

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]

scoped instance powerChar [CharP k p] : CharP k⟦X⟧ p :=
  charP_of_injective_ringHom (PowerSeries.C (R := k)).injective p

scoped instance seriesChar [CharP k p] : CharP k⸨X⸩ p :=
  charP_of_injective_algebraMap (algebraMap k k⸨X⸩).injective p

scoped instance seriesBase [CharP k p] : Algebra (ZMod p) k⸨X⸩ := ZMod.algebra _ p

theorem constant_ker :
    RingHom.ker (constantCoeff (R := k)) = Ideal.span ({X} : Set k⟦X⟧) := by
  ext f
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,X_dvd_iff]

theorem henselian : HenselianRing k⟦X⟧ (RingHom.ker (constantCoeff (R := k))) := by
  rw [constant_ker]
  infer_instance

variable [CharP k p] [Finite k]

def regular : Regular p k⸨X⸩ := by
  let _ := henselian k
  exact Regular.ofHenselian p k⟦X⟧ constantCoeff k⸨X⸩ (fun x => ⟨C x,constantCoeff_C x⟩)

theorem regular_iff (x : k⸨X⸩) :
    x ∈ (regular p k).U ↔ ∃ f : k⟦X⟧, algebraMap k⟦X⟧ k⸨X⸩ f = x := Iff.rfl

variable {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (loc : K →+* k⸨X⸩) {P : Type} [Group P]

abbrev place (e : Gal(SeparableClosure k⸨X⸩/k⸨X⸩) →* P) (he : Function.Surjective e)
    (hc : IsLocallyConstant e) : PlaceData p K Ω P where
  F := k⸨X⸩
  Ψ := SeparableClosure k⸨X⸩
  square := Square.extend loc
  regular := regular p k
  e := e
  onto := he
  lc := hc

abbrev split : PlaceData p K Ω Unit :=
  place p k Ω loc 1 (fun x => ⟨1,Subsingleton.elim _ x⟩)
    (IsLocallyConstant.iff_eventually_eq _ |>.mpr fun _ => Filter.Eventually.of_forall fun _ => rfl)

end
end Ihara.Laurent
