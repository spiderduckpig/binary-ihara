module

public import UnitDistance.Ihara.Genus.Witness
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# A local parameter at a split rational point

If the residue field has two elements, every integral element x has
x² − x divisible by the parameter. A split branch retains the original
Laurent parameter even when the ambient Galois model is larger.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.Ram Curve Six Sites Series LaurentSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

variable {K R E : Type} [Field K] [Field R] [Finite R]

def BinaryPole (v : Place K) : Prop :=
  ∃ b : v.L, 1 < v.ν b ∧ ∀ x : v.L, v.ν x ≤ 1 → v.ν (b * (x^2 - x)) ≤ 1

theorem binaryPole_of_series (v : Place K) (e : R⸨X⸩ ≃+* v.L)
    (hr : Nat.card R = 2) (hv : ∀ y, v.ν (e y) ≤ 1 ↔ val R y ≤ 1) :
    BinaryPole v := by
  let _ := Fintype.ofFinite R
  refine ⟨e ((param R)⁻¹), ?_, ?_⟩
  · rw [← not_le,hv,map_inv₀,not_le]
    exact (one_lt_inv₀ ((val R).pos_iff.mpr (param_ne R))).mpr (param_small R)
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨c,hc⟩ := Red.of_integral ((hv y).mp hx)
    have h₂ : c^2 = c := by
      rw [← hr,Nat.card_eq_fintype_card]
      exact FiniteField.pow_card c
    have he := (hc.pow 2).sub hc
    rw [h₂,sub_self] at he
    rw [← map_pow,← map_sub,← map_mul,hv,mul_comm,← div_eq_mul_inv]
    exact (Red.divisible rfl).mp he

theorem binaryPole_model [CharP R 2] [Field E] [Algebra R⸨X⸩ E]
    [FiniteDimensional R⸨X⸩ E] [IsGalois R⸨X⸩ E]
    (T : IntermediateField R⸨X⸩ E) (loc : K →+* T) (e : R⸨X⸩ ≃ₐ[R⸨X⸩] T)
    (hr : Nat.card R = 2) : BinaryPole (makePlace (order R E) T loc) := by
  apply binaryPole_of_series _ e.toRingEquiv hr
  intro y
  refine (makePlace_iff (order R E) T loc (e y)).trans ?_
  have he : e y = algebraMap R⸨X⸩ T y := e.commutes y
  rw [he]
  exact regular_base_iff y

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i)) (C : Cover (places s M) 2)

theorem splitSimple (hsplit : ∀ j, Subsingleton (M (s.split j)).P)
    (a : SplitIndex s M C) : BinaryPole (poles s M C (splitIndex s M C hsplit a)) := by
  let _ := hsplit a.1
  let i := s.split a.1
  let b := C.splitBranches ⊥ (s.split a.1) a.2
  exact binaryPole_model _ _ (C.splitField ⊥ i (concrete s M i) (rep s M C i b))
    (s.split_card a.1)

end
end UnitDistance.Ihara.Genus
