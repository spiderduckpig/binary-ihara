module

public import UnitDistance.Ihara.Reduction

@[expose] public section

/-!
# From residue interpolation to all principal parts

A common element of order one and simultaneous residue lifts suffice.
The initial higher-order terms of the chosen lifts can be arbitrary.
-/
namespace UnitDistance.Ihara.Series
open LaurentSeries Curve Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {I E K : Type} [Field E] [Field K] [CharP K 2]

theorem clear {e : E →+* K⸨X⸩} {p : E} (hp : val K (e p) = val K (param K))
    (x : K⸨X⸩) : ∀ᶠ n : ℕ in atTop, val K ((e p)^n * x) ≤ 1 := by
  have hh : (place e).Pole p⁻¹ := by
    apply pole
    rw [map_inv₀,map_inv₀,hp]
    exact one_lt_inv₀ ((val K).pos_iff.mpr (param_ne K)) |>.mpr (param_small K)
  have hv := hh.clear x
  rw [inv_inv] at hv
  exact hv

structure Approx (f : I → E →+* K⸨X⸩) (p : E) : Prop where
  uniform : ∀ i, val K (f i p) = val K (param K)
  onto : ∀ r : I → K, ∃ z : E, ∀ i, Red (f i z) (r i)

namespace Approx
variable {f : I → E →+* K⸨X⸩} {p : E} (h : Approx f p)
include h

theorem digit (x : I → K⸨X⸩) (hx : ∀ i, val K (x i) ≤ 1) :
    ∃ z : E, ∀ i, Red (x i - f i z) 0 := by
  choose r hr using fun i => Red.of_integral (hx i)
  obtain ⟨z,hz⟩ := h.onto r
  exact ⟨z,fun i => by simpa only [sub_self] using (hr i).sub (hz i)⟩

theorem finite_approx (n : ℕ) (x : I → K⸨X⸩)
    (hx : ∀ i, val K (f i p ^ n * x i) ≤ 1) :
    ∃ z : E, ∀ i, val K (x i - f i z) ≤ 1 := by
  induction n generalizing x with
  | zero =>
    exact ⟨0,fun i => by simpa using hx i⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := h.digit (fun i => f i p ^ (n+1) * x i) hx
    let u := z / p^(n+1)
    have hb (i : I) : val K (f i p ^ n * (x i - f i u)) ≤ 1 := by
      apply (Red.cancel (h.uniform i)).mp
      have hp : f i p ≠ 0 := (val K).ne_zero_iff.mp
        ((h.uniform i).trans_ne ((val K).ne_zero_iff.mpr (param_ne K)))
      rw [← mul_assoc,← pow_succ',mul_sub,show u = z / p^(n+1) from rfl,map_div₀,map_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ hp)]
      exact hz i
    obtain ⟨v,hv⟩ := ih (fun i => x i - f i u) hb
    exact ⟨u+v,fun i => by rw [map_add,← sub_sub]; exact hv i⟩

theorem dense [Finite I] (x : I → K⸨X⸩) : ∃ z : E, ∀ i, val K (x i - f i z) ≤ 1 := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i, val K (f i p ^ n * x i) ≤ 1 :=
    eventually_all.mpr fun i => clear (h.uniform i) _
  obtain ⟨n,hn⟩ := he.exists
  exact h.finite_approx n x hn

theorem onto_parts [Algebra (ZMod 2) E] [Finite I] :
    Function.Surjective (Place.read (fun i => place (f i))) := by
  intro x
  choose y hy using fun i => (place (f i)).B.mkQ_surjective (x i)
  obtain ⟨z,hz⟩ := h.dense y
  refine ⟨z,funext fun i => ?_⟩
  rw [Place.read_apply,← hy i]
  exact ((place (f i)).part_eq _ _).mpr (by rw [← Valuation.map_sub_swap]; exact hz i)

end Approx
end
end UnitDistance.Ihara.Series
