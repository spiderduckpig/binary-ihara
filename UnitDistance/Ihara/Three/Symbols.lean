module

public import UnitDistance.Ihara.Three.Symbols.Slots
public import UnitDistance.Ihara.Three.Symbols.Fourth
public import UnitDistance.Ihara.Three.Ladder
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! A PBW frame containing the prescribed twelve primitives at the
actual lifts of the three consecutive letters. The degree-five bracket
with the double commutator is controlled by one-factor terms. -/
namespace UnitDistance.Ihara.Three.Symbols
open UnitDistance.BinaryTower GroupAugmentation
open DirectGrowth Bill.PBW
open UnitDistance.Ihara.Symbols (Initial ladder_spans)
open Module
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 3000
noncomputable section

variable {K P : Type} [Field K] [Group P]

/-- The square-free ordered monomials of the frame form a basis
over the original coefficient field. -/
theorem basis (T : Delays.Frame (power K P)) :
    ∃ b : Basis ↥T.S.powerset K (A K P), ∀ u, b u = T.term u.val := by
  let b : Basis ↥T.S.powerset K (A K P) :=
    basisOfTopLeSpanOfCardEqFinrank (fun u => mon T.y (order u.val))
      (ladder_spans T.ladder).ge (by rw [Fintype.card_coe,T.card])
  refine ⟨b,fun u => ?_⟩
  exact congrFun
    (show ⇑b = fun u => mon T.y (order u.val) from
      coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) u

/-- A commutator has one primitive factor in its initial degree. -/
theorem lower_singletons (T : Delays.Frame (power K P)) (d : ℕ) (hd : 0 < d) :
    lower (operations K (A K P) T.y) T.w T.S 1 d 2 ≤
      power K P (d+1) ⊔ Submodule.span K
        {z | ∃ i ∈ T.S, T.w i = d ∧ z = T.y i} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,⟨ha,hf⟩,rfl⟩
  rw [op_one]
  rcases hf with hh|⟨hh,hl⟩
  · have ht := T.ladder.word (fun ha hb => mul_mem_add K P ha hb) (by trivial) l ha
    exact Submodule.mem_sup_left (power_antitone K P (Nat.succ_le_of_lt hh) ht)
  cases l with
  | nil =>
    simp [wt] at hh
    omega
  | cons i l =>
    cases l with
    | nil =>
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      exact ⟨i,ha i (by simp),by simpa [wt] using hh.symm,by simp [mon]⟩
    | cons j l => simp at hl

variable [Algebra (ZMod 2) K] [Finite P]

theorem complete (hp : IsPGroup 2 P) {a b c : A K P}
    (h : Initial 12 degree (slot a b c)) :
    ∃ T : Delays.Frame (power K P), Adapted T a b c := by
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨y,w,S,first,ladder,card⟩ := h.complete hp
  let T : Delays.Frame (power K P) := ⟨y,w,S,ladder,card⟩
  refine ⟨T,fun i hi => (first i hi).1,fun i hi => (first i hi).2.1,
    fun i hi => (first i hi).2.2,?_⟩
  have h₂ := first 2 (by decide)
  have h₉ := first 9 (by decide)
  have hc := ladder.comm 2 h₂.1 9 h₉.1
  rw [h₂.2.1,h₉.2.1,h₂.2.2,h₉.2.2] at hc
  exact lower_singletons T 5 (by decide) hc

def consecutive (n : ℕ) (i : Fin 3) : Fin 8 := Presentation.Cycling.idx 6 (n+6*i.val)

theorem consecutive_inj (n : ℕ) : Function.Injective (consecutive n) := by
  intro i j h
  have he : (n+6*i.val)%7 = (n+6*j.val)%7 := congrArg Fin.val h
  apply Fin.ext
  omega

variable [CharP K 2] {N L r : ℕ}

/-- Only precision four is needed for this part of the local argument. -/
theorem adapted_of_cut {C : High.Cut} (hc : 11*C.b ≤ 4*C.a)
    (hp : IsPGroup 2 P) (hn : 4 ≤ N)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 C N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 C N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1) (seq x n 2) :=
  complete hp (independent (quartic_constraints 6 (2^r) hc hn) hp x hx v hv
    (consecutive_inj n))

theorem adapted_cut (hp : IsPGroup 2 P) (hn : 12 ≤ N) (_hle : N ≤ L) (_hr : L < 2^r)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 cut N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 cut N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1) (seq x n 2) :=
  adapted_of_cut (C:=cut) (by decide +kernel) hp (by omega) x hx v hv n

theorem adapted_four (hp : IsPGroup 2 P) (hn : 4 ≤ N) (hle : N ≤ L)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 (near L) N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 (near L) N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1) (seq x n 2) := by
  have hc : 11*(near L).b ≤ 4*(near L).a := by
    change 11*2^(L+1) ≤ 4*(3*2^(L+1)-1)
    have h : 4 ≤ 2^(L+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ L+1 by omega)
    omega
  exact adapted_of_cut hc hp hn x hx v hv n

theorem adapted (hp : IsPGroup 2 P) (hn : 12 ≤ N) (hle : N ≤ L) (_hr : L < 2^r)
    (x : Fin 8 → A K P) (hx : ∀ i, x i ∈ power K P 1)
    (v : A K P →ₐ[K] Space K 6 (near L) N r)
    (hv : ∀ i, v (x i) = singleLetter K 6 (near L) N r i) (n : ℕ) :
    ∃ T : Delays.Frame (power K P), Adapted T (seq x n 0) (seq x n 1) (seq x n 2) :=
  adapted_four hp (by omega) hle x hx v hv n

end
end UnitDistance.Ihara.Three.Symbols
