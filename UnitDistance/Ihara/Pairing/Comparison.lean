module

public import UnitDistance.Ihara.Pairing.Windows
public import UnitDistance.Ihara.Pairing.Multiplier

@[expose] public section

/-!
# A rational bound for enlargement of the tuple lattice

For D = p/q use a single multiplier u clearing poles up to D.
The q successive preimages of an enlargement under multiplication
by u all contribute the same jump. They fit inside the enlargement
by the base monomial of exponent p.
-/

namespace UnitDistance.Ihara.Pairing
open _root_.Ihara _root_.Ihara.Ram _root_.Ihara.Index LaurentSeries HahnSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k : Type} [Field k]

/-- Repeated copies of a jump in the preimage filtration. -/
theorem repeated {V : Type} [AddCommGroup V] [Module k V]
    {A B C : Submodule k V} {m n : ℕ} (h : Jump A B m)
    (f : Module.End k V) (hf : Function.Surjective f)
    (hB : B ≤ A.comap f) (hC : Jump A C n)
    (q : ℕ) (hc : A.comap (f ^ q) ≤ C) : q*m ≤ n := by
  have stable (j : ℕ) : A ≤ A.comap (f ^ j) := by
    induction j with
    | zero => rw [pow_zero]; exact fun _ hx => hx
    | succ j ih =>
      rw [pow_succ']
      exact fun _ hx => hB (h.le (ih hx))
  induction q generalizing C n with
  | zero => simp
  | succ q ih =>
    have hg : Function.Surjective (f ^ q) := by
      rw [Module.End.coe_pow]
      exact hf.iterate q
    have j := h.comap _ hg
    have hu : B.comap (f ^ q) ≤ C := by
      rw [pow_succ'] at hc
      exact fun _ hx => hc (hB hx)
    obtain ⟨i,_,hi,hrest,he⟩ := hC.split (stable q) (j.le.trans hu)
    obtain ⟨_,_,hj,_,hd⟩ := hrest.split j.le hu
    have he' := hj.unique j
    have hk := ih hi le_rfl
    rw [Nat.succ_mul]
    omega

section
variable {E G T ι : Type} [Field E] [Algebra k⸨X⸩ E]
    [Group G] [MulAction G T]
    (r : Gal(E/k⸨X⸩) →* G)
    (A : (ι → k⸨X⸩) ≃ₗ[k⸨X⸩] Tuples.space r T) (u : Tuples.space r T)

def multiply : Module.End k⸨X⸩ (ι → k⸨X⸩) :=
  (A.symm.toLinearMap.comp (LinearMap.mulLeft k⸨X⸩ u)).comp A.toLinearMap

theorem multiply_apply (z : ι → k⸨X⸩) (t : T) :
    (A (multiply r A u z)).val t = u.val t * (A z).val t := by
  change (A (A.symm (u * A z))).val t = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem multiply_power (q : ℕ) (z : ι → k⸨X⸩) (t : T) :
    (A (((onConstants (multiply r A u) : Module.End k (ι → k⸨X⸩)) ^ q) z)).val t =
      u.val t ^ q * (A z).val t := by
  induction q with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ q ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc, ← ih]
    exact multiply_apply r A u _ t

variable [Fintype ι]

theorem multiply_onto (hu : ∀ t, u.val t ≠ 0) :
    Function.Surjective (onConstants (multiply r A u)) := by
  change Function.Surjective (multiply r A u)
  apply LinearMap.surjective_of_injective
  intro x y h
  apply A.injective
  apply Subtype.ext
  funext t
  apply mul_left_cancel₀ (hu t)
  rw [← multiply_apply, ← multiply_apply, h]

variable [FiniteDimensional k⸨X⸩ E] [IsGalois k⸨X⸩ E] {D : ℚ}

omit [Fintype ι] in
theorem power_le_shift (hu : ∀ t, u.val t ≠ 0 ∧ (order k E).v (u.val t) ≤ D)
    {q p : ℕ} (hp : (q : ℚ) * D = p) :
    (lattice r A).comap ((onConstants (multiply r A u) : Module.End k (ι → k⸨X⸩)) ^ q) ≤
      (lattice r A).comap (shift k ι p) := by
  intro z hz
  rw [Submodule.mem_comap, mem_lattice] at hz ⊢
  intro t
  specialize hz t
  rw [multiply_power] at hz
  rw [shift_apply, slot_smul]
  by_cases h : (A z).val t = 0
  · rw [h, mul_zero]
    exact (order k E).zero_bound _
  have hh := (order k E).atLeast_zero.mp hz
  rw [OrderFn.mul _ (pow_ne_zero q (hu t).1) h, OrderFn.pow] at hh
  have hv := mul_le_mul_of_nonneg_left (hu t).2 (Nat.cast_nonneg (α := ℚ) q)
  rw [hp] at hv
  apply (order k E).atLeast_zero.mpr
  rw [OrderFn.mul _ ((map_ne_zero_iff _ (algebraMap k⸨X⸩ E).injective).mpr
    (single_ne_zero one_ne_zero)) h, order_base, order_single one_ne_zero, Int.cast_natCast]
  exact hh.trans (add_le_add hv le_rfl)

theorem bound_enlargement (hD : 0 ≤ D) {a : ℤ}
    (ha : Rel (lattice r A) (standard k ι) a)
    {U : Submodule k (ι → k⸨X⸩)} {m : ℕ} (h : Jump (lattice r A) U m)
    (hz : ∀ z ∈ U, ∀ t, (order k E).AtLeast (-D) ((A z).val t)) :
    (m : ℚ) ≤ (Fintype.card ι : ℚ) * D := by
  let p := D.num.natAbs
  let q := D.den
  have hq : 0 < (q : ℚ) := by unfold q; exact_mod_cast D.den_pos
  have hp : (q : ℚ) * D = p := by
    unfold p
    rw [← Int.cast_natCast D.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hD), mul_comm]
    exact ((div_eq_iff hq.ne').mp D.num_div_den).symm
  obtain ⟨v,hv,hm⟩ := tuple_multiplier r T hD
  let f : Module.End k (ι → k⸨X⸩) := onConstants (multiply r A v)
  have hf : Function.Surjective f := multiply_onto r A v fun t => (hv t).1
  have hU : U ≤ (lattice r A).comap f := by
    intro z hzu
    rw [Submodule.mem_comap, mem_lattice]
    intro t
    change (order k E).AtLeast 0 ((A (multiply r A v z)).val t)
    rw [multiply_apply]
    exact hm _ (hz z hzu) t
  have hl : lattice r A ≤ (lattice r A).comap (shift k ι p) := by
    intro z hza
    rw [Submodule.mem_comap, shift_apply]
    exact smul_mem_lattice r A hza (by rw [order_single one_ne_zero]; exact Int.natCast_nonneg p)
  obtain ⟨n,hn,he⟩ := (shift_index ha p).as_jump hl
  have e : n = Fintype.card ι * p := by omega
  subst n
  have hle := repeated h f hf hU hn q (power_le_shift r A v hv hp)
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [mul_left_comm (q : ℚ) _ D, hp]
  exact_mod_cast hle

end

end
end UnitDistance.Ihara.Pairing
