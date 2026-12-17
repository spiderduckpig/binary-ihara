module

public import UnitDistance.Ihara.Ranks.Top
public import UnitDistance.Ihara.Ranks.Columns
public import UnitDistance.Ihara.High.Cycling

@[expose] public section

/-!
# Cyclic row images for the larger breaks

The derivative at low precision agrees with a cyclic translate at
high precision. All odd numerators remain separate, even when several
lie over one Taylor index.
-/
namespace UnitDistance.Ihara.High
open UnitDistance.BinaryTower.Presentation (Free X eval level down)
open UnitDistance.BinaryTower.Presentation.Cycling (equation orb_weight clock)
open Ranks (Filtered row D raw column translate row_factor turn_free D_mul D_product
  adapt_free clock_period map_D)
open High.Cycling (constraints)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {B : Type} [Ring B] [Algebra (ZMod 2) B] {K : Type} [Field K] [Algebra K B]
    {F : ℕ → Submodule K B} {d L r j m N : ℕ} {C : Cut} {x : Fin (d+2) → B}

theorem equation_mem (d r s : ℕ) (_ha : label C L j m) :
    equation d X (2^r) L s j m ∈ level X (weight j m) := by
  let _ : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free (Fin (d+2)))).injective 2
  exact scale_depth (orb_weight X (2^r)) s L j m

theorem translate_degree (hf : Filtered F) (hx : ∀ i, x i ∈ F 1)
    (ha : label C L j m) (r s : ℕ) (i : Fin (d+2)) :
    translate d L r x s j m i ∈ F (weight j m - 1) := by
  have hh := equation_mem d r s ha
  have hw := at_least_three ha
  exact hf.D_mem hx (n:=weight j m - 1)
    (by rwa [show weight j m - 1 + 1 = weight j m by omega]) i

theorem translate_turn (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : label C L j m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+(d+1)) j m i =
      clock x ^ (2^r-1) * translate d L r x s j m i := by
  have he := h0 _ (.inr ⟨s,j,m,ha,rfl⟩)
  have hp := down X ((show 1 ≤ 3 by decide).trans (at_least_three ha)) (equation_mem d r s ha)
  have hu : eval (0 : Fin (d+2) → ZMod 2) (clock X) = 1 := by simp [clock]
  have hu' : eval x (clock X) = clock x := by simp [clock]
  rw [translate,translate,hf.D_eq hl hx (turn_free d hr s j m),D_mul,map_mul,he,mul_zero,
    zero_mul,zero_add,hu,one_smul,D_product _ _ hp,map_pow,hu']

theorem translate_shift (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : label C L j m) (s a : ℕ) (i : Fin (d+2)) :
    translate d L r x (s+a*(d+1)) j m i =
      (clock x ^ (2^r-1))^a * translate d L r x s j m i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,translate_turn hf hl hx hr h0 ha,ih,pow_succ',mul_assoc]

theorem translate_mod (hf : Filtered F) (hl : F L = ⊥)
    (hx : ∀ i, x i ∈ F 1) (hr : L < 2^r)
    (h0 : ∀ p ∈ constraints d C L (2^r), eval x p = 0)
    (ha : label C L j m) (s : ℕ) (i : Fin (d+2)) :
    translate d L r x s j m i =
      (clock x ^ (2^r-1))^(s/(d+1)) * translate d L r x (s%(d+1)) j m i := by
  have h := translate_shift hf hl hx hr h0 ha (s%(d+1)) (s/(d+1)) i
  rw [Nat.mul_comm (s/(d+1)),Nat.mod_add_div] at h
  exact h

theorem row_shift_eq (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hr : N < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (ha : label C N j m) (s a : ℕ) :
    row K (translate d N r x (s+a*(d+1)) j m) =
      row K (translate d N r x s j m) := by
  have hu := clock_period hf hn hx hr
  refine le_antisymm (row_factor (translate_shift hf hn hx hr h0 ha s a))
    (row_factor (a:=clock x ^ a) ?_)
  intro i
  rw [translate_shift hf hn hx hr h0 ha,← mul_assoc,← pow_mul,← pow_add]
  have h : a + (2^r-1)*a = 2^r*a := by
    have h₁ : (2^r-1 : ℕ).succ = 2^r := by omega
    rw [Nat.add_comm,← Nat.succ_mul,h₁]
  rw [h,pow_mul,hu,one_pow,one_mul]

theorem translate_adapt (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (ha : label C L j m) (s r : ℕ) :
    translate d L r x s j m = translate d N r x (L-N+s) j m :=
  hf.D_eq hn hx (adapt_free d _ hL (label_pos ha) s j)

variable {S : Finset (ℕ × ℕ)}

theorem raw_columns (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (hS : ∀ j m, (j,m) ∈ S ↔ label C L j m) :
    raw K x (constraints d C N (2^r)) = ⨆ c : Fin (d+1) × ↥S, row K (column d L r x c) := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rcases hp with h | ⟨s,j,m,ha,rfl⟩
    · rw [hf.D_zero hn hx h]; exact bot_le
    let w := s + L*(d+1) - (L-N)
    have hw : L-N+w = s + L*(d+1) := by
      have hh : L ≤ L * (d+1) := Nat.le_mul_of_pos_right L (Nat.succ_pos d)
      unfold w
      omega
    have hb := label_mono hL ha
    refine le_iSup_of_le
      ((⟨w%(d+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,⟨(j,m),(hS j m).mpr hb⟩) :
        Fin (d+1) × ↥S) ?_
    change row K (translate d N r x s j m) ≤ row K (translate d L r x (w%(d+1)) j m)
    have he := row_shift_eq hf hn hx (hL.trans_lt hr) h0 ha (L-N+w%(d+1)) (w/(d+1))
    rw [Nat.add_assoc,Nat.mul_comm (w/(d+1)),Nat.mod_add_div,hw] at he
    rw [translate_adapt hf hn hx hL hb,← he,row_shift_eq hf hn hx (hL.trans_lt hr) h0 ha]
  · refine iSup_le ?_
    rintro ⟨s,⟨⟨j,m⟩,hp⟩⟩
    have ha := (hS j m).mp hp
    change row K (translate d L r x s.val j m) ≤ _
    by_cases hb : label C N j m
    · rw [translate_adapt hf hn hx hL ha]
      exact le_iSup_of_le (equation d X (2^r) N (L-N+s.val) j m)
        (le_iSup_of_le (show _ ∈ constraints d C N (2^r) from
          .inr ⟨L-N+s.val,j,m,hb,rfl⟩) le_rfl)
    rw [translate,hf.D_zero hn hx (down X (deep_label ha hb) (equation_mem d r s.val ha))]
    exact bot_le

theorem image_rows {A : Type} [Ring A] [Algebra (ZMod 2) A] [Algebra K A]
    (ρ : A →ₐ[K] B) {z : Fin (d+2) → A} (hz : ∀ i, ρ (z i) = x i)
    (hf : Filtered F) (hn : F N = ⊥) (hx : ∀ i, x i ∈ F 1)
    (hL : N ≤ L) (hr : L < 2^r) (h0 : ∀ p ∈ constraints d C N (2^r), eval x p = 0)
    (hS : ∀ j m, (j,m) ∈ S ↔ label C L j m) :
    (⨆ p ∈ constraints d C N (2^r), row K (D x p)) =
      ⨆ c : Fin (d+1) × ↥S, row K (ρ ∘ column d L r z c) := by
  refine (raw_columns hf hn hx hL hr h0 hS).trans ?_
  apply iSup_congr
  intro c
  have he : ρ.toRingHom ∘ z = x := funext hz
  apply congrArg (row K)
  rw [column,translate,← he,map_D]
  rfl

end
end UnitDistance.Ihara.High
