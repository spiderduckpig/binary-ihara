module

public import UnitDistance.Ihara.Eight.Companion
public import UnitDistance.Ihara.Three.Back

@[expose] public section

/-!
# Companion initials on consecutive folded letters

Conjugating a letter changes it by a term one degree deeper. This
preserves every lifting witness whose leading product only uses the
available nonnegative indices.
-/
namespace UnitDistance.Ihara.Eight
open Three Three.Operators
set_option autoImplicit false
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B] [Algebra (ZMod 2) B]
    {F : Flag K B} {x : Fin 8 → B} {D : ℕ → ℕ → ι → B}
    {S i k k₀ t b p q r : ℕ}

theorem Admits.of_diff {R : Submodule K (ι → B)} {v : ι → B} {d n : ℕ} {z z' : B}
    (h : Admits F R v d q n z) (hf : Ranks.Filtered F) (hz : z-z' ∈ F (n+1)) :
    Admits F R v d q n z' := by
  obtain ⟨ha,u,hu,hv⟩ := h
  refine ⟨?_,u,?_,hv⟩
  · have hh := (F n).sub_mem ha (hf.anti (Nat.le_succ _) hz)
    rwa [sub_sub_cancel] at hh
  · have hh := (F (n+1)).add_mem hu hz
    rwa [sub_add_sub_cancel] at hh

variable (h : Laws F (revOrbit r x) D S) (hf : Ranks.Filtered F) (hx : ∀ j, x j ∈ F 1)
    (hki : k ≤ i) (hk : 10 ≤ k) (hs : 2*S < 2^(k-10)) (hp : p ≤ 9)
    (hb : cut.a*2^i + cut.b*2^(k-p) + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
include h hf hx hki hk hs hp hb hd he

theorem initial_short_seq (hq : 1 ≤ q) (hkt : k = k₀ + 7*t) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k))
      (High.weight i (b-2*2^k)+3+Prices.bonus p) q (Prices.stage p q)
      (initialP (seq x k₀) (Prices.stage p q)) :=
  (initial_short h hf hki hk hs hp hb hd he hq).of_diff hf
    (back_P hf hx r hkt ((Prices.stage_le p q).trans (by omega)))

theorem initial_dead_seq (q : ℕ) (hkt : k = k₀ + 7*t) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k))
      (High.weight i (b-2*2^k)+3+Prices.bonus p) q (p+1)
      (initialP (seq x k₀) (p+1)) :=
  (initial_dead h hf hki hk hs hp hb hd he q).of_diff hf (back_P hf hx r hkt (by omega))

end
end UnitDistance.Ihara.Eight
