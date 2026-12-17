module

public import UnitDistance.Ihara.Eight.KernelLead
public import UnitDistance.Ihara.Eight.Conjugate

@[expose] public section

/-!
# Exact kernels at one weight

Commute the indicated lower operator with the isolated row operator.
Discard the zero terms above each edge, then use the inverse formula
on the remaining interval. The resulting scalar multiple of the row
lies in the span of its predecessors at every precision.
-/

namespace UnitDistance.Ihara.Eight
open Three Three.Operators KernelSum
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

variable {K B ι : Type} [Field K] [Ring B] [CharP B 2] [Algebra K B]
    {F : Flag K B} {x : ℕ → B} {D : ℕ → ℕ → ι → B} {S i k b v m : ℕ}
variable (h : Laws F x D S) (hk : k ≤ i)
    (hb : cut.a*2^i + 2*S < cut.b*b)
    (hd : k < i → 2^(k+1) ∣ b) (he : k = i → b = 3*2^i)
    (hf : Ranks.Filtered F) (hmv : m ≤ v) (hv : v ≤ k) (hS : S < 2^(k-v))
include h hk hb hd he hf hmv hv hS

theorem kernel_lift : ∃ z : B, z-initial (back x k) v m ∈ F (v+m+4) ∧
    z • D i (b+2^k) ∈ earlier K D S i (b+2^k) := by
  let a := k-v+m
  have ha : a ≤ k := by unfold a; omega
  have hm : m ≤ a := by unfold a; omega
  have hs : S < 2^a :=
    hS.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))
  have hp (z u : ℕ) (hu : 3*2^a ≤ u) : entry x (2^a) z u = 0 := by
    apply h.pole
    unfold aboveCut
    have hh := Nat.mul_le_mul_right (2^a) cut.hi
    rw [Nat.succ_mul,Nat.mul_comm 3 cut.b,Nat.mul_assoc cut.b] at hh
    have ht := Nat.mul_le_mul_left cut.b hu
    omega
  refine ⟨multiplier x b k a m,?_,?_⟩
  · have h₀ := lead hf h.letter ha hm b
    rwa [show k-a+m=v by unfold a; omega,show k-a+2*m+4=v+m+4 by unfold a; omega] at h₀
  · exact action (isolate_stable K D S i _) ha hp
      (fun _ hu => isolate_high h hk hb hu) (fun _ hn => isolate h hk hb hd he hn)
      (isolate_kernel h hk hb hd he ha (point_ge b k a m))

theorem kernel_initial (q d : ℕ) :
    Admits F (earlier K D S i (b+2^k)) (D i (b+2^k)) d q (v+m+3) (initial (back x k) v m) := by
  obtain ⟨z,hz,hrow⟩ := kernel_lift h hk hb hd he hf hmv hv hS
  exact ⟨initial_filtered hf (x:=back x k) (fun _ => h.letter _) v m,
    z,hz,Submodule.mem_sup_left hrow⟩

end
end UnitDistance.Ihara.Eight
