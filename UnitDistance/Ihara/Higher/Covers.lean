module

public import UnitDistance.Ihara.Higher.Marked
public import UnitDistance.Ihara.Sites.Chart

@[expose] public section

/-!
# From local models to arbitrarily large geometric covers

The index of a wild site is its degree over the binary field. Other poles
receive unramified cyclic models of order above the stopping threshold.
The marked rational sites are required to split completely.
-/
namespace UnitDistance.Ihara.Higher
open Six
open _root_.Ihara
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 750000

def LocalData (k R : Type) [Field k] [Field R] (N m : ℕ) (t b gain : ℚ) : Prop :=
  ∃ W : Sites.Model R, W.b = b ∧ ∃ M : Model k W.P, Supplies M N m t gain

variable {k S : Type} [Field k] [Algebra (ZMod 2) k] [CharP k 2]
  {f : S → ℕ} [Fintype S] {n g₀ : ℕ} (s : SeedData S f n g₀)

theorem covers {N m : ℕ} (hn : N ≤ m)
    {t : ℚ} (ht : 0 < t) (ht' : t < 1) (b gain : S → ℚ)
    (hs : 1 + (Fintype.card S + (n-1) : ℕ) * t ≤ ∑ i, gain i)
    (hw : ∀ j, LocalData k (s.R (s.wild j)) N m t (b j) (gain j)) :
    ∃ W : ∀ j, Sites.Model (s.R (s.wild j)),
      (∀ j, (W j).b = b j) ∧
      ∃ C : Cover (Sites.assignment s W (N+1)) 2, N < Nat.card C.G := by
  unfold LocalData at hw
  choose W hW hM using hw
  choose M hM using hM
  refine ⟨W,hW,?_⟩
  letI : Fintype (Sites.Aux s) := Fintype.ofFinite _
  let : CompactSpace (Sites.Γ s) := Sites.compact s
  let : ∀ i, CompactSpace ((Sites.assignment s W (N+1)).H i) :=
    Sites.compact_local (Sites.chart s) (Sites.models s W (N+1))
  have hr : N < 2^(N+1) := (show N ≤ 2*N by omega).trans_lt (Sites.large N)
  exact Marked.cover (n:=n) (S:=S) (J:=Sites.Aux s) (k:=k)
    (P:=fun i => (Sites.models s W (N+1) i).P) (Sites.assignment s W (N+1)) M hn hr
    (fun _ => inferInstanceAs (IsCyclic (Sites.Cyclic (N+1))))
    (fun _ => Sites.cyclic_card (N+1)) (Sites.chart_loss s W (N+1)) (Sites.scalarH2 s)
    ht ht' gain hs hM

end
end UnitDistance.Ihara.Higher
