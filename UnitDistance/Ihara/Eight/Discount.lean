module

public import UnitDistance.Ihara.Eight.Data
public import UnitDistance.Ihara.Three.Discount.Generators

@[expose] public section

/-!
# Generators of a chain of delayed coefficient ideals

At position `v` the factor already appended on the right is
`initialP z v`. Pulling the target back along that product keeps the
position of each square or iterated bracket explicit. The criterion
works at any bound on the number of brackets, including no bound
other than the number of preceding letters.
-/

namespace UnitDistance.Ihara.Eight
open Three
open Three.Discount (pull right_iff pull_deep pull_left ideal_iff)
set_option autoImplicit false
noncomputable section

variable {K B : Type} [Field K] [Ring B] [Algebra K B] {F U : Flag K B}

/-- At position `v`, allow up to `M` brackets. -/
def sideWith (F : Flag K B) (z : ℕ → B) (M v : ℕ) : Flag K B :=
  ⨆ m ≤ min v M, ideal F (m+2) (iter z v m)

def chainWith (F : Flag K B) (z : ℕ → B) (M v : ℕ) : ℕ → Flag K B
  | 0 => F
  | 1 => ideal F 1 (z v)
  | q+2 => right F (chainWith F z M (v+1) (q+1) ⊔ sideWith F z M v) 1 (z v)

theorem chainWith_three (F : Flag K B) (z : ℕ → B) (v q : ℕ) :
    chainWith F z 3 v q = chain F z v q := by
  induction q generalizing v with
  | zero => rfl
  | succ q ih =>
    cases q with
    | zero => rfl
    | succ n =>
      rw [chainWith,chain,ih]
      rfl

namespace Discount

theorem pull_zero (U : Flag K B) (z : ℕ → B) : pull U 0 (initialP z 0) = U := by
  funext n
  ext x
  change x * initialP z 0 ∈ U (n+0) ↔ x ∈ U n
  simp [initialP]

theorem pull_succ (U : Flag K B) (z : ℕ → B) (v : ℕ) :
    pull U (v+1) (initialP z (v+1)) = pull (pull U v (initialP z v)) 1 (z v) := by
  funext n
  ext x
  change x * initialP z (v+1) ∈ U (n+(v+1)) ↔ x * z v * initialP z v ∈ U (n+1+v)
  rw [initialP,mul_assoc,show n+1+v = n+(v+1) by omega]

/-- The preimage need not be contained in the current filtration layer.
Closure on the left and containment of the next layer suffice. -/
theorem pull_spec (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) (v : ℕ) :
    (∀ j, F (j+1) ≤ pull U v (initialP z v) j) ∧ Left F (pull U v (initialP z v)) := by
  induction v with
  | zero =>
    rw [pull_zero]
    exact ⟨fun j => (hu j).1,hl⟩
  | succ v ih =>
    rw [pull_succ]
    exact ⟨pull_deep hf ih.1 (hz v),pull_left ih.2 _⟩

theorem side_iff (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) (M v : ℕ) :
    sideWith F z M v ≤ pull U (v+1) (initialP z (v+1)) ↔
      ∀ m ≤ min v M, initial z v m ∈ U (v+m+3) := by
  obtain ⟨hd,hl'⟩ := pull_spec hf hu hl z hz (v+1)
  simp only [sideWith,iSup_le_iff,ideal_iff hf hd hl']
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  change initial z v m ∈ U (m+2+(v+1)) ↔ _
  rw [show m+2+(v+1) = v+m+3 by omega]

/-- The remaining segment starts at `v` and has `n+1` positions.
Only positions strictly before the final one contribute side ideals. -/
theorem segment_iff (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) (M v n : ℕ) :
    chainWith F z M v (n+1) ≤ pull U v (initialP z v) ↔
      initialP z (v+n+1) ∈ U (v+n+1) ∧
      ∀ j, v ≤ j → j+1 < v+n+1 → ∀ m ≤ min j M, initial z j m ∈ U (j+m+3) := by
  induction n generalizing v with
  | zero =>
    obtain ⟨hd,hl'⟩ := pull_spec hf hu hl z hz v
    rw [chainWith,ideal_iff hf hd hl']
    change initialP z (v+1) ∈ U (1+v) ↔ _
    rw [Nat.add_comm 1 v]
    exact ⟨fun h => ⟨h,fun _ _ _ => False.elim (by omega)⟩,And.left⟩
  | succ n ih =>
    have hd := (pull_spec hf hu hl z hz v).1
    rw [chainWith,right_iff hd,← pull_succ,sup_le_iff,ih (v+1),side_iff hf hu hl z hz M v,
      show v+1+n = v+n.succ by omega]
    constructor
    · rintro ⟨⟨hp,hs⟩,hv⟩
      refine ⟨hp,fun j hj hq => ?_⟩
      by_cases he : j = v
      · subst j
        exact hv
      exact hs j (by omega) hq
    rintro ⟨hp,hs⟩
    exact ⟨⟨hp,fun j hj hq => hs j (by omega) hq⟩,hs v le_rfl (by omega)⟩

end Discount

theorem discountWith_iff (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) (M : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    chainWith F z M 0 q ≤ U ↔ initialP z q ∈ U q ∧
      ∀ v, v+1 < q → ∀ m ≤ min v M, initial z v m ∈ U (v+m+3) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simpa [Discount.pull_zero] using Discount.segment_iff hf hu hl z hz M 0 n

theorem discountWith (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) (M : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (hP : initialP z q ∈ U q)
    (hZ : ∀ v, v+1 < q → ∀ m ≤ min v M, initial z v m ∈ U (v+m+3)) :
    chainWith F z M 0 q ≤ U :=
  (discountWith_iff hf hu hl z hz M hq).mpr ⟨hP,hZ⟩

/-- At length `q`, the cutoff `q` permits every available bracket. -/
theorem discount_all_iff (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) {q : ℕ} (hq : 1 ≤ q) :
    chainWith F z q 0 q ≤ U ↔ initialP z q ∈ U q ∧
      ∀ v, v+1 < q → ∀ m ≤ v, initial z v m ∈ U (v+m+3) := by
  rw [discountWith_iff hf hu hl z hz q hq]
  refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => ?_
  rw [min_eq_left (by omega : v ≤ q)]

theorem discount_iff (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) {q : ℕ} (hq : 1 ≤ q) :
    chain F z 0 q ≤ U ↔ initialP z q ∈ U q ∧
      ∀ v, v+1 < q → ∀ m ≤ min v 3, initial z v m ∈ U (v+m+3) := by
  rw [← chainWith_three]
  exact discountWith_iff hf hu hl z hz 3 hq

theorem discount (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) {q : ℕ} (hq : 1 ≤ q)
    (hP : initialP z q ∈ U q)
    (hZ : ∀ v, v+1 < q → ∀ m ≤ min v 3, initial z v m ∈ U (v+m+3)) :
    chain F z 0 q ≤ U :=
  (discount_iff hf hu hl z hz hq).mpr ⟨hP,hZ⟩

/-- In the kernel indexing, the square comes from position `r-1`
and the right string has length `r+m`. The position in the chain is
therefore `v = r+m-1`. Keeping `r` positive also handles delay one. -/
theorem kernel_iff (U : Flag K B) (z : ℕ → B) (M q : ℕ) :
    (∀ v, v+1 < q → ∀ m ≤ min v M, initial z v m ∈ U (v+m+3)) ↔
      ∀ r m, 1 ≤ r → m ≤ M → r+m < q →
        iter z (r+m-1) m * initialP z (r+m) ∈ U (r+2*m+2) := by
  constructor
  · intro h r m hr hm hq
    have hx := h (r+m-1) (by omega) m (by omega)
    rw [initial,show r+m-1+1 = r+m by omega,
      show r+m-1+m+3 = r+2*m+2 by omega] at hx
    exact hx
  intro h v hv m hm
  have hx := h (v+1-m) m (by omega) (by omega) (by omega)
  rw [show v+1-m+2*m+2 = v+m+3 by omega,
    show v+1-m+m = v+1 by omega,Nat.add_sub_cancel] at hx
  exact hx

theorem discount_kernels (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) {q : ℕ} (hq : 1 ≤ q)
    (hP : initialP z q ∈ U q)
    (hZ : ∀ r m, 1 ≤ r → m ≤ 3 → r+m < q →
      iter z (r+m-1) m * initialP z (r+m) ∈ U (r+2*m+2)) :
    chain F z 0 q ≤ U :=
  discount hf hu hl z hz hq hP ((kernel_iff U z 3 q).mpr hZ)

end
end UnitDistance.Ihara.Eight
