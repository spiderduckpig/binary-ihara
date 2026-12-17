module

public import UnitDistance.BinaryTower.Trace

@[expose] public section

/-!
# A dictionary certificate for exact cancellation

The proposed dictionary is arbitrary and may contain duplicates. Every
word in the expansion must be reconstructed exactly from its proposed
index. Odd use of any index fails the parity test. This proves cancellation
for every map of words into an additive group of characteristic two.
-/
namespace UnitDistance.BinaryTower.Trace
set_option autoImplicit false
set_option maxHeartbeats 1800000

def parity : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ^^^ parity xs

def route : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _::xs, z => z % 4096 :: route xs (z / 4096)

def label (table i : ℕ) : ℕ := (table >>> (22*i)) % 4194304

def wideRoute : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _::xs, z => z % 8192 :: wideRoute xs (z / 8192)

/-- The largest degree-seven equation uses 4,136 distinct words. -/
def indices (words : Poly) (table path : ℕ) :=
  if table.log2 < 22*4096 then route words path else wideRoute words path

def matchesAll (words : Poly) (table path : ℕ) : Bool :=
  let keys := indices words table path
  (keys.map (label table) == words) && (parity keys == 0)

section
variable {A : Type*} [AddCommMonoid A]
variable (twice : ∀ x : A, x+x=0) (f : ℕ → A)

include twice in
theorem parity_at (l : List ℕ) (i : ℕ) :
    (l.map fun x => if x = i then f i else 0).sum =
      if (parity l).testBit i then f i else 0 := by
  induction l with
  | nil => simp [parity]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, parity, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : x = i <;> cases (parity xs).testBit i <;> simp [h,Ne.symm,twice]

theorem sum_by_label (l : List ℕ) (s : Finset ℕ) (h : ∀ x ∈ l, x ∈ s) :
    (l.map f).sum = ∑ i ∈ s, (l.map fun x => if x = i then f i else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ s := h x (by simp)
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp [hx]

include twice in
theorem matchesAll_sound (p : Poly) (table path : ℕ) (h : matchesAll p table path = true) :
    (p.map f).sum = 0 := by
  let l := indices p table path
  have hh : l.map (label table) = p ∧ parity l = 0 := by
    simpa only [matchesAll, Bool.and_eq_true, beq_iff_eq] using h
  rw [← hh.1, List.map_map, sum_by_label _ _ l.toFinset (by simp)]
  simp only [parity_at twice, hh.2, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_const_zero]

end

structure Direct where
  proof : Proof
  table : ℕ
  path : ℕ

def Direct.check (d : Direct) (S : System) : Bool :=
  let P := d.proof
  S.validSource P.pivot && decide (0 < P.depth ∧ P.limit S ≤ 7) &&
    (Block.read P.corrections 61).all (fun k => S.validSource k && S.earlier P.pivot k) &&
    (Block.read P.idealTerms 38).all S.validIdeal &&
    matchesAll (P.expand S) d.table d.path

theorem Direct.sound {A : Type*} [AddCommMonoid A] (twice : ∀ x : A, x+x=0)
    (f : ℕ → A) (d : Direct) (S : System) (h : d.check S = true) :
    ((d.proof.expand S).map f).sum = 0 := by
  simp only [check,Bool.and_eq_true] at h
  exact matchesAll_sound twice f _ _ _ h.2

end UnitDistance.BinaryTower.Trace
