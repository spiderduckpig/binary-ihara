module

public import UnitDistance.Ihara.Higher.Powers
public import UnitDistance.Ihara.Fox.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Auxiliary unramified cyclic sites

One may prescribe the value of a crossed homomorphism at a generator
arbitrarily when the source cyclic 2-group has strictly larger order than
the target 2-group. Indeed the norm is a sum of two equal half-periods.
We apply this in every dual quotient of the global augmentation filtration.
-/

namespace UnitDistance.Ihara.Higher
open UnitDistance.GroupAugmentation Module Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k G P B : Type} [Field k] [Group G] [Group P] [Ring B] [Algebra k B]

namespace Auxiliary

def partialNorm (y : B) (n : ℕ) := ∑ i ∈ range n, y^i

theorem partialNorm_add (y : B) (m n : ℕ) :
    partialNorm y (m+n) = partialNorm y m + y^m * partialNorm y n := by
  simp [partialNorm,sum_range_add,pow_add,mul_sum]

theorem partialNorm_mod {y : B} {n : ℕ} (h : partialNorm y n = 0) (a : ℕ) :
    partialNorm y a = partialNorm y (a%n) := by
  have eq : ∀ b, partialNorm y (a%n + n*b) = partialNorm y (a%n) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,partialNorm_add,h,mul_zero,add_zero,ih]
  simpa only [Nat.mod_add_div] using eq (a/n)

theorem partialNorm_zero [CharP k 2] [Finite G]
    (q : A k G →ₐ[k] B) (hp : IsPGroup 2 G) (r : ℕ)
    (hlt : Nat.card G < 2^r) (g : G) :
    partialNorm (group q g) (2^r) = 0 := by
  obtain ⟨m,hm⟩ := hp.exists_card_eq
  have hmr : m < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hm ▸ hlt)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmr)
  have hpow : group q g ^ (2^(m+j)) = 1 := by
    rw [pow_add,← hm,pow_mul,← map_pow,pow_card_eq_one',map_one,one_pow]
  have htwo : (1:k) + 1 = 0 := by
    simpa only [Nat.cast_ofNat,one_add_one_eq_two] using CharP.cast_eq_zero k 2
  rw [show m+1+j = m+j+1 by omega,pow_succ,mul_two,partialNorm_add,hpow,one_mul]
  exact (show ∀ v : B, v + v = 0 from fun v => by
    simpa [add_smul] using congrArg (fun c : k => c • v) htwo) _

/-- The value at a power is the partial norm, independently of the
representative for its exponent. -/
theorem cocycle (ρ : P →* B) (g : P) (hg : ∀ p, p ∈ Submonoid.powers g)
    (hn : partialNorm (ρ g) (orderOf g) = 0) :
    ∃ z : P → B, z g = 1 ∧ ∀ p p', z (p*p') = ρ p * z p' + z p := by
  choose s hs using (show ∀ p, ∃ i : ℕ, g^i = p from fun p => hg p)
  let z (p : P) := partialNorm (ρ g) (s p)
  have hv (j : ℕ) : z (g^j) = partialNorm (ρ g) j := by
    have he : s (g^j) % orderOf g = j % orderOf g :=
      pow_eq_pow_iff_modEq.mp (hs (g^j))
    rw [show z (g^j) = partialNorm (ρ g) (s (g^j)) from rfl,
      partialNorm_mod hn (s _),he,← partialNorm_mod hn j]
  refine ⟨z,by simpa [partialNorm] using hv 1,?_⟩
  intro p p'
  obtain ⟨a,rfl⟩ := show ∃ i : ℕ, g^i = p from hg p
  obtain ⟨b,rfl⟩ := show ∃ i : ℕ, g^i = p' from hg p'
  rw [← pow_add,hv,hv,hv,map_pow,partialNorm_add,add_comm]

def linear (k : Type) [Field k] [Algebra k B] (z : P → B) : A k P →ₗ[k] B :=
  (Finsupp.linearCombination k z).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem linear_delta (z : P → B) (p : P) :
    linear k z (GroupAugmentation.delta k p) = z p := by
  change Finsupp.linearCombination k z (Finsupp.single p 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem linear_mul (φ : A k P →ₐ[k] B) (z : P → B)
    (hz : ∀ p p', z (p*p') = φ (GroupAugmentation.delta k p) * z p' + z p)
    (a b : A k P) :
    linear k z (a*b) = φ a * linear k z b + (augmentation k P b) • linear k z a := by
  induction a using MonoidAlgebra.induction_on with
  | add a a' ha ha' =>
    simp only [add_mul,map_add,ha,ha',smul_add,add_add_add_comm]
  | smul c a ha =>
    rw [smul_mul_assoc,map_smul,ha,smul_add,map_smul,smul_mul_assoc,map_smul,smul_comm c]
  | of p =>
    change linear k z (GroupAugmentation.delta k p*b) =
      φ (GroupAugmentation.delta k p) * linear k z b +
        (augmentation k P b) • linear k z (GroupAugmentation.delta k p)
    induction b using MonoidAlgebra.induction_on with
    | add b b' hb hb' =>
      simp only [mul_add,map_add,hb,hb',add_smul,add_add_add_comm]
    | smul c b hb =>
      rw [mul_smul_comm,map_smul,hb,smul_add,map_smul,mul_smul_comm,map_smul,smul_assoc]
    | of p' =>
      change linear k z (GroupAugmentation.delta k p * GroupAugmentation.delta k p') =
        φ (GroupAugmentation.delta k p) * linear k z (GroupAugmentation.delta k p') +
          (augmentation k P (GroupAugmentation.delta k p')) •
            linear k z (GroupAugmentation.delta k p)
      rw [delta_mul,linear_delta,linear_delta,linear_delta,augmentation_delta,one_smul,hz]

/-- Pair a universal crossed homomorphism with a functional on the
space of coefficients. -/
def pair (W : Submodule k B) (d : A k P →ₗ[k] B) (u : Dual k (B ⧸ W)) :
    A k P →ₗ[k] B →ₗ[k] k where
  toFun a := (u.comp W.mkQ).comp (LinearMap.mulRight k (d a))
  map_add' a a' := by ext b; simp [mul_add]
  map_smul' c a := by ext b; simp

omit [Group P] in
theorem pair_apply (W : Submodule k B) (d : A k P →ₗ[k] B) (u : Dual k (B ⧸ W))
    (a : A k P) (b : B) : pair W d u a b = u (W.mkQ (b * d a)) := rfl

/-- Evaluating on the distinguished generator recovers the functional. -/
theorem dual_le [Finite P] [FiniteDimensional k B]
    (φ : A k P →ₐ[k] B) (U : ℕ → Submodule k B) (hu : Ranks.Filtered U)
    (d : A k P →ₗ[k] B)
    (hd : ∀ a b, d (a*b) = φ a * d b + (augmentation k P b) • d a)
    (a₀ : A k P) (h₀ : d a₀ = 1) (n : ℕ) :
    finrank k (B ⧸ U n) ≤ finrank k (Fox.Der (augmentation k P) φ U n) := by
  let _ : Module.Finite k (A k P) := Module.Finite.of_basis (MonoidAlgebra.basis P k)
  let e : Dual k (B ⧸ U n) →ₗ[k] Fox.Der (augmentation k P) φ U n :=
    { toFun := fun u => ⟨pair (U n) d u, by
        apply Fox.mem_Der.mpr
        constructor
        · intro a a' b
          simp only [pair_apply,hd,mul_add,← mul_assoc,mul_smul_comm,map_add,map_smul,
            smul_eq_mul]
        · intro a b hb
          have h : b * d a ∈ U n :=
            hu.mul hb (show d a ∈ U 0 by rw [hu.whole]; trivial)
          rw [pair_apply,show (U n).mkQ (b*d a) = 0 from
            (Submodule.Quotient.mk_eq_zero _).mpr h,map_zero]⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        ext a b
        rfl
      map_smul' := by
        intro c u
        apply Subtype.ext
        ext a b
        rfl }
  have hi : Function.Injective e := by
    intro u v he
    apply LinearMap.ext
    intro y
    obtain ⟨b,rfl⟩ := (U n).mkQ_surjective y
    have he' : pair (U n) d u a₀ b = pair (U n) d v a₀ b :=
      congrArg (fun l : Fox.Der (augmentation k P) φ U n => l.val a₀ b) he
    simpa only [pair_apply,h₀,mul_one] using he'
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hi

end Auxiliary

/-- The local dimension contribution of a sufficiently large unramified
2-power extension costs no relation. -/
theorem auxiliary [Finite P] [IsCyclic P] [Finite G] [CharP k 2] [FiniteDimensional k B]
    (q : A k G →ₐ[k] B) (hq : Function.Surjective q) (hp : IsPGroup 2 G) (r : ℕ)
    (hcard : Nat.card P = 2^r) (hlt : Nat.card G < 2^r)
    (φ : A k P →ₐ[k] B) (f : P →* G)
    (hφ : ∀ p, φ (GroupAugmentation.delta k p) = group q (f p)) (n : ℕ) :
    finrank k (B ⧸ F q n) ≤ finrank k (Fox.Der (augmentation k P) φ (F q) n) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := P)
  have hn : Auxiliary.partialNorm (group q (f g)) (orderOf g) = 0 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg,hcard]
    exact Auxiliary.partialNorm_zero q hp r hlt _
  obtain ⟨z,hz,hz'⟩ := Auxiliary.cocycle ((group q).comp f) g hg hn
  apply Auxiliary.dual_le φ (F q) (filtered q hq) (Auxiliary.linear k z) _
    (GroupAugmentation.delta k g) _ n
  · exact Auxiliary.linear_mul φ z (by intro p p'; rw [hφ]; exact hz' p p')
  · rw [Auxiliary.linear_delta,hz]

end
end UnitDistance.Ihara.Higher
