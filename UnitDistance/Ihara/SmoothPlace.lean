module

public import UnitDistance.Ihara.BlockReduction

@[expose] public section

/-!
# Principal parts above a smooth prime of the x-line

The same residue isomorphism detects the full integral lattice and
supplies all simultaneous principal parts. This applies without change
to the row at infinity.
-/
namespace UnitDistance.Ihara.Residue
open Series Seed LaurentSeries Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 2000

variable {I K A : Type} [Field K] [CharP K 2] [Algebra k K]
  [Field A] [CharP A 2] [Algebra k A] {x : A} {d : ℕ} {p : Polynomial k}
  {q : Family I K d p} {t : K⸨X⸩}

structure Origin (q : Family I K d p) (f : Seed.rational x →ₐ[k] K⸨X⸩)
    (π : Seed.rational x) : Prop where
  uniform : val K (f π) = val K (param K)
  reduce : ∀ z, val K (f z) ≤ 1 → ∃ r, baseRelation q f z r
  lift : ∀ r, ∃ z, baseRelation q f z r

namespace Chart
variable (s : Chart q t) (u : Roots x) (h : Transcendental k x) (ht : Transcendental k t)

def loc (i : I) : u.baseField →+* K⸨X⸩ := (u.atSolution (s i).roots h ht).apply

theorem scalar (i : I) (z : Seed.rational x) :
    loc s u h ht i (rationalIn u.baseField z) = specialize h ht z :=
  (u.atSolution (s i).roots h ht).scalar z

theorem reduces (z : Block (Seed.rational x)) (r : Block q.F)
    (hr : links (baseRelation q (specialize h ht)) z r) (i : I) :
    Red (loc s u h ht i (u.encode z)) (eval q.diagonal q.r r i) := by
  rw [loc,Roots.Embedding.coordinates]
  exact red_five s _ i z r hr

variable [Finite I] [Finite K] {π : Seed.rational x}
  (o : Origin q (specialize h ht) π)
include o

theorem approx : Approx (loc s u h ht) (rationalIn u.baseField π) := by
  constructor
  · intro i
    rw [scalar,o.uniform]
  · intro w
    obtain ⟨r,rfl⟩ := q.bijective.2 w
    obtain ⟨z,hz⟩ := links_surj o.lift r
    exact ⟨u.encode z,reduces s u h ht z r hz⟩

theorem lower (z : Block (Seed.rational x))
    (hz : all (fun b => val K (specialize h ht b) ≤ 1) (π • z))
    (hl : ∀ i, val K (loc s u h ht i (u.encode z)) ≤ 1) :
    all (fun b => val K (specialize h ht b) ≤ 1) z := by
  obtain ⟨r,hr⟩ := all_exists o.reduce _ hz
  have hv : eval q.diagonal q.r r = 0 := by
    funext i
    have h0 := reduces s u h ht _ r hr i
    rw [map_smul,Algebra.smul_def,map_mul] at h0
    have hp : val K (loc s u h ht i (algebraMap (Seed.rational x) u.baseField π)) =
        val K (param K) := (approx s u h ht o).uniform i
    exact h0.unique ((Red.cancel hp).mpr (hl i))
  have hr0 : r = 0 := q.bijective.1 (hv.trans (eval_zero q).symm)
  subst r
  refine all_zero (R:=baseRelation q (specialize h ht)) (p:=π) ?_ z hr
  intro b hb
  change Red (specialize h ht (π*b)) 0 at hb
  rw [map_mul] at hb
  exact (Red.cancel o.uniform).mp hb

theorem criterion (z : Block (Seed.rational x)) :
    (∀ i, val K (loc s u h ht i (u.encode z)) ≤ 1) ↔
    all (fun b => val K (specialize h ht b) ≤ 1) z := by
  constructor
  · intro hz
    have hu (b : Seed.rational x) : ∀ᶠ n : ℕ in atTop, val K (specialize h ht (π^n • b)) ≤ 1 := by
      simp only [smul_eq_mul,map_mul (specialize h ht),map_pow (specialize h ht)]
      exact Series.clear (e:=(specialize h ht).toRingHom) o.uniform (specialize h ht b)
    obtain ⟨n,hn⟩ := (all_eventually (p:=π)
      (P:=fun b => val K (specialize h ht b) ≤ 1) hu z).exists
    induction n generalizing z with
    | zero =>
      rw [pow_zero,one_smul] at hn
      exact hn
    | succ n ih =>
      rw [pow_succ,mul_smul] at hn
      apply lower s u h ht o z _ hz
      apply ih _ _ hn
      intro i
      rw [map_smul,Algebra.smul_def,map_mul,map_mul]
      have hp := (approx s u h ht o).uniform i
      exact mul_le_one₀ (hp.trans_le (param_small K).le) zero_le (hz i)
  · intro hz i
    obtain ⟨r,hr⟩ := all_exists o.reduce _ hz
    exact (reduces s u h ht _ _ hr i).bound

end Chart
end
end UnitDistance.Ihara.Residue
