module

public import UnitDistance.Ihara.Genus.Branches
public import UnitDistance.Ihara.Genus.Descent

@[expose] public section

/-!
# Detecting the reciprocal normalization on the overlap

The branch lattice tests all cosets, hence all conjugates. In the
ambient closure this is a Galois-invariant test. At the bottom it is
the reciprocal-chart criterion of the seed.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara _root_.Ihara.Ram _root_.Ihara.asClosure
open Curve Six Sites LaurentSeries
open scoped Classical Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 3300
set_option maxRecDepth 3000

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀)
    (M : ∀ i, Model (s.R i))

abbrev tΩ := algebraMap s.K (Ω s) s.t

structure Test (x : Ω s) : Prop where
  chart : x ∈ overlap (tΩ s)
  localize : ∀ (σ : Gal((Ω s)/s.K)) i, ∃ y : (M i).E,
    (concrete s M i).emb y = (data s M i).square.j (σ x) ∧
    (order (s.R i) (M i).E).AtLeast 0 y

variable {s M} {x y : Ω s}

theorem Test.add (hx : Test s M x) (hy : Test s M y) : Test s M (x+y) := by
  refine ⟨(overlap (tΩ s)).add_mem hx.chart hy.chart,?_⟩
  intro σ i
  obtain ⟨a,ha,ha'⟩ := hx.localize σ i
  obtain ⟨b,hb,hb'⟩ := hy.localize σ i
  exact ⟨a+b,by rw [map_add,ha,hb,map_add σ,map_add],ha'.add hb'⟩

theorem Test.mul (hx : Test s M x) (hy : Test s M y) : Test s M (x*y) := by
  refine ⟨(normalization {tΩ s,(tΩ s)⁻¹}).mul_mem hx.chart hy.chart,?_⟩
  intro σ i
  obtain ⟨a,ha,ha'⟩ := hx.localize σ i
  obtain ⟨b,hb,hb'⟩ := hy.localize σ i
  exact ⟨a*b,by rw [map_mul,ha,hb,map_mul σ,map_mul],(order _ _).regular_mul ha' hb'⟩

theorem Test.aut (hx : Test s M x) (σ : Gal((Ω s)/s.K)) : Test s M (σ x) := by
  refine ⟨?_,fun τ i => hx.localize (τ*σ) i⟩
  have he := (overlap_map_iff (x:=x) (overF σ.toAlgHom.toRingHom) (tΩ s)).mpr hx.chart
  change σ x ∈ overlap (σ (algebraMap s.K (Ω s) s.t)) at he
  rwa [σ.commutes] at he

theorem Test.base (a : s.K) (h : Test s M (algebraMap s.K (Ω s) a)) :
    algebraMap s.K (Ω s) a ∈ other (tΩ s) := by
  let g := overF (algebraMap s.K (Ω s))
  apply (other_map_iff g s.t).mpr
  apply s.frame.other_chart _ ((overlap_map_iff g s.t).mp h.chart)
  intro i
  obtain ⟨v,hv,hv'⟩ := h.localize 1 i
  change (concrete s M i).emb v = (data s M i).square.j (algebraMap s.K (Ω s) a) at hv
  rw [(data s M i).square.ext] at hv
  have he : v = algebraMap (s.R i)⸨X⸩ (M i).E (s.loc i a) :=
    (concrete s M i).emb.injective (hv.trans ((concrete s M i).emb.commutes _).symm)
  rw [he] at hv'
  exact (regular_base_iff (s.loc i a)).mp hv'

variable (s M) (C : Cover (places s M) 2)

theorem test_integral (x : Ω s) (hx : x ∈ subfield C ⊥) (h : Test s M x) :
    x ∈ other (tΩ s) :=
  descend C (A:=Algebra.adjoin F ({(tΩ s)⁻¹} : Set (Ω s))) (Test s M)
    Test.add Test.mul Test.aut Test.base x hx h

theorem reciprocal (x : Layer s M C) (hx : x ∈ overlap (parameter s M C ⊥))
    (h : ∀ j, (poles s M C j).ν ((poles s M C j).loc x) ≤ 1) :
    x ∈ other (parameter s M C ⊥) := by
  let g := overF (subfield C ⊥).val.toRingHom
  apply (other_map_iff (x:=x) g (parameter s M C ⊥)).mp
  apply test_integral s M C x.val x.property
  refine ⟨(overlap_map_iff (x:=x) g (parameter s M C ⊥)).mpr hx,?_⟩
  intro σ i
  let q : Slot s M C := QuotientGroup.mk (C.actionMap σ)
  let u := C.diagonal ⊥ i x
  have hi := (integral_iff s M C i u).mpr (fun b => h ⟨i,b⟩)
  exact ⟨C.modelValue ⊥ i (concrete s M i) q u,
    (C.modelValue_emb ⊥ i (concrete s M i) q u).trans (C.diagonal_action ⊥ i x σ),hi q⟩

end
end UnitDistance.Ihara.Genus
