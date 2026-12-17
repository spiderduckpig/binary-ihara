module

public import Ihara.Modules

@[expose] public section

/-!
# Lifting continuous crossed homomorphisms

We use continuous cochains with discrete coefficients. Only scalar
two-cocycle vanishing on the global group is needed.
-/

namespace Ihara

noncomputable section
set_option autoImplicit false

variable {k G H : Type} [Field k] [Group G] [Group H] [TopologicalSpace H]

def ScalarH2 (k H : Type) [Field k] [Group H] [TopologicalSpace H] : Prop :=
  ∀ d : H × H → k, IsLocallyConstant d →
    (∀ x y z, d (x,y) + d (x*y,z) = d (y,z) + d (x,y*z)) →
    ∃ b : H → k, IsLocallyConstant b ∧ ∀ x y, d (x,y) = b x + b y - b (x*y)

variable (ρ : H →* G)

def delta (b : H → G → k) (p : H × H) : G → k :=
  b p.1 + shift k G (ρ p.1) (b p.2) - b (p.1*p.2)

def ClosedTwo (d : H × H → G → k) : Prop :=
  ∀ x y z, d (x,y) + d (x*y,z) = shift k G (ρ x) (d (y,z)) + d (x,y*z)

def Vanish (U : Submodule k (G → k)) : Prop :=
  ∀ d : H × H → G → k, IsLocallyConstant d → (∀ p, d p ∈ U) → ClosedTwo ρ d →
    ∃ b : H → G → k, IsLocallyConstant b ∧ (∀ x, b x ∈ U) ∧ d = delta ρ b

theorem shift_mul (g h : G) (v : G → k) :
    shift k G g (shift k G h v) = shift k G (g*h) v := by
  funext x
  simp only [shift_apply,mul_assoc]

theorem delta_closed (b : H → G → k) : ClosedTwo ρ (delta ρ b) := by
  intro x y z
  simp only [delta,map_mul,mul_assoc,map_add,map_sub,shift_mul]
  abel

theorem closed_sub {d e : H × H → G → k} (hd : ClosedTwo ρ d) (he : ClosedTwo ρ e) :
    ClosedTwo ρ (d-e) := by
  intro x y z
  simp only [Pi.sub_apply,map_sub]
  rw [sub_add_sub_comm,hd,he,sub_add_sub_comm]

theorem delta_add (b c : H → G → k) :
    delta ρ (b+c) = delta ρ b + delta ρ c := by
  funext p
  simp only [delta,Pi.add_apply,map_add]
  abel

theorem delta_mem {U : Submodule k (G → k)} (hU : Invariant U)
    {b : H → G → k} (hb : ∀ x, b x ∈ U) (p : H × H) : delta ρ b p ∈ U :=
  U.sub_mem (U.add_mem (hb _) (hU _ _ (hb _))) (hb _)

variable [ContinuousMul H]

theorem delta_lc (hr : IsLocallyConstant ρ) {b : H → G → k} (hb : IsLocallyConstant b) :
    IsLocallyConstant (delta ρ b) := by
  have h₁ : IsLocallyConstant (fun p : H × H => b p.1) :=
    hb.comp_continuous continuous_fst
  have h₂ : IsLocallyConstant (fun p : H × H => shift k G (ρ p.1) (b p.2)) :=
    (hr.comp_continuous continuous_fst).comp₂ (hb.comp_continuous continuous_snd)
      (fun g v => shift k G g v)
  exact (h₁.comp₂ h₂ (· + ·)).comp₂ (hb.comp_continuous continuous_mul) (· - ·)

namespace TrivialQuotient

variable {U : Submodule k (G → k)} (Q : TrivialQuotient U)

/-- A vector-valued cochain above a given scalar cochain. -/
def sectionOne (a : H → k) (x : H) : G → k := a x • Q.unitVec

theorem section_mem (a : H → k) (x : H) : Q.sectionOne a x ∈ U := U.smul_mem _ Q.mem

theorem section_lc {a : H → k} (ha : IsLocallyConstant a) :
    IsLocallyConstant (Q.sectionOne a) := ha.comp (fun c => c • Q.unitVec)

theorem proj_section (a : H → k) (x : H) : Q.proj (Q.sectionOne a x) = a x := by
  rw [sectionOne,map_smul,Q.one,smul_eq_mul,mul_one]

theorem proj_delta (a : H → k) (x y : H) :
    Q.proj (delta ρ (Q.sectionOne a) (x,y)) = a x + a y - a (x*y) := by
  simp only [delta,map_sub,map_add,Q.fixed _ _ (Q.section_mem a _),Q.proj_section]

theorem vanish_step (hr : IsLocallyConstant ρ) (h : ScalarH2 k H)
    (hU : Invariant U) (hv : Vanish ρ Q.lower) : Vanish ρ U := by
  intro d hd hm hz
  have he (x y z : H) := congrArg Q.proj (hz x y z)
  simp only [map_add,Q.fixed _ _ (hm _)] at he
  obtain ⟨a,ha,heq⟩ := h (fun p => Q.proj (d p)) (hd.comp Q.proj) he
  have hδ := delta_lc ρ hr (Q.section_lc ha)
  have hm' : ∀ p, (d - delta ρ (Q.sectionOne a)) p ∈ Q.lower := by
    rintro ⟨x,y⟩
    refine ⟨U.sub_mem (hm _) (delta_mem ρ hU (Q.section_mem a) _), LinearMap.mem_ker.mpr ?_⟩
    rw [Pi.sub_apply,map_sub,Q.proj_delta,heq,sub_self]
  obtain ⟨b,hb,hb',hdb⟩ := hv _ (hd.comp₂ hδ (· - ·)) hm'
    (closed_sub ρ hz (delta_closed ρ _))
  refine ⟨b + Q.sectionOne a,hb.comp₂ (Q.section_lc ha) (· + ·),
    fun x => U.add_mem (hb' x).1 (Q.section_mem a x),?_⟩
  rw [delta_add,← hdb]
  funext p
  simp only [Pi.add_apply,sub_add_cancel]

theorem lift_char (hr : IsLocallyConstant ρ) (hU : Invariant U) (hv : Vanish ρ Q.lower) :
    Function.Surjective (Q.onCrossed ρ) := by
  intro a
  have hm (p : H × H) : delta ρ (Q.sectionOne a.val) p ∈ Q.lower := by
    rcases p with ⟨x,y⟩
    refine ⟨delta_mem ρ hU (Q.section_mem a.val) _,LinearMap.mem_ker.mpr ?_⟩
    rw [Q.proj_delta,a.property.2,sub_self]
  obtain ⟨b,hb,hm',he⟩ := hv _ (delta_lc ρ hr (Q.section_lc a.property.1))
    hm (delta_closed ρ _)
  refine ⟨⟨Q.sectionOne a.val - b,(Q.section_lc a.property.1).comp₂ hb (· - ·),
    fun x => U.sub_mem (Q.section_mem a.val x) (hm' x).1,?_⟩,?_⟩
  · intro x y
    have hx := congrFun he (x,y)
    simp only [delta] at hx
    simp only [Pi.sub_apply,map_sub]
    rw [sub_add_sub_comm]
    exact (sub_eq_sub_iff_sub_eq_sub.mp hx).symm
  · apply Subtype.ext
    funext x
    change Q.proj (Q.sectionOne a.val x - b x) = a.val x
    rw [map_sub,Q.proj_section,LinearMap.mem_ker.mp (hm' x).2,sub_zero]

end TrivialQuotient

theorem vanish_low [Fintype G] (hr : IsLocallyConstant ρ) (h : ScalarH2 k H)
    {U : Submodule k (G → k)} (hU : Invariant U) {n : ℕ}
    (hn : U ≤ low k G n) : Vanish ρ U := by
  refine induction_low (Vanish ρ) ?_ (fun _ hi Q => Q.vanish_step ρ hr h hi) hU hn
  intro d _ hm _
  refine ⟨0,IsLocallyConstant.const 0,fun _ => Submodule.zero_mem _,?_⟩
  funext p
  rw [(Submodule.mem_bot k).mp (hm p)]
  simp [delta]

end
end Ihara
