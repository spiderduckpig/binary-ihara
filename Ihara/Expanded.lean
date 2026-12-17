module

public import Ihara.Tower

@[expose] public section

/-!
# Taking a single affine chart

The pole fibre of t = x + 1/Q(x) on the binary curve contains eight extra
places of degree ten. Prescribe an unramified cyclic quartic at each of
these. The integer d below counts binary inertia blocks. At an auxiliary
place d is zero even though the residue degree is ten.
-/

namespace Ihara.Binary

noncomputable section
set_option autoImplicit false

abbrev ExpandedSite := Site ⊕ Fin 8
def expandedDegree : ExpandedSite → ℕ := Sum.elim degree (fun _ => 0)
abbrev ExpandedGroup (v : ExpandedSite) := Extension (factor (expandedDegree v))

theorem expanded_sum (f : ℕ → ℚ) :
    (∑ v : ExpandedSite, f (expandedDegree v)) = f 3 + (8*f 8 + 8*f 10) + 8*f 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ v : Site, f (degree v)) + (∑ _ : Fin 8, f 0) = _
  rw [sum_degree]
  simp [nsmul_eq_mul]

theorem expanded_sign : test 120 t (fun v => H (expandedDegree v)) < 0 := by
  unfold test
  rw [expanded_sum (fun d => 1 - 1 / H d)]
  decide +kernel

theorem expanded_ratio :
    96 / (148 + ∑ v : ExpandedSite, charge (expandedDegree v)) =
      (6291456 / 19329979 : ℚ) := by
  rw [expanded_sum]
  decide +kernel

theorem expanded_obstruction {G : Type*} [Group G] [Fintype G]
    (f : ∀ v, ExpandedGroup v →* G) :
    ∃ n, z (ZMod 2) (MonoidHom.id G) n + 120 * dim (ZMod 2) G n <
      ∑ v, z (ZMod 2) (f v) n := by
  have ht : 0 < t := by decide +kernel
  have ht' : t < 1 := by decide +kernel
  refine deficit (ZMod 2) f 120 ht ht' (fun v => H (expandedDegree v))
    (fun _ => by unfold H; positivity) ?_ expanded_sign.le
  intro v
  exact chart_binary (Extension.chart (factor (expandedDegree v))
    (MonoidHom.id _) (fun x => ⟨x,rfl⟩)) ht ht'

theorem expanded_tower {Γ : Type} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {A : Places Γ (marked ExpandedGroup 96)}
    (h : Loss 120 (resScalar (ZMod 2) A.r A.continuous)) (h₂ : ScalarH2 (ZMod 2) Γ) :
    Unbounded A 2 := by
  have hd : Deficit (ZMod 2) ExpandedGroup 120 := fun _ _ _ f => expanded_obstruction f
  exact unbounded_of_deficit h h₂ (hd.mark 96)

end
end Ihara.Binary
