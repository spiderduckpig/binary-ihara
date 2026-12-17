module

public import UnitDistance.GroupAugmentation
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

/-! A degree-two test in the local group itself. Translating a first
coordinate is additive. The defect of a second coordinate is the ordered
product of the two first coordinates. Such coordinates detect arbitrary
individual tangent letters and ordered pairs of distinct letters. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation
open scoped Classical
noncomputable section
namespace Jet

variable {K G : Type} [Field K] [Group G]

def extend (v : G → K) : A K G →ₗ[K] K :=
  (Finsupp.linearCombination K v).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] theorem value (v : G → K) (g : G) : extend v (delta K g) = v g := by
  simp [extend,delta]

def Product (c u v : G → K) : Prop := ∀ g h, c (g*h) = c g + c h + u g*v h

theorem bilinear {c u v : G → K} (h : Product c u v) (a b : A K G) :
    extend c (a*b) = extend c a * augmentation K G b +
      augmentation K G a * extend c b + extend u a * extend v b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul,map_add,hx,hy,map_add,map_add,map_add]
    ring
  | single g k =>
    rw [show MonoidAlgebra.single g k = k • delta K g by simp [delta],
      smul_mul_assoc,map_smul,map_smul,map_smul,map_smul]
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add,map_add,smul_add,hx,hy,map_add,map_add,map_add]
      simp only [smul_eq_mul]
      ring
    | single t r =>
      rw [show MonoidAlgebra.single t r = r • delta K t by simp [delta],
        mul_smul_comm,map_smul,map_smul,map_smul,map_smul]
      simp only [delta_mul,value,augmentation_delta,smul_eq_mul,h g t]
      ring

theorem first {c : G → K} (h : ∀ g t, c (g*t) = c g + c t) :
    power K G 2 ≤ LinearMap.ker (extend c) := by
  have hp : Product c 0 0 := fun g t => by simp [h]
  have hz : extend (0 : G → K) = 0 := by ext; simp [extend]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have he : augmentation K G a = 0 := by rwa [power_one,LinearMap.mem_ker] at ha
  change extend c (a*b) = 0
  rw [bilinear hp,hz,he,hb]
  simp

theorem second {c u v : G → K} (h : Product c u v)
    (hu : ∀ g t, u (g*t) = u g + u t) :
    power K G 3 ≤ LinearMap.ker (extend c) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have h0 : augmentation K G a = 0 := by
    have hh := power_succ_le K G 1 ha
    rwa [power_one,LinearMap.mem_ker] at hh
  change extend c (a*b) = 0
  rw [bilinear h,h0,hb,LinearMap.mem_ker.mp (first hu ha)]
  simp

/-- The readings expected from the degree-one and degree-two pieces
of the equation algebra. No hypothesis on the global group occurs. -/
structure Data (x : ℕ → A K G) (f : ℕ) where
  α : ℕ → G → K
  add : ∀ i g h, α i (g*h) = α i g + α i h
  cross : ∀ i j, i % f ≠ j % f → ∃ c : G → K, Product c (α i) (α j)
  tangent : ∀ i j, extend (α i) (x j) = if i % f = j % f then 1 else 0

theorem Data.pair {x : ℕ → A K G} {f : ℕ} (h : Data x f)
    (hx : ∀ j, x j ∈ power K G 1) (i j : ℕ) (hij : i%f ≠ j%f) :
    ∃ l : A K G →ₗ[K] K, power K G 3 ≤ LinearMap.ker l ∧
      ∀ r s, l (x r * x s) =
        (if i%f = r%f then 1 else 0) * (if j%f = s%f then 1 else 0) := by
  have he (r : ℕ) : augmentation K G (x r) = 0 := by
    have := hx r
    rwa [power_one,LinearMap.mem_ker] at this
  obtain ⟨c,hc⟩ := h.cross i j hij
  refine ⟨extend c,second hc (h.add i),fun r s => ?_⟩
  rw [bilinear hc,he,he,h.tangent,h.tangent]
  simp

theorem dual {J : Type} {y : J → A K G} {n : ℕ}
    (h : ∀ j, ∃ l : A K G →ₗ[K] K, power K G (n+1) ≤ LinearMap.ker l ∧
      ∀ i, l (y i) = if j = i then 1 else 0) :
    LinearIndependent K (fun j => (power K G (n+1)).mkQ (y j)) := by
  rw [linearIndependent_iff']
  intro s a he i hmem
  obtain ⟨l,hl,hv⟩ := h i
  have hm : (∑ r ∈ s, a r • y r) ∈ power K G (n+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (power K G (n+1)).mkQ _ = 0
    simpa only [map_sum,map_smul] using he
  have hh := LinearMap.mem_ker.mp (hl hm)
  rw [map_sum,Finset.sum_eq_single_of_mem i hmem] at hh
  · simpa [hv] using hh
  intro r _ hr
  simp [hv,Ne.symm hr]

end Jet
end

end UnitDistance.BinaryTower.DirectGrowth
