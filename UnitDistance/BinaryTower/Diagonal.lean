module

public import UnitDistance.BinaryTower.ReadOrder
public import UnitDistance.BinaryTower.FilteredCosts

@[expose] public section

/-! The filtered diagonal. A vector in k[G × U] is read by evaluating a
linear form on its second coordinate. We need no choice of splitting
for the group homomorphism. -/
namespace UnitDistance.BinaryTower.Induce
open GroupAugmentation Module Finset
open TenGrowth (k layer)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

variable {U G : Type} [Group U] [Group G] {d : ℕ}
abbrev Vec (d : ℕ) (G : Type) [Group G] := Fin d → A k G
abbrev Grid (d : ℕ) (U G : Type) [Group U] [Group G] := Form U →ₗ[k] Vec d G
def rows (d : ℕ) (G : Type) [Group G] (n : ℕ) : Submodule k (Vec d G) :=
  Submodule.pi Set.univ (fun _ => power k G n)

def box (d : ℕ) (U G : Type) [Group U] [Group G] (n : ℕ) : Submodule k (Grid d U G) where
  carrier := {z | ∀ (j : ℕ) (φ : Form U), power k U (j+1) ≤ LinearMap.ker φ →
    z φ ∈ rows d G (n-j)}
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' hx hy j φ hφ := Submodule.add_mem _ (hx j φ hφ) (hy j φ hφ)
  smul_mem' c _ hx j φ hφ := Submodule.smul_mem _ c (hx j φ hφ)

variable (f : U →* G)

theorem read_add (x : A k U) (φ ψ : Form U) :
    read f (φ+ψ) x = read f φ x + read f ψ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,add_add_add_comm]
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • delta k g by simp [delta]]
    simp only [map_smul,read_delta,LinearMap.add_apply,add_smul,smul_add]

theorem read_smul (x : A k U) (c : k) (φ : Form U) :
    read f (c • φ) x = c • read f φ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]
  | single g a =>
    rw [show MonoidAlgebra.single g a = a • delta k g by simp [delta]]
    simp only [map_smul,read_delta,LinearMap.smul_apply,smul_assoc]
    rw [smul_comm a c]

def diagonal (b : A k G) (x : Vec d U) : Grid d U G where
  toFun φ r := b * read f φ (x r)
  map_add' φ ψ := by funext r; exact (congrArg (b * ·) (read_add f (x r) φ ψ)).trans (mul_add ..)
  map_smul' c φ := by funext r; exact (congrArg (b * ·) (read_smul f (x r) c φ)).trans (mul_smul_comm ..)

def twist (d : ℕ) : A k G →ₗ[k] Vec d U →ₗ[k] Grid d U G where
  toFun b :=
    { toFun := diagonal f b
      map_add' x y := by
        apply LinearMap.ext; intro φ; funext j
        change b * read f φ (x j + y j) = _ + _
        rw [map_add,mul_add]; rfl
      map_smul' r x := by
        apply LinearMap.ext; intro φ; funext j
        change b * read f φ (r • x j) = r • (b * read f φ (x j))
        rw [map_smul,mul_smul_comm] }
  map_add' a b := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro φ; funext j
    exact add_mul a b (read f φ (x j))
  map_smul' c a := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro φ; funext j
    exact smul_mul_assoc c a (read f φ (x j))

def send (b : A k G) (x : Vec d U) : Vec d G :=
  fun j => b * induced k U f (x j)

def extended (L : Submodule k (Vec d U)) : Submodule k (Vec d G) :=
  Submodule.span k {y | ∃ b, ∃ x ∈ L, send f b x = y}

def bundle (B : Submodule k (A k G)) (L : Submodule k (Vec d U)) : Submodule k (Grid d U G) :=
  Submodule.span k {z | ∃ b ∈ B, ∃ x ∈ L, twist f d b x = z}

theorem total_degree {b : A k G} {i n : ℕ} (hb : b ∈ power k G i) {x : Vec d U}
    (hx : x ∈ rows d U (n-i)) : twist f d b x ∈ box d U G n := by
  intro j φ hφ r _
  change b * read f φ (x r) ∈ power k G (n-j)
  exact power_antitone k G (by omega : n-j ≤ i+(n-i-j))
    (mul_mem_add k G hb (order f (n:=n-i) hφ (hx r trivial)))

end
end UnitDistance.BinaryTower.Induce
