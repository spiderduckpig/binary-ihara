module

public import UnitDistance.Ihara.Genus.Change
public import UnitDistance.Ihara.Sites.Basic
public import UnitDistance.Ihara.Pairing.Basic

@[expose] public section

/-!
# A direct sum of seed principal-part problems

Before changing lattices, the pole maps act independently on each
column of the free affine module. The seed Euler index therefore
contributes once for each column.
-/
namespace UnitDistance.Ihara.Genus
open _root_.Ihara.Index Curve Six Sites Triangular LaurentSeries Module LinearMap
open scoped Series
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3000

variable {S : Type} {f : S → ℕ} {n g₀ : ℕ} (s : SeedData S f n g₀) (J : Type)

abbrev Vectors := ∀ i, J → (s.R i)⸨X⸩

def localize : (J → O s) →ₗ[F] Vectors s J :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun x i j := s.loc i (x j).val
    map_zero' := funext fun i => funext fun _ => map_zero (s.loc i)
    map_add' x y := funext fun i => funext fun j => map_add (s.loc i) (x j).val (y j).val }

def baseParts : Vectors s J →ₗ[F] (J → Place.Space s.P) :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun x j i := (s.P i).part (x i j)
    map_zero' := funext fun _ => funext fun i => map_zero (s.P i).part
    map_add' x y := funext fun j => funext fun i => map_add (s.P i).part (x i j) (y i j) }

theorem baseParts_surj : Function.Surjective (baseParts s J) := by
  intro y
  choose x hx using fun j i => (s.P i).B.mkQ_surjective (y j i)
  exact ⟨fun i j => x j i,funext fun j => funext (hx j)⟩

def ordinary (i : s.I) : Submodule F (J → (s.R i)⸨X⸩) :=
  (Pairing.standard (s.R i) J).restrictScalars F

theorem ker_baseParts :
    ker (baseParts s J) = Submodule.pi Set.univ (ordinary s J) := by
  ext x
  constructor
  · intro hx i _
    exact (Pairing.mem_standard_val (x i)).mpr fun j =>
      ((s.P i).part_zero _).mp (congrFun (congrFun (mem_ker.mp hx) j) i)
  · intro hx
    exact mem_ker.mpr (funext fun j => funext fun i => ((s.P i).part_zero _).mpr
      ((Pairing.mem_standard_val (x i)).mp (hx i trivial) j))

theorem baseEuler [Fintype J] :
    Euler ((baseParts s J).comp (localize s J)) (Fintype.card J * (g₀ : ℤ)) :=
  multiple s.frame.euler J

end
end UnitDistance.Ihara.Genus
