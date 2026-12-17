module

public import UnitDistance.Ihara.Eight.Data

@[expose] public section

/-!
# Word tests for the twenty-two restricted Lie elements

The local letters a, b, c, d, e have residues 0, 1, 6, 5, 4. A row
with two words reads the sum of their two coefficients. The fold has
already reversed the raw coefficients into multiplication order.
-/
namespace UnitDistance.Ihara.Eight
set_option autoImplicit false

def probes : ℕ → List (List ℕ)
  | 0 => [[1]]
  | 1 => [[0,0]]
  | 2 => [[1,1]]
  | 3 => [[0,0,1]]
  | 4 => [[0,0,1,1]]
  | 5 => [[0,0,1,1,0,0,1,1],[0,0,1,0,0,1,1,1]]
  | 6 => [[0,6,6]]
  | 7 => [[0,6,6,1]]
  | 8 => [[0,6,6,1,1]]
  | 9 => [[0,0,1,0,6,6]]
  | 10 => [[0,0,1,1,0,6,6],[0,0,1,0,6,6,1]]
  | 11 => [[0,0,1,1,0,6,6,1],[0,0,1,0,6,6,1,1]]
  | 12 => [[0,5,5,6]]
  | 13 => [[0,5,5,6,1]]
  | 14 => [[0,5,5,6,1,1]]
  | 15 => [[0,0,1,0,5,5,6]]
  | 16 => [[0,0,1,1,0,5,5,6],[0,0,1,0,5,5,6,1]]
  | 17 => [[0,5,5,6,1,0,6,6]]
  | 18 => [[0,4,4,5,6]]
  | 19 => [[0,4,4,5,6,1]]
  | 20 => [[0,4,4,5,6,1,1]]
  | 21 => [[0,0,1,0,4,4,5,6]]
  | _ => []

private def ProbeData (i : ℕ) : Prop :=
  degree i ≤ 8 ∧ (probes i).Nodup ∧
  (∀ w ∈ probes i, w.length = degree i) ∧
  ∀ w ∈ probes i, ∀ a ∈ w, a < 7

private instance (i : ℕ) : Decidable (ProbeData i) := by
  unfold ProbeData
  infer_instance

private theorem checked : ∀ i ∈ List.range 22, ProbeData i := by decide +kernel

theorem probes_degree {i : ℕ} (hi : i < 22) : degree i ≤ 8 :=
  (checked i (List.mem_range.mpr hi)).1

theorem probes_nodup {i : ℕ} (hi : i < 22) : (probes i).Nodup :=
  (checked i (List.mem_range.mpr hi)).2.1

theorem probes_length {i : ℕ} (hi : i < 22) : ∀ w ∈ probes i, w.length = degree i :=
  (checked i (List.mem_range.mpr hi)).2.2.1

theorem probes_res {i : ℕ} (hi : i < 22) : ∀ w ∈ probes i, ∀ a ∈ w, a < 7 :=
  (checked i (List.mem_range.mpr hi)).2.2.2

end UnitDistance.Ihara.Eight
