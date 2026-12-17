import Mathlib

universe u v

/-- A simple three-uniform hypergraph with a specified vertex type. -/
structure E593TripleSystem (V : Type u) where
  edges : Set (Set V)
  edge_size : ∀ e ∈ edges, e.ncard = 3

/-- A proper coloring has no monochromatic triple. -/
def E593Colorable {V : Type u} (H : E593TripleSystem V) (C : Type v) : Prop :=
  ∃ color : V → C, ∀ e ∈ H.edges, ¬ ∃ c : C, ∀ x ∈ e, color x = c

/-- Containment by an injective map preserving each triple. -/
def E593Contains {W : Type v} {V : Type u}
    (F : E593TripleSystem W) (H : E593TripleSystem V) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ F.edges, Set.image (fun w => f w) e ∈ H.edges

/-- The finite system occurs in every uncountably chromatic triple system. -/
def E593Obligatory {W : Type} (F : E593TripleSystem W) : Prop :=
  ∀ (V : Type u) (H : E593TripleSystem V), ¬ E593Colorable H ℕ → E593Contains F H

def E593Forest {W : Type} (F : E593TripleSystem W) : Prop :=
  ∃ (m : ℕ) (order : Fin m ≃ ↥F.edges), ∀ i : Fin m,
    ({v | v ∈ (order i).val ∧ ∃ j : Fin m, j < i ∧ v ∈ (order j).val} : Set W).ncard ≤ 1

def wishpool_target_prop : Prop :=
  ∀ (W : Type) [Finite W] (F : E593TripleSystem W),
    E593Obligatory.{u} F ↔ E593Forest F
