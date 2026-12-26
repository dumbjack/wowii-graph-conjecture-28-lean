/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

private def counterAdjBool (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a != b) &&
  ((a % 2 == b % 2) ||
   ((a == 0 || a == 1 || a == 2 || a == 3) && (b == 6 || b == 7)))

private def counterGraph : SimpleGraph (Fin 8) where
  Adj u v := counterAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel counterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (counterAdjBool u v = true))

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have h6 : ∀ w : Fin 8, counterGraph.Reachable w 6 := by
    intro w
    fin_cases w
    · exact Adj.reachable (by decide : counterGraph.Adj 0 6)
    · exact Adj.reachable (by decide : counterGraph.Adj 1 6)
    · exact Adj.reachable (by decide : counterGraph.Adj 2 6)
    · exact Adj.reachable (by decide : counterGraph.Adj 3 6)
    · exact Adj.reachable (by decide : counterGraph.Adj 4 6)
    · exact (Adj.reachable (by decide : counterGraph.Adj 5 1)).trans
        (Adj.reachable (by decide : counterGraph.Adj 1 6))
    · exact Reachable.refl 6
    · exact (Adj.reachable (by decide : counterGraph.Adj 7 0)).trans
        (Adj.reachable (by decide : counterGraph.Adj 0 6))
  exact (h6 u).trans (h6 v).symm

private lemma deg_vals :
    counterGraph.degree 0 = 4 ∧ counterGraph.degree 1 = 4 ∧
    counterGraph.degree 2 = 4 ∧ counterGraph.degree 3 = 4 ∧
    counterGraph.degree 4 = 3 ∧ counterGraph.degree 5 = 3 ∧
    counterGraph.degree 6 = 5 ∧ counterGraph.degree 7 = 5 := by
  decide

private lemma minDegree_eq_three : counterGraph.minDegree = 3 := by
  apply le_antisymm
  · exact counterGraph.minDegree_le_degree 4 |>.trans (by rw [deg_vals.2.2.2.2.1])
  · obtain ⟨v, hv⟩ := counterGraph.exists_minimal_degree_vertex
    rw [hv]
    fin_cases v <;> simp [deg_vals]

private lemma maxDegree_eq_five : counterGraph.maxDegree = 5 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := counterGraph.exists_maximal_degree_vertex
    rw [hv]
    fin_cases v <;> simp [deg_vals]
  · exact (by rw [deg_vals.2.2.2.2.2.2.1] : 5 ≤ counterGraph.degree 6).trans
      (counterGraph.degree_le_maxDegree 6)

private lemma setA_eq :
    (Finset.univ.filter fun v : Fin 8 => counterGraph.degree v = counterGraph.minDegree) = {4, 5} := by
  rw [minDegree_eq_three]
  decide

private lemma setM_eq :
    (Finset.univ.filter fun v : Fin 8 => counterGraph.degree v = counterGraph.maxDegree) = {6, 7} := by
  rw [maxDegree_eq_five]
  decide

private lemma dist_4_5_ge_three : 3 ≤ counterGraph.dist 4 5 := by
  obtain ⟨p, hp⟩ := counterGraph_connected.exists_walk_length_eq_dist 4 5
  rw [← hp]
  cases p with
  | @cons _ w _ hadj1 q1 =>
    cases q1 with
    | nil =>
      exfalso
      exact (by decide : ¬ counterGraph.Adj 4 5) hadj1
    | @cons _ w2 _ hadj2 q2 =>
      cases q2 with
      | nil =>
        exfalso
        revert hadj1 hadj2
        fin_cases w <;> decide
      | cons _ _ =>
        simp

private lemma dist_6_7_ge_two : 2 ≤ counterGraph.dist 6 7 := by
  obtain ⟨p, hp⟩ := counterGraph_connected.exists_walk_length_eq_dist 6 7
  rw [← hp]
  cases p with
  | @cons _ w _ hadj1 q1 =>
    cases q1 with
    | nil =>
      exfalso
      exact (by decide : ¬ counterGraph.Adj 6 7) hadj1
    | cons _ _ =>
      simp

private lemma card_le_four_of_bipartite (s : Finset (Fin 8))
    (hs : (counterGraph.induce s).IsBipartite) : s.card ≤ 4 := by
  rcases hs with ⟨c⟩
  let sE : Finset (Fin 8) := s.filter fun v => v.val % 2 = 0
  let sO : Finset (Fin 8) := s.filter fun v => v.val % 2 ≠ 0
  have hsplit : s = sE ∪ sO := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, sE, sO]
    tauto
  have hE : sE.card ≤ 2 := by
    have hinj : Set.InjOn (fun v : Fin 8 => if hv : v ∈ s then c ⟨v, hv⟩ else 0) (sE : Set (Fin 8)) := by
      intro u hu v hv heq
      have hu' : u ∈ s ∧ u.val % 2 = 0 := Finset.mem_filter.mp hu
      have hv' : v ∈ s ∧ v.val % 2 = 0 := Finset.mem_filter.mp hv
      simp only [dite_eq_left hu'.1, dite_eq_left hv'.1] at heq
      by_contra hne
      have hadj : counterGraph.Adj u v := by
        revert hne
        have hu2 := hu'.2
        have hv2 := hv'.2
        revert hu2 hv2
        fin_cases u <;> fin_cases v <;> decide
      exact c.valid (show (counterGraph.induce s).Adj ⟨u, hu'.1⟩ ⟨v, hv'.1⟩ from hadj) heq
    have hcard := Finset.card_le_card_of_injOn
      (fun v : Fin 8 => if hv : v ∈ s then c ⟨v, hv⟩ else 0)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  have hO : sO.card ≤ 2 := by
    have hinj : Set.InjOn (fun v : Fin 8 => if hv : v ∈ s then c ⟨v, hv⟩ else 0) (sO : Set (Fin 8)) := by
      intro u hu v hv heq
      have hu' : u ∈ s ∧ u.val % 2 ≠ 0 := Finset.mem_filter.mp hu
      have hv' : v ∈ s ∧ v.val % 2 ≠ 0 := Finset.mem_filter.mp hv
      simp only [dite_eq_left hu'.1, dite_eq_left hv'.1] at heq
      by_contra hne
      have hadj : counterGraph.Adj u v := by
        revert hne
        have hu2 := hu'.2
        have hv2 := hv'.2
        revert hu2 hv2
        fin_cases u <;> fin_cases v <;> decide
      exact c.valid (show (counterGraph.induce s).Adj ⟨u, hu'.1⟩ ⟨v, hv'.1⟩ from hadj) heq
    have hcard := Finset.card_le_card_of_injOn
      (fun v : Fin 8 => if hv : v ∈ s then c ⟨v, hv⟩ else 0)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  calc s.card
      = (sE ∪ sO).card := by rw [hsplit]
    _ ≤ sE.card + sO.card := Finset.card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add hE hO
    _ = 4 := rfl

private lemma b_le_four : counterGraph.b ≤ 4 := by
  unfold SimpleGraph.b SimpleGraph.largestInducedBipartiteSubgraphSize
  have hnat : sSup { n | ∃ s : Finset (Fin 8), (counterGraph.induce s).IsBipartite ∧ s.card = n } ≤ 4 := by
    apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      exact ⟨Coloring.mk (fun v => False.elim (by simpa using v.prop))
        (fun {u} => False.elim (by simpa using u.prop))⟩
    · rintro n ⟨s, hs, rfl⟩
      exact card_le_four_of_bipartite s hs
  exact_mod_cast hnat

private lemma one_lt_two_rpow : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 : (1 : ℝ) ^ (4 : ℝ) < ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  by_contra hle
  push Not at hle
  have h3 := Real.rpow_le_rpow h2 hle (by norm_num : (0 : ℝ) ≤ 4)
  linarith

open scoped Classical in
/--
WOWII Conjecture 28 claims that for a simple connected graph $G$,
$$b(G) \ge \mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4},$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $A$ and $M$ are the sets of
vertices of minimum and maximum degree, and $\mathrm{dist}_{\min}(X)$ is the smallest distance
between two distinct vertices of $X$ ($0$ if $X$ has fewer than two vertices).

The claim is false.
-/
theorem conjecture28 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := by
  intro hall
  have hbound := hall (Fin 8) counterGraph counterGraph_connected
  dsimp only at hbound
  rw [setA_eq, setM_eq] at hbound
  have hdA : 3 ≤ sInf {d | ∃ u ∈ ({4, 5} : Finset (Fin 8)), ∃ v ∈ ({4, 5} : Finset (Fin 8)),
      u ≠ v ∧ counterGraph.dist u v = d} := by
    apply le_csInf
    · exact ⟨counterGraph.dist 4 5, 4, by simp, 5, by simp, by decide, rfl⟩
    · rintro d ⟨u, hu, v, hv, hne, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact dist_4_5_ge_three
      · rw [SimpleGraph.dist_comm]; exact dist_4_5_ge_three
      · exact (hne rfl).elim
  have hdM : 2 ≤ sInf {d | ∃ u ∈ ({6, 7} : Finset (Fin 8)), ∃ v ∈ ({6, 7} : Finset (Fin 8)),
      u ≠ v ∧ counterGraph.dist u v = d} := by
    apply le_csInf
    · exact ⟨counterGraph.dist 6 7, 6, by simp, 7, by simp, by decide, rfl⟩
    · rintro d ⟨u, hu, v, hv, hne, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact dist_6_7_ge_two
      · rw [SimpleGraph.dist_comm]; exact dist_6_7_ge_two
      · exact (hne rfl).elim
  have hdA_real : (3 : ℝ) ≤ (sInf {d | ∃ u ∈ ({4, 5} : Finset (Fin 8)), ∃ v ∈ ({4, 5} : Finset (Fin 8)),
      u ≠ v ∧ counterGraph.dist u v = d} : ℕ) := by exact_mod_cast hdA
  have hdM_real : (2 : ℝ) ≤ (sInf {d | ∃ u ∈ ({6, 7} : Finset (Fin 8)), ∃ v ∈ ({6, 7} : Finset (Fin 8)),
      u ≠ v ∧ counterGraph.dist u v = d} : ℕ) := by exact_mod_cast hdM
  have hrpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤
      ((sInf {d | ∃ u ∈ ({6, 7} : Finset (Fin 8)), ∃ v ∈ ({6, 7} : Finset (Fin 8)),
        u ≠ v ∧ counterGraph.dist u v = d} : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hdM_real (by norm_num)
  linarith [one_lt_two_rpow, b_le_four]

end WrittenOnTheWallII.GraphConjecture28
