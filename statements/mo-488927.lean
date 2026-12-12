import Mathlib

/-!
# Koebe's proof of the circle packing theorem

Source: https://mathoverflow.net/questions/488927
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The circle packing theorem states that every finite planar graph
  can be represented as a circle packing, i.e. the collection of
  discs with disjoint interior, each representing a vertex in such
  a way that the adjacent vertices are exactly those whose discs
  touch. The page has no answers or comments. The asker is
  interested in Koebe's original proof (sketch in Rohde's tribute
  to Schramm: fix a drawing of the graph in the plane, remove the
  middle `ε` from each edge to get a finitely connected domain
  which by Koebe's theorem is conformally equivalent to the plane
  with some discs removed, then let `ε → 0`), and asks how to
  formally prove the last part, that when `ε → 0` the domains
  converge to the wanted circle packing (Koebe's original 1936
  paper seems not easily available). The main statement below is
  exactly the circle packing theorem asserted in the first
  sentence of the source; it does not assert the `ε → 0`
  convergence step of Koebe's argument, which the source asks
  about but does not supply. This submission is STATEMENT-ONLY,
  per the verified-proof standard: no proof is claimed, because a
  genuine proof needs Koebe's conformal equivalence theorem for
  finitely connected domains (onto a plane with discs removed)
  together with the limit/compactness argument as `ε → 0`, and
  Mathlib has no circle packing theorem, no such conformal
  equivalence in the needed form, and no planar graph embeddings
  (`SimpleGraph.Planar` does not exist; planar graphs appear only
  as a TODO in `Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`).
* Encoding of "planar": a finite graph is encoded as having a
  straight-line drawing in the Euclidean plane: vertices are sent
  injectively to points of `EuclideanSpace ℝ (Fin 2)`, and the
  closed segments representing distinct edges meet only in common
  endpoint positions. For finite graphs the straight-line
  embeddable graphs are exactly the planar graphs (Fáry's
  theorem), so this is the intended extensional reading of
  "planar graph" in the source; the definition itself is the
  concrete segment condition stated in the file, with no
  additional data fields.
* Encoding of a circle packing: each vertex `v` is represented
  by the disc with centre `c v` and radius `r v > 0` in
  `EuclideanSpace ℝ (Fin 2)`. Disjoint interiors are stated as
  empty intersection of the open balls `Metric.ball (c v) (r v)`;
  "adjacent vertices are exactly those whose discs touch" is
  stated as, for distinct `v w`, adjacency in the graph if and
  only if `dist (c v) (c w) = r v + r w` (the closed discs meet
  in exactly the boundary tangency point, and disjoint interiors
  give centre distance at least the sum of radii, so
  non-adjacent pairs do not touch).
-/

namespace OMA.S_mo_488927

/-- A straight-line drawing of a graph in the Euclidean plane:
an injective vertex placement whose edge segments for distinct
edges meet only at common endpoint positions. This encodes
"planar" for a finite graph (see the reading note above). -/
def StraightLinePlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ pos : V → EuclideanSpace ℝ (Fin 2), Function.Injective pos ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d →
      (segment ℝ (pos a) (pos b) ∩ segment ℝ (pos c) (pos d) ⊆
        pos '' ({a, b} ∩ {c, d} : Set V)) ∨
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The circle packing theorem: every finite planar graph has a
representation by discs with disjoint interiors such that
adjacent vertices are exactly those whose discs touch. -/
theorem main :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      StraightLinePlanar G →
      ∃ c : V → EuclideanSpace ℝ (Fin 2), ∃ r : V → ℝ,
        (∀ v : V, 0 < r v) ∧
        (∀ v w : V, v ≠ w →
          Metric.ball (c v) (r v) ∩ Metric.ball (c w) (r w) = ∅) ∧
        (∀ v w : V, v ≠ w →
          (G.Adj v w ↔ dist (c v) (c w) = r v + r w)) := by
  sorry

end OMA.S_mo_488927
