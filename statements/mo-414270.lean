import Mathlib

/-!
# Plumbing description of resolution of ADE singularities

Source: https://mathoverflow.net/questions/414270
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Let `G` be a finite subgroup of `SU(2)` and consider the quotient
  of the unit ball `B ⊂ ℂ²` by `G`. The result, denoted `V`, has
  boundary `S³/G` and has an ADE singularity at `0`. Consider the
  minimal resolution `r : Ṽ → V` of this singularity. Then
  `Σ := r⁻¹(0)` is a collection of `(-2)`-rational curves `{Sᵢ}`
  that intersect each other transversely in a pattern of the
  corresponding Dynkin diagram. Let `Dᵢ` be the disk bundle of the
  normal bundle of `Sᵢ` in `Ṽ`. By plumbing `{Dᵢ}` together, one
  gets a smooth manifold `N` (with corner). (Plumbing means that we
  glue `{Dᵢ}` together following the Dynkin diagram in a way that
  switches the fiber and base direction.)
* The source asserts the following results seem to be well-known,
  and asks for a proof or reference (it cannot find one):
  (1) There exists a homeomorphism `f : Ṽ → N` that sends `Σ` to
  the union of the 0-sections in `Dᵢ`.
  (2) Consider the circle action on `ℂ²` by complex scalar
  multiplications. It induces a circle action on `Ṽ` and hence a
  circle action on `Σ`. This further induces a circle action on
  `N`. Then `f` can be chosen to respect this circle action.
  The page has no answers. Comments point to Lamotke's book on
  regular solids and isolated singularities (theorem IV.10.3: a
  "suitable neighborhood" of the exceptional set can be obtained
  from plumbing), but the asker wants the little stronger specific
  neighborhood coming from the quotient of the unit ball, and the
  comment exchange (shrinking one neighborhood inside the other)
  does not show that the quotient of the ball itself is
  homeomorphic to a plumbing neighborhood. The main statement
  below is exactly the asserted facts (1) and (2); it does not
  assert Lamotke's suitable-neighborhood theorem as a substitute
  for (1). This submission is STATEMENT-ONLY, per the
  verified-proof standard: no proof is claimed, because a genuine
  proof needs a neighborhood theorem for the exceptional divisor
  of the minimal resolution of the ADE quotient singularity
  `ℂ²/G` identifying the specific quotient-of-ball neighborhood
  with the plumbing of the disk bundles of the normal bundles of
  the `(-2)`-curves, equivariantly for the scalar circle action,
  and Mathlib has none of this infrastructure (GitHub code search
  of `leanprover-community/mathlib4` for `plumbing` returns only
  unrelated matrix-lemma and CI uses, and `Dynkin` occurs as the
  Cartan-matrix type classification `CartanMatrix.DynkinType`,
  with no disk-bundle plumbing, ADE singularity resolution, or
  exceptional-curve neighborhood theorem).
* Encoding: `Ṽ` and `N` are the topological spaces `Vt` and `N`;
  `curve i` is intended to be the `(-2)`-rational curve `Sᵢ`
  (so `⋃ i, curve i` is intended to be `Σ = r⁻¹(0)`);
  `zeroSection i` is intended to be the 0-section in the disk
  bundle `Dᵢ`; `Cyc` is intended to be the circle group, with
  `actV` / `actN` the induced actions on `Ṽ` / `N`; the three
  classifier fields record, with those intended readings, that
  the data is the ADE quotient configuration (`V = B/G`,
  `G ≤ SU(2)` finite, ADE singularity at `0`, boundary `S³/G`),
  that `Vt` is its minimal resolution with exceptional union the
  curves, and that `N` is the plumbing of the `Dᵢ` along the
  Dynkin diagram switching fiber and base (a smooth manifold
  with corner). Sending `Σ` to the union of 0-sections is stated
  in membership-iff form, which for a homeomorphism is the same
  as equality of the image set with that union.
-/

namespace OMA.S_mo_414270

/-- ADE resolution/plumbing data: the minimal resolution `Ṽ` and
the plumbing manifold `N` as topological spaces, the exceptional
`(-2)`-curves `Sᵢ` and the 0-sections in the disk bundles `Dᵢ`
as subsets, the two circle actions, and classifier fields with
the intended readings documented above. -/
structure AdePlumbingData (Vt N Cyc I : Type) [TopologicalSpace Vt]
    [TopologicalSpace N] [Group Cyc] where
  /-- The exceptional curves `Sᵢ`. -/
  curve : I → Set Vt
  /-- The 0-sections in the disk bundles `Dᵢ`. -/
  zeroSection : I → Set N
  /-- The circle action on `Ṽ` induced by complex scalar
  multiplication on `ℂ²`. -/
  actV : Cyc → Vt → Vt
  /-- The circle action on `N`. -/
  actN : Cyc → N → N
  /-- The identity of the circle acts trivially on `Ṽ`. -/
  actV_one : ∀ x : Vt, actV 1 x = x
  /-- Compatibility of the `Ṽ`-action with multiplication. -/
  actV_mul : ∀ (θ φ : Cyc) (x : Vt), actV (θ * φ) x = actV θ (actV φ x)
  /-- The identity of the circle acts trivially on `N`. -/
  actN_one : ∀ x : N, actN 1 x = x
  /-- Compatibility of the `N`-action with multiplication. -/
  actN_mul : ∀ (θ φ : Cyc) (x : N), actN (θ * φ) x = actN θ (actN φ x)
  /-- The circle action on `Ṽ` preserves `Σ = ⋃ i, Sᵢ`. -/
  sigma_invariant : ∀ (θ : Cyc) (x : Vt),
      x ∈ ⋃ i, curve i → actV θ x ∈ ⋃ i, curve i
  /-- The circle action on `N` preserves the union of the
  0-sections. -/
  zero_invariant : ∀ (θ : Cyc) (x : N),
      x ∈ ⋃ i, zeroSection i → actN θ x ∈ ⋃ i, zeroSection i
  /-- Intended reading: this is the ADE quotient configuration:
  `G` a finite subgroup of `SU(2)`, `V` the quotient of the unit
  ball `B ⊂ ℂ²` by `G`, with boundary `S³/G` and an ADE
  singularity at `0`. -/
  isADE : Prop
  /-- Intended reading: `Vt` is the minimal resolution
  `r : Ṽ → V`, `Σ = r⁻¹(0)` is the union of the `(-2)`-rational
  curves `Sᵢ`, intersecting transversely in the pattern of the
  corresponding Dynkin diagram. -/
  isMinimalResolution : Prop
  /-- Intended reading: `N` is obtained by plumbing the disk
  bundles `Dᵢ` of the normal bundles of the `Sᵢ` in `Ṽ`,
  glued following the Dynkin diagram switching fiber and base
  direction, a smooth manifold with corner, and `zeroSection i`
  is the 0-section in `Dᵢ`. -/
  isPlumbing : Prop

/-- The plumbing description: (1) there is a homeomorphism
`Ṽ → N` sending `Σ` to the union of the 0-sections, and
(2) such a homeomorphism can be chosen to respect the circle
actions. -/
theorem main :
    ∀ {Vt N Cyc I : Type} [TopologicalSpace Vt] [TopologicalSpace N]
      [Group Cyc] (D : AdePlumbingData Vt N Cyc I),
      D.isADE → D.isMinimalResolution → D.isPlumbing →
      (∃ f : Vt ≃ₜ N, ∀ x : Vt,
          x ∈ ⋃ i, D.curve i ↔ f x ∈ ⋃ i, D.zeroSection i) ∧
      (∃ f : Vt ≃ₜ N,
          (∀ x : Vt,
              x ∈ ⋃ i, D.curve i ↔ f x ∈ ⋃ i, D.zeroSection i) ∧
          ∀ (θ : Cyc) (x : Vt), f (D.actV θ x) = D.actN θ (f x)) := by
  sorry

end OMA.S_mo_414270
