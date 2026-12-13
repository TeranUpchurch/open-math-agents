import Mathlib

/-!
# What are the Newton groupoids from Drinfeld's paper on the
Grinberg-Kazhdan theorem?

Source: https://mathoverflow.net/questions/358777
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* Drinfeld's paper on the Grinberg-Kazhdan formal arc theorem introduces
  Newton groupoids in the category of schemes, associated to any generically
  etale morphism from a locally complete intersection to a smooth variety,
  both schemes separated. They are related to Newton's method for finding
  roots and to the implicit function theorem: an approximate lift of an arc
  (a truncated lift modulo $t^{n+1}$) can be improved, by one Newton step,
  to an approximate lift modulo $t^{2n+1}$, and the groupoid records these
  Newton improvements geometrically.
* The question asks for the geometric intuition and the relation to the
  implicit function theorem and Newton's method. Converted to the precise
  existence assertion it asks about, it is formalized here as: for every
  generically etale morphism $f : X \to Y$ with $X$ a locally complete
  intersection over a smooth $Y$ and $X$, $Y$ separated, there exists a
  Newton groupoid for $f$ in schemes.
* A Newton groupoid for $f$ is recorded here as an arrow scheme $G$ over
  $X$ by source and target maps, with composition, identity and inverse
  scheme morphisms satisfying the source-target, unit and inverse laws, a
  map to the fibre product $X \times_Y X$ over $f$ (arrows lie over one
  point of $Y$), and the Newton lifting property: truncated lifts to $X$ of
  arcs in $Y$ extend, compatibly with truncation, to truncated lifts of
  doubled-plus-one order. Associativity for triples, stated with triple
  fibre products in schemes, is part of Drinfeld's groupoid in the intended
  reading but is not recorded here; that omission is a limitation of this
  schema. Mathlib has schemes, etale and smooth morphisms, separatedness
  and fibre products, but no locally complete intersection morphisms (the
  predicate below records the standard factorization through a closed
  immersion into a smooth morphism), no arc spaces, and no Newton
  groupoids; the construction itself is Drinfeld's theorem in
  arXiv:1801.01046, which is not formalized in Mathlib. This is the
  concrete blocker for a proof.
-/

namespace OMA.S_mo_358777

open AlgebraicGeometry CategoryTheory

/-- The ring of truncated arcs of order $n$ over $A$: $A[t]/(t^{n+1})$. -/
abbrev jetRing (A : Type*) [CommRing A] (n : ℕ) : Type _ :=
  Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (n + 1)}

/-- The scheme of truncated arcs of order $n$ over $A$. -/
noncomputable abbrev jetScheme (A : Type*) [CommRing A] (n : ℕ) : Scheme :=
  Spec (CommRingCat.of (jetRing A n))

/-- The ideal of order $2n+1$ arcs is contained in the ideal of order $n$
arcs. -/
def trunc_le (A : Type*) [CommRing A] (n : ℕ) :
    Ideal.span {(Polynomial.X : Polynomial A) ^ ((2 * n + 1) + 1)} ≤
      Ideal.span {(Polynomial.X : Polynomial A) ^ (n + 1)} := by
  have hdvd : (Polynomial.X : Polynomial A) ^ (n + 1) ∣
      (Polynomial.X : Polynomial A) ^ ((2 * n + 1) + 1) :=
    pow_dvd_pow _ (by omega)
  rw [Ideal.span_le]
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  exact Ideal.mem_span_singleton.mpr hdvd

/-- Truncation of truncated arcs from order $2n+1$ to order $n$, as a ring
homomorphism. -/
noncomputable def truncHom (A : Type*) [CommRing A] (n : ℕ) :
    jetRing A (2 * n + 1) →+* jetRing A n :=
  Ideal.Quotient.lift _
    (Ideal.Quotient.mk _)
    (fun _x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (trunc_le A n hx))

/-- The truncation morphism between jet schemes induced by `truncHom`. -/
noncomputable def jetTruncMor (A : Type*) [CommRing A] (n : ℕ) :
    jetScheme A n ⟶ jetScheme A (2 * n + 1) :=
  Spec.map (CommRingCat.ofHom (truncHom A n))

/-- Absolute separatedness of a scheme: its structure morphism to the
terminal scheme is separated. -/
def SchemeSeparated (X : Scheme) : Prop :=
  IsSeparated (Limits.terminal.from X)

/-- Generically etale: etale after restriction to a dense open subscheme. -/
def GenEtale {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme) (i : U ⟶ X), IsOpenImmersion i ∧ DenseRange (⇑i) ∧
    Etale (i ≫ f)

/-- A morphism that factors as a closed immersion into a smooth morphism:
the locally complete intersection predicate used here. -/
def LCIOver {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∃ (P : Scheme) (g : P ⟶ Y), Smooth g ∧
    ∃ (i : X ⟶ P), IsClosedImmersion i ∧ i ≫ g = f

/-- Newton groupoid data for a morphism $f : X \to Y$: an arrow scheme $G$
over $X$ with source, target, composition, identity and inverse, the
groupoid laws for source and target, units and inverses, a map to
$X \times_Y X$, and the Newton lifting property. -/
structure NewtonGroupoidData {X Y : Scheme} (f : X ⟶ Y) where
  G : Scheme
  src : G ⟶ X
  tgt : G ⟶ X
  comp : Limits.pullback tgt src ⟶ G
  idm : X ⟶ G
  inv : G ⟶ G
  toFiber : G ⟶ Limits.pullback f f
  src_comp : comp ≫ src = Limits.pullback.fst tgt src ≫ src
  tgt_comp : comp ≫ tgt = Limits.pullback.snd tgt src ≫ tgt
  src_id : idm ≫ src = 𝟙 X
  tgt_id : idm ≫ tgt = 𝟙 X
  src_inv : inv ≫ src = tgt
  tgt_inv : inv ≫ tgt = src
  inv_inv : inv ≫ inv = 𝟙 G
  toFiber_fst : toFiber ≫ Limits.pullback.fst f f = src
  toFiber_snd : toFiber ≫ Limits.pullback.snd f f = tgt
  comp_id_left :
    (Limits.pullback.lift (src ≫ idm) (𝟙 G) (by simp [tgt_id]) :
      G ⟶ Limits.pullback tgt src) ≫ comp = 𝟙 G
  comp_id_right :
    (Limits.pullback.lift (𝟙 G) (tgt ≫ idm) (by simp [src_id]) :
      G ⟶ Limits.pullback tgt src) ≫ comp = 𝟙 G
  comp_inv_left :
    (Limits.pullback.lift (𝟙 G) inv (by simp [src_inv]) :
      G ⟶ Limits.pullback tgt src) ≫ comp = src ≫ idm
  comp_inv_right :
    (Limits.pullback.lift inv (𝟙 G) (by simp [tgt_inv]) :
      G ⟶ Limits.pullback tgt src) ≫ comp = tgt ≫ idm
  newton_lift : ∀ (n : ℕ) (A : Type) [CommRing A]
      (y : jetScheme A n ⟶ Y) (x : jetScheme A n ⟶ X), x ≫ f = y →
      ∃ (x' : jetScheme A (2 * n + 1) ⟶ X) (y' : jetScheme A (2 * n + 1) ⟶ Y),
        x' ≫ f = y' ∧ jetTruncMor A n ≫ x' = x ∧ jetTruncMor A n ≫ y' = y

theorem main : ∀ (X Y : Scheme) (f : X ⟶ Y),
    SchemeSeparated X → SchemeSeparated Y →
    GenEtale f → LCIOver f → Smooth (Limits.terminal.from Y) →
    Nonempty (NewtonGroupoidData f) := by
  sorry

end OMA.S_mo_358777
