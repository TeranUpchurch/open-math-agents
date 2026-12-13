import Mathlib

/-!
# Computer calculations in $A_\infty$ categories?

Source: https://mathoverflow.net/questions/91767
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks for a good computer program for calculations in
  $A_\infty$ categories: explicit calculations (minimal $A_\infty$
  structures on Ext-algebras of quiver representations, morphism spaces
  between $A_\infty$ modules, multiplications on twisted complexes) are
  bookkeeping with horrific signs and the combinatorics of trees. Cited
  implementations are Seidel's Python script (in his proof of mirror
  symmetry for the quartic K3 surface), Vejdemo-Johansson's Haskell code
  and the Magma implementation for group cohomology, and Bartholdi's
  program for minimal $A_\infty$ structures on Ext-algebras (comments).
* Converted to the precise existence assertion it asks about: for every
  finite-dimensional differential graded algebra (encoded concretely on
  $\\mathbb{Q}^m$ with a basis differential, product and integer degrees),
  there exist minimal $A_\\infty$ operations (multilinear operations
  $m_n$ satisfying the $A_\\infty$ relations, with $m_1 = 0$ and $m_2$ the
  product up to a boundary) and a computable program, formalized as a
  `Computable` function on natural-number encodings, that computes every
  $m_n$ on basis inputs from the encoding of the input. Planar rooted
  trees, their leaf decompositions, evaluations of tree compositions of
  the operations, and Koszul signs from leaf degrees are defined below as
  the bookkeeping datatypes; the relations are stated in insertion form
  (sums over two-block insertions of one operation into another, with
  shifted-degree signs), which is the usual equivalent form of the tree
  sums. Sign conventions for the tree sign are the ones defined by
  `treeSign` below; conventions vary in the literature and this choice is
  recorded here.
* Mathlib has computability theory (`Computable`, encodings of rationals
  by naturals) and homological algebra, but no $A_\\infty$ structures,
  minimal models or homological perturbation API, so the existence and
  computability above are the unproved content, formalized
  statement-only. This is the concrete blocker for a proof.
-/

namespace OMA.S_mo_91767

/-- Planar rooted trees: a leaf, or a node with finitely many ordered
subtrees. -/
inductive PlanarTree where
  | leaf : PlanarTree
  | node : ∀ {n : ℕ}, (Fin n → PlanarTree) → PlanarTree

/-- The number of leaves of a planar tree. -/
def treeLeaves : PlanarTree → ℕ
  | .leaf => 1
  | .node t => ∑ i, treeLeaves (t i)

/-- Evaluation of a planar tree of operations on inputs indexed by its
leaves. -/
def evalTree {m : ℕ} (mops : ∀ n, (Fin n → (Fin m → ℚ)) → (Fin m → ℚ)) :
    ∀ (t : PlanarTree), (Fin (treeLeaves t) → (Fin m → ℚ)) → (Fin m → ℚ)
  | .leaf, inputs => inputs ⟨0, by decide⟩
  | .node t, inputs =>
      mops _ (fun i => evalTree mops (t i)
        (fun k => inputs (finSigmaFinEquiv ⟨i, k⟩)))

/-- Offset of the leaves of the $i$-th subtree in a node. -/
def childOff {n : ℕ} (t : Fin n → PlanarTree) (i : Fin n) : ℕ :=
  ∑ j, if j < i then treeLeaves (t j) else 0

/-- Total degree of the leaves of a subtree, from an offset. -/
def degSum (d : ℕ → ℤ) : ∀ (off : ℕ), PlanarTree → ℤ
  | off, .leaf => d off
  | off, .node t => ∑ i, degSum d (off + childOff t i) (t i)

/-- The Koszul sign of a planar tree for the given leaf degrees: the
product of the subtree signs times $(-1)$ to the sum over pairs of
subtrees of the product of their leaf-degree sums. -/
def treeSign (d : ℕ → ℤ) : ∀ (off : ℕ), PlanarTree → ℤ
  | _, .leaf => 1
  | off, .node t =>
      (∏ i, treeSign d (off + childOff t i) (t i)) *
        (if Even (∑ i, ∑ j, if i < j then
            degSum d (off + childOff t i) (t i) *
              degSum d (off + childOff t j) (t j) else 0) then 1 else -1)

/-- A finite differential graded algebra on $\\mathbb{Q}^m$: a differential
of square zero, an associative product satisfying the Leibniz rule with
basis-degree signs, and a degree for each basis element, with the
differential raising degree by one. -/
structure DGData (m : ℕ) where
  d : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ)
  d_sq : d ∘ₗ d = 0
  μ : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ)
  μ_assoc : ∀ x y z, μ (μ x y) z = μ x (μ y z)
  deg : Fin m → ℤ
  d_deg : ∀ i k, deg k ≠ deg i + 1 → (d (Pi.single i (1 : ℚ))) k = 0
  leibniz : ∀ i j, d (μ (Pi.single i (1 : ℚ)) (Pi.single j (1 : ℚ))) =
    μ (d (Pi.single i (1 : ℚ))) (Pi.single j (1 : ℚ)) +
      (-1 : ℚ) ^ (deg i).toNat •
        μ (Pi.single i (1 : ℚ)) (d (Pi.single j (1 : ℚ)))

/-- One insertion term in an $A_\\infty$ relation: an operation $m_{n_2}$
inserted as the $(j+1)$-th input of $m_{n_1+1+n_3}$, with shifted-degree
Koszul sign, applied to basis inputs. -/
def insertionTerm {m : ℕ}
    (mops : ∀ n, (Fin n → (Fin m → ℚ)) → (Fin m → ℚ)) (deg : Fin m → ℤ)
    (n n1 n2 n3 j : ℕ) (hsum : n1 + n2 + n3 = n) (hj : j ≤ n1)
    (idx : Fin n → Fin m) : (Fin m → ℚ) :=
  (if Even (∑ t ∈ Finset.range j,
      (if h : t < n then (deg (idx ⟨t, h⟩)).toNat + 1 else 0)) then
    (1 : ℚ) else -1) •
    mops (n1 + (1 + n3))
      (Fin.append
        (fun i : Fin n1 => Pi.single (idx ⟨i.val, by
          have hi := i.isLt; omega⟩) (1 : ℚ))
        (Fin.append
          (fun _ : Fin 1 => mops n2
            (fun i : Fin n2 => Pi.single (idx ⟨n1 + i.val, by
              have hi := i.isLt; omega⟩) (1 : ℚ)))
          (fun i : Fin n3 => Pi.single (idx ⟨n1 + n2 + i.val, by
            have hi := i.isLt; omega⟩) (1 : ℚ))))

/-- Minimal $A_\\infty$ operations on a finite differential graded algebra:
multilinear operations $m_n$ satisfying the $A_\\infty$ relations in
insertion form, with $m_1 = 0$, and $m_2$ agreeing with the product up to
a boundary on basis inputs. -/
structure AInfOps {m : ℕ} (D : DGData m) where
  mops : ∀ n, (Fin n → (Fin m → ℚ)) → (Fin m → ℚ)
  multilinear_add : ∀ (n : ℕ) (i : Fin n) (xs : Fin n → (Fin m → ℚ))
      (x y : Fin m → ℚ),
      mops n (Function.update xs i (x + y)) =
        mops n (Function.update xs i x) + mops n (Function.update xs i y)
  multilinear_smul : ∀ (n : ℕ) (i : Fin n) (xs : Fin n → (Fin m → ℚ))
      (c : ℚ) (x : Fin m → ℚ),
      mops n (Function.update xs i (c • x)) =
        c • mops n (Function.update xs i x)
  minimal : ∀ xs : Fin 1 → (Fin m → ℚ), mops 1 xs = 0
  prod_homotopy : ∀ i j : Fin m,
      mops 2 ![Pi.single i (1 : ℚ), Pi.single j (1 : ℚ)] -
          D.μ (Pi.single i (1 : ℚ)) (Pi.single j (1 : ℚ)) ∈
        LinearMap.range D.d
  ainf_relations : ∀ (n : ℕ) (idx : Fin n → Fin m),
      ∑ p ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ
          (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
        (if h : p.1 + p.2.1 + p.2.2.1 = n ∧ 0 < p.2.1 ∧ p.2.2.2 ≤ p.1 then
          insertionTerm mops D.deg n p.1 p.2.1 p.2.2.1 p.2.2.2 h.1 h.2.2 idx
        else 0) = 0

/-- Encoding of a rational number as a natural number. -/
def encodeRat (q : ℚ) : ℕ :=
  Nat.pair (if 0 ≤ q.num then 2 * q.num.natAbs else 2 * q.num.natAbs + 1) q.den

/-- Encoding of a list of naturals as a natural number. -/
def encodeList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeList l)

/-- Encoding of an element of $\\mathbb{Q}^m$ as a natural number. -/
def encodeElem {m : ℕ} (x : Fin m → ℚ) : ℕ :=
  encodeList (List.ofFn fun i => encodeRat (x i))

theorem main : ∀ (m : ℕ) (D : DGData m),
    ∃ (ops : AInfOps D) (f : ℕ → ℕ), Computable f ∧
      ∀ (n : ℕ) (idx : Fin n → Fin m),
        f (encodeList (n :: List.ofFn fun i => (idx i).val)) =
          encodeElem (ops.mops n (fun i => Pi.single (idx i) (1 : ℚ))) := by
  sorry

end OMA.S_mo_91767
