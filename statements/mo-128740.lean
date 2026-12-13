import Mathlib

/-!
# Homotopy-theoretic measure of operations on sheaves failing to be sheaves

Source: https://mathoverflow.net/questions/128740
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* For a topological space $X$ with a sheaf of rings $\mathscr{O}_X$ and
  $\mathscr{O}_X$-modules $\mathscr{F}, \mathscr{G}$, the presheaf
  $U \mapsto \mathscr{F}(U) \otimes_{\mathscr{O}(U)} \mathscr{G}(U)$ is
  usually not a sheaf (the source gives $\mathbb{P}^1_k$ with
  $\mathscr{O}(n), \mathscr{O}(m)$, $n,m>0$), and
  $\mathscr{F} \otimes_{\mathscr{O}_X} \mathscr{G}$ denotes its associated
  sheaf. The general question, whether some obstruction theory or
  homotopy-theoretic gadget explains when colimit constructions in
  presheaves fail to be sheaves, is admitted in the source to be rather
  vague, so this formalization encodes the two specific questions the
  source gives as special cases, and records that limitation.
* First specific question: for $X$ topological (perhaps locally compact
  Hausdorff) with $\mathscr{O}_X$ the continuous complex-valued functions,
  are there homotopy-theoretic conditions on $X$ ensuring the tensor
  presheaf is already a sheaf for any two nice (finite-type or coherent)
  $\mathscr{O}_X$-modules (and likewise for direct sum presheaves)?
* Second specific question: for a scheme $X$ and quasicoherent
  $\mathscr{F}, \mathscr{G}$, are there conditions on $X$ such that
  $U \mapsto \mathscr{F}(U) \otimes_{\mathscr{O}_X(U)} \mathscr{G}(U)$ is
  already a sheaf, and is there a non-affine example? The comments correct
  a naive guess: on affine opens the presheaf agrees with the sheaf tensor
  product for quasicoherent sheaves (Bell), hence also on quasicompact
  opens, but Brandenburg disputes that affineness of $X$ suffices for
  general opens (try $\bigcup_i D(x_i)$ in $\mathrm{Spec}\,k[x_1,x_2,
  \dots]$), and the asker agrees the presheaf is a sheaf when every open
  is affine, which almost never happens, asking for a weaker hypothesis.
* Encoding: section families are recorded directly (types of sections over
  opens with restriction maps), the sheaf condition is the usual equalizer
  condition for covers, and the tensor presheaf sections are the tensor
  products of sections. The affine identification is recorded as a field:
  on affine opens the tensor presheaf sections are identified with the
  associated sheaf tensor sections, compatibly with restriction on pure
  tensors (the Bell fact for quasicoherent sheaves). The theorem asked is
  the asker's sufficient condition: when every open is affine, that
  identification propagates along covers and the tensor presheaf is
  already a sheaf. Mathlib has sheaves of modules, but the elementary
  section-family formulation here keeps the restriction compatibilities
  explicit; no homotopy-theoretic gadget is formalized, as none is
  specified in the source.
-/

namespace OMA.S_mo_128740

open TopologicalSpace
open scoped TensorProduct

universe u

/-- The sheaf equalizer condition for a family of section types with
restriction maps, over one cover: compatible families over the pieces glue
uniquely. -/
def SheafEq {X : Type*} [TopologicalSpace X] (S : Opens X → Type*)
    (res : ∀ {U V : Opens X}, V ≤ U → S U → S V)
    (U : Opens X) (ι : Type*) (V : ι → Opens X) (hV : ∀ i, V i ≤ U) : Prop :=
  ∀ s : ∀ i, S (V i),
    (∀ i j, res (show V i ⊓ V j ≤ V i from inf_le_left) (s i) =
      res (show V i ⊓ V j ≤ V j from inf_le_right) (s j)) →
    ∃! t : S U, ∀ i, res (hV i) t = s i

/-- Section data for the tensor presheaf question: a sheaf of rings
recorded by its section rings `Osec`, three module section families
`Fsec`, `Gsec` and the associated sheaf tensor sections `Tsec`, with
restrictions, the sheaf conditions for the three module families, an
affineness predicate on opens, and the affine identification of tensor
sections with sheaf tensor sections on pure tensors. -/
structure TensorSheafData (X : Type u) [TopologicalSpace X] where
  Osec : Opens X → Type
  Fsec : Opens X → Type
  Gsec : Opens X → Type
  Tsec : Opens X → Type
  [instO : ∀ U, CommRing (Osec U)]
  [instFadd : ∀ U, AddCommGroup (Fsec U)]
  [instFmod : ∀ U, Module (Osec U) (Fsec U)]
  [instGadd : ∀ U, AddCommGroup (Gsec U)]
  [instGmod : ∀ U, Module (Osec U) (Gsec U)]
  [instTadd : ∀ U, AddCommGroup (Tsec U)]
  [instTmod : ∀ U, Module (Osec U) (Tsec U)]
  resO : ∀ {U V : Opens X}, V ≤ U → Osec U → Osec V
  resO_add : ∀ {U V : Opens X} (h : V ≤ U) (a b : Osec U),
    resO h (a + b) = resO h a + resO h b
  resO_mul : ∀ {U V : Opens X} (h : V ≤ U) (a b : Osec U),
    resO h (a * b) = resO h a * resO h b
  resO_one : ∀ {U V : Opens X} (h : V ≤ U), resO h 1 = 1
  resO_id : ∀ (U : Opens X) (a : Osec U), resO (le_refl U) a = a
  resO_comp : ∀ {U V W : Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (a : Osec U),
    resO h1 (resO h2 a) = resO (le_trans h1 h2) a
  resF : ∀ {U V : Opens X}, V ≤ U → Fsec U → Fsec V
  resF_add : ∀ {U V : Opens X} (h : V ≤ U) (x y : Fsec U),
    resF h (x + y) = resF h x + resF h y
  resF_zero : ∀ {U V : Opens X} (h : V ≤ U), resF h 0 = 0
  resF_smul : ∀ {U V : Opens X} (h : V ≤ U) (a : Osec U) (m : Fsec U),
    resF h (a • m) = (resO h a) • resF h m
  resF_id : ∀ (U : Opens X) (m : Fsec U), resF (le_refl U) m = m
  resF_comp : ∀ {U V W : Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (m : Fsec U),
    resF h1 (resF h2 m) = resF (le_trans h1 h2) m
  resG : ∀ {U V : Opens X}, V ≤ U → Gsec U → Gsec V
  resG_add : ∀ {U V : Opens X} (h : V ≤ U) (x y : Gsec U),
    resG h (x + y) = resG h x + resG h y
  resG_zero : ∀ {U V : Opens X} (h : V ≤ U), resG h 0 = 0
  resG_smul : ∀ {U V : Opens X} (h : V ≤ U) (a : Osec U) (m : Gsec U),
    resG h (a • m) = (resO h a) • resG h m
  resG_id : ∀ (U : Opens X) (m : Gsec U), resG (le_refl U) m = m
  resG_comp : ∀ {U V W : Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (m : Gsec U),
    resG h1 (resG h2 m) = resG (le_trans h1 h2) m
  resT : ∀ {U V : Opens X}, V ≤ U → Tsec U → Tsec V
  resT_add : ∀ {U V : Opens X} (h : V ≤ U) (x y : Tsec U),
    resT h (x + y) = resT h x + resT h y
  resT_zero : ∀ {U V : Opens X} (h : V ≤ U), resT h 0 = 0
  resT_smul : ∀ {U V : Opens X} (h : V ≤ U) (a : Osec U) (m : Tsec U),
    resT h (a • m) = (resO h a) • resT h m
  resT_id : ∀ (U : Opens X) (m : Tsec U), resT (le_refl U) m = m
  resT_comp : ∀ {U V W : Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (m : Tsec U),
    resT h1 (resT h2 m) = resT (le_trans h1 h2) m
  sheafF : ∀ (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U),
    SheafEq Fsec resF U ι V hV
  sheafG : ∀ (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U),
    SheafEq Gsec resG U ι V hV
  sheafT : ∀ (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U),
    SheafEq Tsec resT U ι V hV
  affine : Opens X → Prop
  affineEquiv : ∀ U, affine U → (Fsec U ⊗[Osec U] Gsec U) ≃ₗ[Osec U] Tsec U
  affineEquiv_tmul : ∀ {U V : Opens X} (h : V ≤ U) (hU : affine U) (hV : affine V)
      (f : Fsec U) (g : Gsec U),
      affineEquiv V hV (resF h f ⊗ₜ[Osec V] resG h g) =
        resT h (affineEquiv U hU (f ⊗ₜ[Osec U] g))

/-- Section rings are commutative rings, for instance synthesis. -/
instance instOsecComm {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : CommRing (D.Osec U) :=
  D.instO U

/-- Restriction of section rings sends zero to zero. -/
def resO_zero {X : Type*} [TopologicalSpace X] (D : TensorSheafData X)
    {U V : Opens X} (h : V ≤ U) : D.resO h 0 = 0 := by
  have h0 := D.resO_add h (0 : D.Osec U) 0
  rw [add_zero] at h0
  calc D.resO h 0 = D.resO h 0 + D.resO h 0 - D.resO h 0 := by
        simp
    _ = 0 := by rw [← h0, sub_self]

/-- The restriction ring homomorphism of section rings. -/
noncomputable def resOHom {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) {U V : Opens X} (h : V ≤ U) :
    D.Osec U →+* D.Osec V := by
  letI := D.instO U
  letI := D.instO V
  exact { toFun := D.resO h, map_one' := D.resO_one h,
          map_mul' := (fun a b => D.resO_mul h a b),
          map_zero' := resO_zero D h,
          map_add' := (fun a b => D.resO_add h a b) }

/-- First module sections are additive groups, for instance synthesis. -/
instance instFsecAdd {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : AddCommGroup (D.Fsec U) :=
  D.instFadd U

/-- First module sections are modules, for instance synthesis. -/
instance instFsecMod {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : Module (D.Osec U) (D.Fsec U) :=
  D.instFmod U

/-- Second module sections are additive groups, for instance synthesis. -/
instance instGsecAdd {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : AddCommGroup (D.Gsec U) :=
  D.instGadd U

/-- Second module sections are modules, for instance synthesis. -/
instance instGsecMod {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : Module (D.Osec U) (D.Gsec U) :=
  D.instGmod U

/-- Sections of the tensor presheaf over an open. -/
abbrev tensorSec {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : Type _ :=
  @TensorProduct (D.Osec U) _ (D.Fsec U) (D.Gsec U) _ _ _ _

/-- Sheaf tensor sections are additive groups, for instance synthesis. -/
instance instTsecAdd {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : AddCommGroup (D.Tsec U) :=
  D.instTadd U

/-- Sheaf tensor sections are modules over the section ring, for instance
synthesis. -/
instance instTsecMod {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : Module (D.Osec U) (D.Tsec U) :=
  D.instTmod U

/-- Tensor presheaf sections are additive groups, for instance synthesis. -/
instance instTensorSecAdd {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : AddCommGroup (tensorSec D U) :=
  inferInstanceAs (AddCommGroup (D.Fsec U ⊗[D.Osec U] D.Gsec U))

/-- Tensor presheaf sections are modules over the section ring, for
instance synthesis. -/
instance instTensorSecMod {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) (U : Opens X) : Module (D.Osec U) (tensorSec D U) :=
  inferInstanceAs (Module (D.Osec U) (D.Fsec U ⊗[D.Osec U] D.Gsec U))

/-- Restriction of tensor presheaf sections, as a function. -/
noncomputable def tensorResFun {X : Type*} [TopologicalSpace X]
    (D : TensorSheafData X) {U V : Opens X} (h : V ≤ U) :
    tensorSec D U → tensorSec D V := by
  letI := D.instO U
  letI := D.instO V
  letI := D.instFadd U
  letI := D.instFmod U
  letI := D.instGadd U
  letI := D.instGmod U
  letI := D.instFadd V
  letI := D.instFmod V
  letI := D.instGadd V
  letI := D.instGmod V
  letI := Module.compHom (D.Fsec V ⊗[D.Osec V] D.Gsec V) (resOHom D h)
  exact fun x => TensorProduct.lift
    (show D.Fsec U →ₗ[D.Osec U] D.Gsec U →ₗ[D.Osec U]
        (D.Fsec V ⊗[D.Osec V] D.Gsec V) from
      { toFun := fun f =>
          { toFun := fun g => D.resF h f ⊗ₜ[D.Osec V] D.resG h g
            map_add' := fun g₁ g₂ => by
              rw [D.resG_add, TensorProduct.tmul_add]
            map_smul' := fun a g => by
              show D.resF h f ⊗ₜ[D.Osec V] D.resG h (a • g) =
                a • (D.resF h f ⊗ₜ[D.Osec V] D.resG h g)
              rw [D.resG_smul, TensorProduct.tmul_smul]
              rfl }
        map_add' := fun f₁ f₂ => by
          ext g
          show D.resF h (f₁ + f₂) ⊗ₜ[D.Osec V] D.resG h g =
            D.resF h f₁ ⊗ₜ[D.Osec V] D.resG h g +
              D.resF h f₂ ⊗ₜ[D.Osec V] D.resG h g
          rw [D.resF_add, TensorProduct.add_tmul]
        map_smul' := fun a f => by
          ext g
          show D.resF h (a • f) ⊗ₜ[D.Osec V] D.resG h g =
            a • (D.resF h f ⊗ₜ[D.Osec V] D.resG h g)
          rw [D.resF_smul, ← TensorProduct.smul_tmul']
          rfl }) x

theorem main : ∀ (X : Type u) [TopologicalSpace X] (D : TensorSheafData X),
    (∀ U : Opens X, D.affine U) →
    (∀ (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U),
      SheafEq (tensorSec D) (fun {U V} h => tensorResFun D h) U ι V hV) ∧
    (∀ U : Opens X, D.affine U →
      Nonempty (tensorSec D U ≃ₗ[D.Osec U] D.Tsec U)) := by
  sorry

end OMA.S_mo_128740
