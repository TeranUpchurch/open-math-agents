import OMAStatements.S_mo_514280

-- Problem: What property of Δ_inj -> Δ implies that the forgetful functor from categories to semicategories admits a right adjoint?
-- Upstream: statements/mo-514280.lean (declaration OMA.S_mo_514280.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory Opposite Simplicial SimplexCategory OMA.S_mo_514280

universe u

namespace OMA_mo_514280

def castHom {C : Semicategory.{u}} {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (f : C.Hom a b) : C.Hom a' b' :=
  cast (by rw [ha, hb]) f

lemma castHom_trans {C : Semicategory.{u}} {a a' a'' b b' b'' : C.Obj}
    (ha1 : a = a') (ha2 : a' = a'') (hb1 : b = b') (hb2 : b' = b'') (f : C.Hom a b) :
    castHom ha2 hb2 (castHom ha1 hb1 f) = castHom (ha1.trans ha2) (hb1.trans hb2) f := by
  subst ha1; subst ha2; subst hb1; subst hb2; rfl

lemma castHom_comp {C : Semicategory.{u}} {a a' b b' c c' : C.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c') (f : C.Hom a b) (g : C.Hom b c) :
    C.comp (castHom ha hb f) (castHom hb hc g) = castHom ha hc (C.comp f g) := by
  subst ha; subst hb; subst hc; rfl

lemma eq_castHom_symm {C : Semicategory.{u}} {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') {f : C.Hom a b} {g : C.Hom a' b'}
    (h : castHom ha hb f = g) : f = castHom ha.symm hb.symm g := by
  subst ha; subst hb; exact h

lemma semiSimplex_eq_edge {C : Semicategory.{u}} {n : ℕ} {s t : SemiSimplex C n}
    (h : s = t) {i j : Fin (n + 1)} (hij : i < j) {a b : C.Obj}
    (ha : s.vertex i = a) (hb : s.vertex j = b)
    (ha' : t.vertex i = a) (hb' : t.vertex j = b) :
    castHom ha hb (s.edge hij) = castHom ha' hb' (t.edge hij) := by
  subst h; rfl

lemma semiSimplex_ext {C : Semicategory.{u}} {n : ℕ} {x y : SemiSimplex C n}
    (hv : ∀ i, x.vertex i = y.vertex i)
    (he : ∀ {i j : Fin (n + 1)} (hij : i < j),
      castHom (hv i) (hv j) (x.edge hij) = y.edge hij) : x = y := by
  cases x with | mk vx ex tx =>
  cases y with | mk vy ey ty =>
  have hv' : vx = vy := funext hv
  subst hv'
  have he' : @ex = @ey := by
    funext i j hij
    exact he hij
  subst he'
  rfl

lemma map_comp_op_eq {X : SSet.{u}} {a b c : ℕ}
    (f : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (g : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌)
    (h : (⦋a⦌ : SimplexCategory) ⟶ ⦋c⦌) (heq : f ≫ g = h)
    (x : X.obj (op ⦋c⦌)) :
    X.map f.op (X.map g.op x) = X.map h.op x := by
  rw [← heq, op_comp, Functor.map_comp_apply]

-- Part 1: Idempotent splitting completion Kar(C) of a semicategory C

structure Kar (C : Semicategory.{u}) : Type u where
  obj : C.Obj
  idem : C.Hom obj obj
  idem_comp : C.comp idem idem = idem

structure KarHom {C : Semicategory.{u}} (X Y : Kar C) : Type u where
  hom : C.Hom X.obj Y.obj
  comp_left : C.comp X.idem hom = hom
  comp_right : C.comp hom Y.idem = hom

lemma KarHom.ext {C : Semicategory.{u}} {X Y : Kar C} {f g : KarHom X Y}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

lemma Kar.ext {C : Semicategory.{u}} {X Y : Kar C}
    (ho : X.obj = Y.obj) (hi : castHom ho ho X.idem = Y.idem) : X = Y := by
  cases X; cases Y; dsimp at ho; subst ho; dsimp [castHom] at hi; subst hi; rfl

instance (C : Semicategory.{u}) : Category.{u, u} (Kar C) where
  Hom := KarHom
  id X := ⟨X.idem, X.idem_comp, X.idem_comp⟩
  comp f g := ⟨C.comp f.hom g.hom, by rw [← C.assoc, f.comp_left], by rw [C.assoc, g.comp_right]⟩
  id_comp f := KarHom.ext f.comp_left
  comp_id f := KarHom.ext f.comp_right
  assoc f g h := KarHom.ext (C.assoc f.hom g.hom h.hom)

lemma kar_conj_eqToHom {C : Semicategory.{u}} {X X' Y Y' : Kar C}
    (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm).hom =
      castHom (congrArg Kar.obj hX.symm) (congrArg Kar.obj hY.symm) f.hom := by
  subst hX; subst hY
  change C.comp X.idem (C.comp f.hom Y.idem) = f.hom
  rw [f.comp_right, f.comp_left]

-- Part 2: Simplicial and semi-simplicial maps

def vert {n : ℕ} (i : Fin (n + 1)) : (⦋0⦌ₛ : SemiSimplexCategory) ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm
    ⟨⟨fun _ : Fin 1 => i, fun a b _ => by fin_cases a; fin_cases b; rfl⟩,
      fun {a b} => by fin_cases a; fin_cases b; simp⟩

def pairHom {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun a => if a = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

def pairSemiHom {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    (⦋1⦌ₛ : SemiSimplexCategory) ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun a : Fin 2 => if a = 0 then i else j)
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all))

def tripleHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    (⦋2⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun a => if a = 0 then i else if a = 1 then j else k, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij.trans hjk]⟩

def face01 : (⦋1⦌ₛ : SemiSimplexCategory) ⟶ ⦋2⦌ₛ :=
  pairSemiHom (by decide : (0 : Fin 3) < 1)

def face12 : (⦋1⦌ₛ : SemiSimplexCategory) ⟶ ⦋2⦌ₛ :=
  pairSemiHom (by decide : (1 : Fin 3) < 2)

def face02 : (⦋1⦌ₛ : SemiSimplexCategory) ⟶ ⦋2⦌ₛ :=
  pairSemiHom (by decide : (0 : Fin 3) < 2)

lemma toSimplex_pairSemiHom {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    SemiSimplexCategory.toSimplexCategory.map (pairSemiHom hij) = pairHom hij.le := by
  ext a
  fin_cases a <;> rfl

lemma vert_zero_comp_pairHom {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    SemiSimplexCategory.toSimplexCategory.map (vert (0 : Fin 2)) ≫ pairHom hij =
      SemiSimplexCategory.toSimplexCategory.map (vert i) := by
  ext a
  fin_cases a
  rfl

lemma vert_one_comp_pairHom {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    SemiSimplexCategory.toSimplexCategory.map (vert (1 : Fin 2)) ≫ pairHom hij =
      SemiSimplexCategory.toSimplexCategory.map (vert j) := by
  ext a
  fin_cases a
  rfl

lemma face01_comp_tripleHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    SemiSimplexCategory.toSimplexCategory.map face01 ≫ tripleHom hij hjk = pairHom hij := by
  ext a
  fin_cases a <;> rfl

lemma face12_comp_tripleHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    SemiSimplexCategory.toSimplexCategory.map face12 ≫ tripleHom hij hjk = pairHom hjk := by
  ext a
  fin_cases a <;> rfl

lemma face02_comp_tripleHom {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    SemiSimplexCategory.toSimplexCategory.map face02 ≫ tripleHom hij hjk =
      pairHom (hij.trans hjk) := by
  ext a
  fin_cases a <;> rfl

lemma vert_comp_hom {m n : ℕ} (i : Fin (m + 1)) (σ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    SemiSimplexCategory.toSimplexCategory.map (vert i) ≫ σ =
      SemiSimplexCategory.toSimplexCategory.map (vert (σ.toOrderHom i)) := by
  ext a
  fin_cases a
  rfl

lemma pairHom_comp_hom {m n : ℕ} {i j : Fin (m + 1)} (hij : i ≤ j)
    (σ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    pairHom hij ≫ σ = pairHom (σ.toOrderHom.monotone hij) := by
  ext a
  fin_cases a <;> rfl

-- Part 3: Counit L ⋙ nerve (Kar C) ⟶ semiNerve C

def counit (C : Semicategory.{u}) :
    SemiSimplexCategory.toSimplexCategory.op ⋙ nerve (Kar C) ⟶ semiNerve C where
  app m := ↾fun F =>
    { vertex := fun i => (F.obj i).obj
      edge := fun hij => (F.map (homOfLE hij.le)).hom
      triangle := fun hij hjk => by
        have hc := F.map_comp (homOfLE hij.le) (homOfLE hjk.le)
        exact congrArg KarHom.hom hc.symm }
  naturality _ _ _ := by
    ext F
    apply semiSimplex_ext (fun _ => rfl)
    intro _ _ _
    rfl

-- Part 4: Universal property of (nerve (Kar C), counit C) as a right Kan extension

lemma nat_apply {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {a b : SemiSimplexCategory} (g : a ⟶ b) (x : X.obj (op ⦋b.len⦌)) :
    Φ.app (op a) (X.map (SemiSimplexCategory.toSimplexCategory.map g).op x) =
      (Φ.app (op b) x).restrict (SemiSimplexCategory.homEquiv g) :=
  ConcreteCategory.congr_hom (Φ.naturality g.op) x

def vObj {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) (i : Fin (n + 1)) : C.Obj :=
  (Φ.app (op ⦋0⦌ₛ) (X.map (SemiSimplexCategory.toSimplexCategory.map (vert i)).op x)).vertex 0

lemma pair_vertex0 {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hij).op x)).vertex 0 = vObj Φ x i := by
  have h1 := congrArg (fun s => s.vertex 0) (nat_apply Φ (vert (0 : Fin 2)) (X.map (pairHom hij).op x))
  have hx := map_comp_op_eq
    (SemiSimplexCategory.toSimplexCategory.map (vert (0 : Fin 2)))
    (pairHom hij)
    (SemiSimplexCategory.toSimplexCategory.map (vert i))
    (vert_zero_comp_pairHom hij) x
  exact h1.symm.trans (congrArg (fun y => (Φ.app (op ⦋0⦌ₛ) y).vertex 0) hx)

lemma pair_vertex1 {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hij).op x)).vertex 1 = vObj Φ x j := by
  have h1 := congrArg (fun s => s.vertex 0) (nat_apply Φ (vert (1 : Fin 2)) (X.map (pairHom hij).op x))
  have hx := map_comp_op_eq
    (SemiSimplexCategory.toSimplexCategory.map (vert (1 : Fin 2)))
    (pairHom hij)
    (SemiSimplexCategory.toSimplexCategory.map (vert j))
    (vert_one_comp_pairHom hij) x
  exact h1.symm.trans (congrArg (fun y => (Φ.app (op ⦋0⦌ₛ) y).vertex 0) hx)

def eHom {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) {i j : Fin (n + 1)} (hij : i ≤ j) :
    C.Hom (vObj Φ x i) (vObj Φ x j) :=
  castHom (pair_vertex0 Φ x hij) (pair_vertex1 Φ x hij)
    ((Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hij).op x)).edge (by decide : (0 : Fin 2) < 1))

lemma eHom_comp {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    C.comp (eHom Φ x hij) (eHom Φ x hjk) = eHom Φ x (hij.trans hjk) := by
  let z := X.map (tripleHom hij hjk).op x
  let t := Φ.app (op ⦋2⦌ₛ) z
  have h01 : Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hij).op x) =
      t.restrict (SemiSimplexCategory.homEquiv face01) := by
    have hn := nat_apply Φ face01 z
    have hx := map_comp_op_eq
      (SemiSimplexCategory.toSimplexCategory.map face01)
      (tripleHom hij hjk) (pairHom hij) (face01_comp_tripleHom hij hjk) x
    exact (congrArg (Φ.app (op ⦋1⦌ₛ)) hx.symm).trans hn
  have h12 : Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hjk).op x) =
      t.restrict (SemiSimplexCategory.homEquiv face12) := by
    have hn := nat_apply Φ face12 z
    have hx := map_comp_op_eq
      (SemiSimplexCategory.toSimplexCategory.map face12)
      (tripleHom hij hjk) (pairHom hjk) (face12_comp_tripleHom hij hjk) x
    exact (congrArg (Φ.app (op ⦋1⦌ₛ)) hx.symm).trans hn
  have h02 : Φ.app (op ⦋1⦌ₛ) (X.map (pairHom (hij.trans hjk)).op x) =
      t.restrict (SemiSimplexCategory.homEquiv face02) := by
    have hn := nat_apply Φ face02 z
    have hx := map_comp_op_eq
      (SemiSimplexCategory.toSimplexCategory.map face02)
      (tripleHom hij hjk) (pairHom (hij.trans hjk)) (face02_comp_tripleHom hij hjk) x
    exact (congrArg (Φ.app (op ⦋1⦌ₛ)) hx.symm).trans hn
  have ht0 : t.vertex 0 = vObj Φ x i :=
    (congrArg (fun s => s.vertex 0) h01).symm.trans (pair_vertex0 Φ x hij)
  have ht1 : t.vertex 1 = vObj Φ x j :=
    (congrArg (fun s => s.vertex 1) h01).symm.trans (pair_vertex1 Φ x hij)
  have ht2 : t.vertex 2 = vObj Φ x k :=
    (congrArg (fun s => s.vertex 1) h12).symm.trans (pair_vertex1 Φ x hjk)
  have he01 : eHom Φ x hij = castHom ht0 ht1 (t.edge (by decide : (0 : Fin 3) < 1)) :=
    semiSimplex_eq_edge h01 (by decide : (0 : Fin 2) < 1)
      (pair_vertex0 Φ x hij) (pair_vertex1 Φ x hij) ht0 ht1
  have he12 : eHom Φ x hjk = castHom ht1 ht2 (t.edge (by decide : (1 : Fin 3) < 2)) :=
    semiSimplex_eq_edge h12 (by decide : (0 : Fin 2) < 1)
      (pair_vertex0 Φ x hjk) (pair_vertex1 Φ x hjk) ht1 ht2
  have he02 : eHom Φ x (hij.trans hjk) = castHom ht0 ht2 (t.edge (by decide : (0 : Fin 3) < 2)) :=
    semiSimplex_eq_edge h02 (by decide : (0 : Fin 2) < 1)
      (pair_vertex0 Φ x (hij.trans hjk)) (pair_vertex1 Φ x (hij.trans hjk)) ht0 ht2
  rw [he01, he12, he02, castHom_comp, t.triangle (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]

def liftObj {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {n : ℕ} (x : X.obj (op ⦋n⦌)) : ComposableArrows (Kar C) n where
  obj i := ⟨vObj Φ x i, eHom Φ x le_rfl, eHom_comp Φ x le_rfl le_rfl⟩
  map f := ⟨eHom Φ x (leOfHom f), eHom_comp Φ x le_rfl (leOfHom f),
    eHom_comp Φ x (leOfHom f) le_rfl⟩
  map_id _ := rfl
  map_comp f g := KarHom.ext (eHom_comp Φ x (leOfHom f) (leOfHom g)).symm

lemma vObj_map {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {m n : ℕ} (σ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (x : X.obj (op ⦋n⦌)) (i : Fin (m + 1)) :
    vObj Φ (X.map σ.op x) i = vObj Φ x (σ.toOrderHom i) := by
  have hx := map_comp_op_eq
    (SemiSimplexCategory.toSimplexCategory.map (vert i))
    σ
    (SemiSimplexCategory.toSimplexCategory.map (vert (σ.toOrderHom i)))
    (vert_comp_hom i σ) x
  exact congrArg (fun y => (Φ.app (op ⦋0⦌ₛ) y).vertex 0) hx

lemma eHom_map {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    {m n : ℕ} (σ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (x : X.obj (op ⦋n⦌))
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    castHom (vObj_map Φ σ x i) (vObj_map Φ σ x j) (eHom Φ (X.map σ.op x) hij) =
      eHom Φ x (σ.toOrderHom.monotone hij) := by
  dsimp [eHom]
  rw [castHom_trans]
  have hx := map_comp_op_eq (pairHom hij) σ (pairHom (σ.toOrderHom.monotone hij))
    (pairHom_comp_hom hij σ) x
  have hp := congrArg (Φ.app (op ⦋1⦌ₛ)) hx
  exact semiSimplex_eq_edge hp (by decide : (0 : Fin 2) < 1) _ _ _ _

def lift {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C) :
    X ⟶ nerve (Kar C) where
  app Δ := ↾fun x => liftObj Φ (n := Δ.unop.len) x
  naturality Δ₁ Δ₂ σ := by
    ext x
    have hobj : ∀ i : Fin (Δ₂.unop.len + 1),
        (liftObj Φ (X.map σ x)).obj i =
          ((liftObj Φ x).whiskerLeft (SimplexCategory.toCat.map σ.unop).toFunctor).obj i := by
      intro i
      apply Kar.ext (vObj_map Φ σ.unop x i)
      exact eHom_map Φ σ.unop x (le_refl i)
    refine CategoryTheory.Functor.ext hobj ?_
    intro i j f
    apply KarHom.ext
    change ((liftObj Φ (X.map σ x)).map f).hom =
      (eqToHom (hobj i) ≫
        (((liftObj Φ x).whiskerLeft (SimplexCategory.toCat.map σ.unop).toFunctor).map f) ≫
        eqToHom (hobj j).symm).hom
    rw [kar_conj_eqToHom (hobj i) (hobj j)]
    exact eq_castHom_symm (congrArg Kar.obj (hobj i)) (congrArg Kar.obj (hobj j))
      (eHom_map Φ σ.unop x (leOfHom f))

lemma whiskerLeft_lift_comp_counit {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C) :
    CategoryTheory.Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op (lift Φ) ≫
      counit C = Φ := by
  ext m x
  rcases m with ⟨⟨n⟩⟩
  have hv : ∀ i : Fin (n + 1), vObj Φ x i = (Φ.app (op ⦋n⦌ₛ) x).vertex i := by
    intro i
    exact congrArg (fun s => s.vertex 0) (nat_apply Φ (vert i) x)
  apply semiSimplex_ext hv
  intro i j hij
  have hn : Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hij.le).op x) =
      (Φ.app (op ⦋n⦌ₛ) x).restrict (SemiSimplexCategory.homEquiv (pairSemiHom hij)) := by
    rw [← toSimplex_pairSemiHom hij]
    exact nat_apply Φ (pairSemiHom hij) x
  change castHom (hv i) (hv j) (eHom Φ x hij.le) = (Φ.app (op ⦋n⦌ₛ) x).edge hij
  dsimp [eHom]
  rw [castHom_trans]
  exact semiSimplex_eq_edge hn (by decide : (0 : Fin 2) < 1) _ _ rfl rfl

lemma lift_unique {C : Semicategory.{u}} {X : SSet.{u}}
    (Φ : SemiSimplexCategory.toSimplexCategory.op ⋙ X ⟶ semiNerve C)
    (ψ : X ⟶ nerve (Kar C))
    (hψ : CategoryTheory.Functor.whiskerLeft SemiSimplexCategory.toSimplexCategory.op ψ ≫
      counit C = Φ) :
    ψ = lift Φ := by
  have happ : ∀ (m : SemiSimplexCategory) (y : X.obj (op ⦋m.len⦌)),
      (counit C).app (op m) (ψ.app (op ⦋m.len⦌) y) = Φ.app (op m) y := by
    intro m y
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op m)) y
  ext Δ x
  rcases Δ with ⟨⟨n⟩⟩
  have hobj_v : ∀ i : Fin (n + 1),
      ((ψ.app (op ⦋n⦌) x).obj i).obj = vObj Φ x i := by
    intro i
    have hnat : ψ.app (op ⦋0⦌) (X.map (SemiSimplexCategory.toSimplexCategory.map (vert i)).op x) =
        (nerve (Kar C)).map (SemiSimplexCategory.toSimplexCategory.map (vert i)).op (ψ.app (op ⦋n⦌) x) :=
      ConcreteCategory.congr_hom
        (ψ.naturality (SemiSimplexCategory.toSimplexCategory.map (vert i)).op) x
    have h0 := congrArg (fun s => s.vertex 0) (happ ⦋0⦌ₛ
      (X.map (SemiSimplexCategory.toSimplexCategory.map (vert i)).op x))
    have h1 := congrArg (fun F : ComposableArrows (Kar C) 0 => (F.obj 0).obj) hnat
    exact h1.symm.trans h0
  have hmap_e : ∀ {i j : Fin (n + 1)} (hij : i ≤ j),
      castHom (hobj_v i) (hobj_v j) ((ψ.app (op ⦋n⦌) x).map (homOfLE hij)).hom = eHom Φ x hij := by
    intro i j hij
    have hnat : ψ.app (op ⦋1⦌) (X.map (pairHom hij).op x) =
        (nerve (Kar C)).map (pairHom hij).op (ψ.app (op ⦋n⦌) x) :=
      ConcreteCategory.congr_hom (ψ.naturality (pairHom hij).op) x
    have h1 := happ ⦋1⦌ₛ (X.map (pairHom hij).op x)
    have h1' : (counit C).app (op ⦋1⦌ₛ) ((nerve (Kar C)).map (pairHom hij).op (ψ.app (op ⦋n⦌) x)) =
        Φ.app (op ⦋1⦌ₛ) (X.map (pairHom hij).op x) :=
      (congrArg ((counit C).app (op ⦋1⦌ₛ)) hnat.symm).trans h1
    exact semiSimplex_eq_edge h1' (by decide : (0 : Fin 2) < 1)
      (hobj_v i) (hobj_v j) (pair_vertex0 Φ x hij) (pair_vertex1 Φ x hij)
  have hobj : ∀ i : Fin (n + 1),
      (ψ.app (op ⦋n⦌) x).obj i = (liftObj Φ x).obj i := by
    intro i
    apply Kar.ext (hobj_v i)
    have h := hmap_e (le_refl i)
    have hid : (ψ.app (op ⦋n⦌) x).map (homOfLE (le_refl i)) = 𝟙 ((ψ.app (op ⦋n⦌) x).obj i) :=
      (ψ.app (op ⦋n⦌) x).map_id i
    rw [hid] at h
    exact h
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j f
  apply KarHom.ext
  change ((ψ.app (op ⦋n⦌) x).map f).hom =
    (eqToHom (hobj i) ≫ ((liftObj Φ x).map f) ≫ eqToHom (hobj j).symm).hom
  rw [kar_conj_eqToHom (hobj i) (hobj j)]
  exact eq_castHom_symm (congrArg Kar.obj (hobj i)) (congrArg Kar.obj (hobj j))
    (hmap_e (leOfHom f))

instance isRightKanExtension_nerve_kar (C : Semicategory.{u}) :
    (nerve (Kar C)).IsRightKanExtension (counit C) where
  nonempty_isUniversal := ⟨Limits.IsTerminal.ofUniqueHom
    (fun S => CostructuredArrow.homMk (lift S.hom) (whiskerLeft_lift_comp_counit S.hom))
    (fun S g => CostructuredArrow.hom_ext _ _ (lift_unique S.hom g.left g.w))⟩

-- Part 5: Transferring SSet.IsStrictSegal across an isomorphism of simplicial sets

lemma spine_map_app {X Y : SSet.{u}} (σ : X ⟶ Y) (n : ℕ) (Δ : X _⦋n⦌) :
    Y.spine n (σ.app (op ⦋n⦌) Δ) = (X.spine n Δ).map σ := by
  ext i
  · change Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (σ.app (op ⦋n⦌) Δ) =
      σ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op Δ)
    exact (ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) Δ).symm
  · change Y.map (SimplexCategory.mkOfSucc i).op (σ.app (op ⦋n⦌) Δ) =
      σ.app (op ⦋1⦌) (X.map (SimplexCategory.mkOfSucc i).op Δ)
    exact (ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.mkOfSucc i).op) Δ).symm

lemma path_map_comp {X Y Z : SSet.{u}} {n : ℕ} (p : X.Path n) (σ : X ⟶ Y) (τ : Y ⟶ Z) :
    (p.map σ).map τ = p.map (σ ≫ τ) := by
  ext i <;> rfl

lemma path_map_id {X : SSet.{u}} {n : ℕ} (p : X.Path n) :
    p.map (𝟙 X) = p := by
  ext i <;> rfl

lemma isStrictSegal_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [Y.IsStrictSegal] :
    X.IsStrictSegal := by
  let sy := SSet.StrictSegal.ofIsStrictSegal Y
  refine (SSet.StrictSegal.mk
    (fun p => e.inv.app _ (sy.spineToSimplex (p.map e.hom)))
    (fun n => funext fun p => ?_)
    (fun n => funext fun Δ => ?_)).isStrictSegal
  · dsimp
    rw [spine_map_app, sy.spine_spineToSimplex_apply, path_map_comp, e.hom_inv_id, path_map_id]
  · dsimp
    rw [← spine_map_app, sy.spineToSimplex_spine_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋n⦌)) Δ

end OMA_mo_514280

theorem OMA.solution : type_of% @OMA.S_mo_514280.main := by
  intro C
  exact OMA_mo_514280.isStrictSegal_of_iso
    (Functor.rightKanExtensionUnique _
      (SemiSimplexCategory.toSimplexCategory.op.ranCounit.app (semiNerve C))
      (nerve (OMA_mo_514280.Kar C))
      (OMA_mo_514280.counit C))
