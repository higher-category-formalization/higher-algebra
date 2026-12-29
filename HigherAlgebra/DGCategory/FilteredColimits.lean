module

public import HigherAlgebra.DGCategory.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Tactic.Module

/-!
# Filtered colimits of differential graded categories

Filtered colimits of small differential graded categories are computed on arrows: the arrows of
degree `n` of a filtered colimit are the filtered colimit of the types of arrows of degree `n`.

For the proof we construct a differential graded category on the colimit of the types of objects. A
homogeneous element from `X` to `Y` is a point of the colimit of the types of arrows that is
represented by an arrow with source over `X` and target over `Y`. The operations and laws are
checked on representatives at a common stage.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace HigherAlgebra.DGCat

variable {k : Type u} [CommRing k]

namespace FilteredColimit

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ DGCat.{u, u} k)

private abbrev objects : J ⥤ Type u where
  obj j := (F.obj j).carrier
  map a := ↾(DGFunctor.obj (F.map a))
  map_id j := by rw [F.map_id]; rfl
  map_comp a b := by rw [F.map_comp]; rfl

private theorem common {G H : J ⥤ Type u} {i j : J} {x : G.obj i} {x' : G.obj j} {y : H.obj i}
    {y' : H.obj j} (h : colimit.ι G i x = colimit.ι G j x')
    (h' : colimit.ι H i y = colimit.ι H j y') :
    ∃ (l : J) (a : i ⟶ l) (b : j ⟶ l), G.map a x = G.map b x' ∧ H.map a y = H.map b y' := by
  obtain ⟨l, a, b, h⟩ := (Types.FilteredColimit.colimit_eq_iff G).1 h
  obtain ⟨l', a', b', h'⟩ := (Types.FilteredColimit.colimit_eq_iff H).1 h'
  obtain ⟨m, c, c', ha, hb⟩ := IsFiltered.bowtie a a' b b'
  refine ⟨m, a ≫ c, b ≫ c, ?_, ?_⟩
  · simp [h]
  · rw [ha, hb]
    simp [h']

private def Ob : Type u := colimit (objects F)

variable {F} in
private def ob {j : J} (X : (F.obj j).carrier) : Ob F := colimit.ι (objects F) j X

private def Ar (n : ℤ) : Type u := colimit (F ⋙ arrows k n)

variable {F}

private def ar {j : J} {n : ℤ} (f : (F.obj j).Arrow n) : Ar F n :=
  colimit.ι (F ⋙ arrows k n) j f

omit [IsFiltered J] in
private theorem ob_map {i j : J} (a : i ⟶ j) (X : (F.obj i).carrier) :
    ob (DGFunctor.obj (F.map a) X) = ob X :=
  ConcreteCategory.congr_hom (colimit.w (objects F) a) X

omit [IsFiltered J] in
private theorem ar_map {i j : J} (a : i ⟶ j) {n : ℤ} (f : (F.obj i).Arrow n) :
    ar (Arrow.map (F.map a) f) = ar f :=
  ConcreteCategory.congr_hom (colimit.w (F ⋙ arrows k n) a) f

private theorem exists_ob₂ (X Y : Ob F) :
    ∃ (j : J) (X' Y' : (F.obj j).carrier), ob X' = X ∧ ob Y' = Y :=
  Types.FilteredColimit.jointly_surjective_of_isColimit₂ (colimit.isColimit (objects F)) X Y

private def Hom (X Y : Ob F) (n : ℤ) : Type u :=
  {x : Ar F n // ∃ (j : J) (X' Y' : (F.obj j).carrier) (f : ((F.obj j).str.Map X' Y').X n),
    ob X' = X ∧ ob Y' = Y ∧ ar ⟨X', Y', f⟩ = x}

private def mk {j : J} {X' Y' : (F.obj j).carrier} {n : ℤ} (f : ((F.obj j).str.Map X' Y').X n)
    {X Y : Ob F} (hX : ob X' = X) (hY : ob Y' = Y) : Hom X Y n :=
  ⟨ar ⟨X', Y', f⟩, j, X', Y', f, hX, hY, rfl⟩

section

variable {i j : J} {n : ℤ}

omit [IsFiltered J] in
private theorem mk_map {X Y : Ob F} (a : i ⟶ j) {X' Y' : (F.obj i).carrier}
    (f : ((F.obj i).str.Map X' Y').X n) (hX : ob X' = X) (hY : ob Y' = Y) :
    mk (DGFunctor.mapHom (F.map a) f) ((ob_map a X').trans hX) ((ob_map a Y').trans hY) =
      mk f hX hY :=
  Subtype.ext (ar_map a ⟨X', Y', f⟩)

omit [IsFiltered J] in
private theorem mk_eq_of_arrow_eq {X Y : Ob F} {X₁ X₂ Y₁ Y₂ : (F.obj j).carrier}
    {f : ((F.obj j).str.Map X₁ Y₁).X n} {g : ((F.obj j).str.Map X₂ Y₂).X n}
    (h : (⟨X₁, Y₁, f⟩ : (F.obj j).Arrow n) = ⟨X₂, Y₂, g⟩) (hX : ob X₁ = X) (hY : ob Y₁ = Y)
    (hX' : ob X₂ = X) (hY' : ob Y₂ = Y) : mk f hX hY = mk g hX' hY' :=
  Subtype.ext (congrArg ar h)

omit [IsFiltered J] in
private theorem exists_mk {X Y : Ob F} (x : Hom X Y n) :
    ∃ (j : J) (X' Y' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
      (f : ((F.obj j).str.Map X' Y').X n), mk f hX hY = x := by
  obtain ⟨_, j, X', Y', f, hX, hY, rfl⟩ := x
  exact ⟨j, X', Y', hX, hY, f, rfl⟩

private def Has {X Y : Ob F} (x : Hom X Y n) (X' Y' : (F.obj j).carrier) : Prop :=
  ∃ (hX : ob X' = X) (hY : ob Y' = Y) (f : ((F.obj j).str.Map X' Y').X n), mk f hX hY = x

omit [IsFiltered J] in
private theorem Has.map {X Y : Ob F} {x : Hom X Y n} {X' Y' : (F.obj i).carrier} (h : Has x X' Y')
    (a : i ⟶ j) : Has x (DGFunctor.obj (F.map a) X') (DGFunctor.obj (F.map a) Y') := by
  obtain ⟨hX, hY, f, rfl⟩ := h
  exact ⟨_, _, _, mk_map a f hX hY⟩

private theorem exists_has {X Y : Ob F} (x : Hom X Y n) {X' Y' : (F.obj i).carrier}
    (hX : ob X' = X) (hY : ob Y' = Y) : ∃ (j : J) (a : i ⟶ j),
      Has x (DGFunctor.obj (F.map a) X') (DGFunctor.obj (F.map a) Y') := by
  obtain ⟨j, X₁, Y₁, hX₁, hY₁, f, rfl⟩ := exists_mk x
  obtain ⟨l, a, b, h, h'⟩ := common (G := objects F) (H := objects F)
    (hX₁.trans hX.symm) (hY₁.trans hY.symm)
  have key : Has (mk f hX₁ hY₁) (DGFunctor.obj (F.map a) X₁) (DGFunctor.obj (F.map a) Y₁) :=
    ⟨_, _, _, mk_map a f hX₁ hY₁⟩
  dsimp at h h'
  rw [h, h'] at key
  exact ⟨l, b, key⟩

private theorem exists_has_target {X Y : Ob F} (x : Hom X Y n) {X' : (F.obj i).carrier}
    (hX : ob X' = X) : ∃ (j : J) (a : i ⟶ j) (Y' : (F.obj j).carrier),
      Has x (DGFunctor.obj (F.map a) X') Y' := by
  obtain ⟨i', Y', _, hY, -⟩ := exists_ob₂ Y Y
  obtain ⟨j, a, h⟩ := exists_has x ((ob_map (IsFiltered.leftToMax i i') X').trans hX)
    ((ob_map (IsFiltered.rightToMax i i') Y').trans hY)
  refine ⟨j, IsFiltered.leftToMax i i' ≫ a,
    DGFunctor.obj (F.map a) (DGFunctor.obj (F.map (IsFiltered.rightToMax i i')) Y'), ?_⟩
  rw [F.map_comp]
  exact h

private theorem exists_chain {X Y Z W : Ob F} {p q r : ℤ} (z z' : Hom Z W r) (y : Hom Y Z p)
    (x x' : Hom X Y q) :
    ∃ (j : J) (X' Y' Z' W' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
      (hZ : ob Z' = Z) (hW : ob W' = W) (h h' : ((F.obj j).str.Map Z' W').X r)
      (g : ((F.obj j).str.Map Y' Z').X p) (f f' : ((F.obj j).str.Map X' Y').X q),
      mk h hZ hW = z ∧ mk h' hZ hW = z' ∧ mk g hY hZ = y ∧ mk f hX hY = x ∧ mk f' hX hY = x' := by
  obtain ⟨_, X', Y', hX, hY⟩ := exists_ob₂ X Y
  obtain ⟨_, a, hx⟩ := exists_has x hX hY
  obtain ⟨_, a, hx'⟩ := exists_has x' hx.1 hx.2.1
  replace hx := hx.map a
  obtain ⟨_, a, Z', hy⟩ := exists_has_target y hx.2.1
  replace hx := hx.map a
  replace hx' := hx'.map a
  obtain ⟨_, a, W', hz⟩ := exists_has_target z hy.2.1
  replace hx := hx.map a
  replace hx' := hx'.map a
  replace hy := hy.map a
  obtain ⟨_, a, hZ, hW, h', rfl⟩ := exists_has z' hz.1 hz.2.1
  obtain ⟨hX, hY, f, rfl⟩ := hx.map a
  obtain ⟨_, _, f', rfl⟩ := hx'.map a
  obtain ⟨_, _, g, rfl⟩ := hy.map a
  obtain ⟨_, _, h, rfl⟩ := hz.map a
  exact ⟨_, _, _, _, _, hX, hY, hZ, hW, h, h', g, f, f', rfl, rfl, rfl, rfl, rfl⟩

private theorem exists_mk₃ {X Y : Ob F} (x y z : Hom X Y n) : ∃ (j : J)
    (X' Y' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
    (f g h : ((F.obj j).str.Map X' Y').X n), mk f hX hY = x ∧ mk g hX hY = y ∧ mk h hX hY = z := by
  obtain ⟨_, X', Y', hX, hY⟩ := exists_ob₂ X Y
  obtain ⟨_, a, hx⟩ := exists_has x hX hY
  obtain ⟨_, a, hy⟩ := exists_has y hx.1 hx.2.1
  replace hx := hx.map a
  obtain ⟨_, a, hX, hY, h, rfl⟩ := exists_has z hy.1 hy.2.1
  obtain ⟨_, _, f, rfl⟩ := hx.map a
  obtain ⟨_, _, g, rfl⟩ := hy.map a
  exact ⟨_, _, _, hX, hY, f, g, h, rfl, rfl, rfl⟩

private theorem exists_zero (X Y : Ob F) (n : ℤ) : ∃ z : Hom X Y n, ∀ (j : J)
    (X' Y' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y), z = mk 0 hX hY := by
  obtain ⟨i, X₁, Y₁, hX₁, hY₁⟩ := exists_ob₂ X Y
  refine ⟨mk 0 hX₁ hY₁, fun j X' Y' hX hY => ?_⟩
  obtain ⟨l, a, b, h, h'⟩ := common (G := objects F) (H := objects F)
    (hX₁.trans hX.symm) (hY₁.trans hY.symm)
  rw [← mk_map a, ← mk_map b, DGFunctor.mapHom_zero, DGFunctor.mapHom_zero]
  refine mk_eq_of_arrow_eq ?_ _ _ _ _
  dsimp at h h'
  rw [h, h']

private theorem exists_lin {X Y : Ob F} (r s : k) (x y : Hom X Y n) : ∃ z : Hom X Y n, ∀ (j : J)
    (X' Y' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
    (f g : ((F.obj j).str.Map X' Y').X n), x = mk f hX hY → y = mk g hX hY →
      z = mk (r • f + s • g) hX hY := by
  obtain ⟨i, X₁, Y₁, hX₁, hY₁, f₁, g₁, _, rfl, rfl, _⟩ := exists_mk₃ x y y
  refine ⟨mk (r • f₁ + s • g₁) hX₁ hY₁, fun j X' Y' hX hY f g hf hg => ?_⟩
  obtain ⟨l, a, b, h, h'⟩ := common (G := F ⋙ arrows k n) (H := F ⋙ arrows k n)
    (congrArg Subtype.val hf) (congrArg Subtype.val hg)
  rw [← mk_map a, ← mk_map b]
  refine mk_eq_of_arrow_eq ?_ _ _ _ _
  simp only [DGFunctor.mapHom_add, DGFunctor.mapHom_smul]
  have key {E : DGCat.{u, u} k} {X₁ X₂ Y₁ Y₂ : E.carrier} {f g : (E.str.Map X₁ Y₁).X n}
      {f' g' : (E.str.Map X₂ Y₂).X n} (h : (⟨X₁, Y₁, f⟩ : E.Arrow n) = ⟨X₂, Y₂, f'⟩)
      (h' : (⟨X₁, Y₁, g⟩ : E.Arrow n) = ⟨X₂, Y₂, g'⟩) :
      (⟨X₁, Y₁, r • f + s • g⟩ : E.Arrow n) = ⟨X₂, Y₂, r • f' + s • g'⟩ := by
    cases h; cases h'; rfl
  exact key h h'

private theorem exists_d {X Y : Ob F} (m : ℤ) (x : Hom X Y n) : ∃ z : Hom X Y m, ∀ (j : J)
    (X' Y' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
    (f : ((F.obj j).str.Map X' Y').X n), x = mk f hX hY →
      z = mk (((F.obj j).str.Map X' Y').d n m f) hX hY := by
  obtain ⟨i, X₁, Y₁, hX₁, hY₁, f₁, rfl⟩ := exists_mk x
  refine ⟨mk (((F.obj i).str.Map X₁ Y₁).d n m f₁) hX₁ hY₁, fun j X' Y' hX hY f hf => ?_⟩
  obtain ⟨l, a, b, h, -⟩ := common (G := F ⋙ arrows k n) (H := F ⋙ arrows k n)
    (congrArg Subtype.val hf) (congrArg Subtype.val hf)
  rw [← mk_map a, ← mk_map b]
  refine mk_eq_of_arrow_eq ?_ _ _ _ _
  simp only [DGFunctor.mapHom_d]
  have key {E : DGCat.{u, u} k} {X₁ X₂ Y₁ Y₂ : E.carrier} {f : (E.str.Map X₁ Y₁).X n}
      {f' : (E.str.Map X₂ Y₂).X n} (h : (⟨X₁, Y₁, f⟩ : E.Arrow n) = ⟨X₂, Y₂, f'⟩) :
      (⟨X₁, Y₁, (E.str.Map X₁ Y₁).d n m f⟩ : E.Arrow m) =
        ⟨X₂, Y₂, (E.str.Map X₂ Y₂).d n m f'⟩ := by
    cases h; rfl
  exact key h

private theorem exists_comp {X Y Z : Ob F} {p q : ℤ} (hpq : p + q = n) (y : Hom Y Z p)
    (x : Hom X Y q) :
    ∃ z : Hom X Z n, ∀ (j : J) (X' Y' Z' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
      (hZ : ob Z' = Z) (g : ((F.obj j).str.Map Y' Z').X p) (f : ((F.obj j).str.Map X' Y').X q),
      y = mk g hY hZ → x = mk f hX hY → z = mk ((F.obj j).str.comp hpq g f) hX hZ := by
  obtain ⟨i, X₁, Y₁, Z₁, _, hX₁, hY₁, hZ₁, _, _, _, g₁, f₁, _, _, _, rfl, rfl, _⟩ :=
    exists_chain (exists_zero Z Z 0).choose (exists_zero Z Z 0).choose y x x
  refine ⟨mk ((F.obj i).str.comp hpq g₁ f₁) hX₁ hZ₁, fun j X' Y' Z' hX hY hZ g f hg hf => ?_⟩
  obtain ⟨l, a, b, h, h'⟩ := common (G := F ⋙ arrows k p) (H := F ⋙ arrows k q)
    (congrArg Subtype.val hg) (congrArg Subtype.val hf)
  rw [← mk_map a, ← mk_map b]
  refine mk_eq_of_arrow_eq ?_ _ _ _ _
  simp only [DGFunctor.mapHom_comp]
  have key {E : DGCat.{u, u} k} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : E.carrier} {g : (E.str.Map Y₁ Z₁).X p}
      {g' : (E.str.Map Y₂ Z₂).X p} {f : (E.str.Map X₁ Y₁).X q} {f' : (E.str.Map X₂ Y₂).X q}
      (h : (⟨Y₁, Z₁, g⟩ : E.Arrow p) = ⟨Y₂, Z₂, g'⟩)
      (h' : (⟨X₁, Y₁, f⟩ : E.Arrow q) = ⟨X₂, Y₂, f'⟩) :
      (⟨X₁, Z₁, E.str.comp hpq g f⟩ : E.Arrow n) = ⟨X₂, Z₂, E.str.comp hpq g' f'⟩ := by
    cases h; cases h'; rfl
  exact key h h'

private theorem exists_one (X : Ob F) : ∃ z : Hom X X 0, ∀ (j : J)
    (X' : (F.obj j).carrier) (hX : ob X' = X), z = mk ((F.obj j).str.one X') hX hX := by
  obtain ⟨i, X₁, _, hX₁, -⟩ := exists_ob₂ X X
  refine ⟨mk ((F.obj i).str.one X₁) hX₁ hX₁, fun j X' hX => ?_⟩
  obtain ⟨l, a, b, h, -⟩ := common (G := objects F) (H := objects F)
    (hX₁.trans hX.symm) (hX₁.trans hX.symm)
  rw [← mk_map a, ← mk_map b, DGFunctor.mapHom_one, DGFunctor.mapHom_one]
  refine mk_eq_of_arrow_eq ?_ _ _ _ _
  dsimp at h
  rw [h]

private instance (X Y : Ob F) (n : ℤ) : Zero (Hom X Y n) := ⟨(exists_zero X Y n).choose⟩

private instance (X Y : Ob F) (n : ℤ) : Add (Hom X Y n) := ⟨fun x y => (exists_lin 1 1 x y).choose⟩

private instance (X Y : Ob F) (n : ℤ) : SMul k (Hom X Y n) :=
  ⟨fun r x => (exists_lin r 0 x x).choose⟩

private instance (X Y : Ob F) (n : ℤ) : Neg (Hom X Y n) := ⟨fun x => (-1 : k) • x⟩

section

variable {X' Y' : (F.obj j).carrier}

private theorem mk_zero {X Y : Ob F} (hX : ob X' = X) (hY : ob Y' = Y) :
    mk (0 : ((F.obj j).str.Map X' Y').X n) hX hY = 0 :=
  ((exists_zero X Y n).choose_spec j X' Y' hX hY).symm

private theorem mk_add {X Y : Ob F} (hX : ob X' = X) (hY : ob Y' = Y)
    (f g : ((F.obj j).str.Map X' Y').X n) : mk (f + g) hX hY = mk f hX hY + mk g hX hY := by
  have h := (exists_lin 1 1 (mk f hX hY) (mk g hX hY)).choose_spec j X' Y' hX hY f g rfl rfl
  rw [one_smul, one_smul] at h
  exact h.symm

private theorem mk_smul {X Y : Ob F} (hX : ob X' = X) (hY : ob Y' = Y) (r : k)
    (f : ((F.obj j).str.Map X' Y').X n) : mk (r • f) hX hY = r • mk f hX hY := by
  have h := (exists_lin r 0 (mk f hX hY) (mk f hX hY)).choose_spec j X' Y' hX hY f f rfl rfl
  rw [zero_smul, add_zero] at h
  exact h.symm

private theorem mk_neg {X Y : Ob F} (hX : ob X' = X) (hY : ob Y' = Y)
    (f : ((F.obj j).str.Map X' Y').X n) : mk (-f) hX hY = -mk f hX hY := by
  rw [← neg_one_smul k f, mk_smul]
  rfl

end

private instance (X Y : Ob F) (n : ℤ) : AddCommGroup (Hom X Y n) where
  add_assoc x y z := by
    obtain ⟨j, X', Y', hX, hY, f, g, h, rfl, rfl, rfl⟩ := exists_mk₃ x y z
    simp only [← mk_add, add_assoc]
  zero_add x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    rw [← mk_zero hX hY, ← mk_add, zero_add]
  add_zero x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    rw [← mk_zero hX hY, ← mk_add, add_zero]
  add_comm x y := by
    obtain ⟨j, X', Y', hX, hY, f, g, _, rfl, rfl, -⟩ := exists_mk₃ x y y
    rw [← mk_add, ← mk_add, add_comm]
  neg_add_cancel x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    rw [← mk_neg, ← mk_add, neg_add_cancel, mk_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance (X Y : Ob F) (n : ℤ) : Module k (Hom X Y n) where
  one_smul x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    rw [← mk_smul, one_smul]
  mul_smul r s x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    simp only [← mk_smul, mul_smul]
  smul_zero r := by
    obtain ⟨j, X', Y', hX, hY⟩ := exists_ob₂ X Y
    rw [← mk_zero hX hY, ← mk_smul, smul_zero]
  smul_add r x y := by
    obtain ⟨j, X', Y', hX, hY, f, g, _, rfl, rfl, -⟩ := exists_mk₃ x y y
    simp only [← mk_smul, ← mk_add, smul_add]
  add_smul r s x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    simp only [← mk_smul, ← mk_add, add_smul]
  zero_smul x := by
    obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
    rw [← mk_smul, zero_smul, mk_zero]

private theorem mk_units_smul {X' Y' : (F.obj j).carrier} {X Y : Ob F} (hX : ob X' = X)
    (hY : ob Y' = Y) (r : ℤˣ) (f : ((F.obj j).str.Map X' Y').X n) :
    mk (r • f) hX hY = r • mk f hX hY :=
  map_zsmul (⟨⟨fun f => mk f hX hY, mk_zero hX hY⟩, mk_add hX hY⟩ :
    ((F.obj j).str.Map X' Y').X n →+ Hom X Y n) (r : ℤ) f

private def d (X Y : Ob F) (n m : ℤ) (x : Hom X Y n) : Hom X Y m := (exists_d m x).choose

private theorem mk_d {X' Y' : (F.obj j).carrier} {X Y : Ob F} (hX : ob X' = X)
    (hY : ob Y' = Y) (m : ℤ) (f : ((F.obj j).str.Map X' Y').X n) :
    mk (((F.obj j).str.Map X' Y').d n m f) hX hY = d X Y n m (mk f hX hY) :=
  ((exists_d m (mk f hX hY)).choose_spec j X' Y' hX hY f rfl).symm

private def comp {X Y Z : Ob F} {p q : ℤ} (h : p + q = n) (y : Hom Y Z p) (x : Hom X Y q) :
    Hom X Z n :=
  (exists_comp h y x).choose

private theorem mk_comp {X' Y' Z' : (F.obj j).carrier} {X Y Z : Ob F} (hX : ob X' = X)
    (hY : ob Y' = Y) (hZ : ob Z' = Z) {p q : ℤ} (h : p + q = n)
    (g : ((F.obj j).str.Map Y' Z').X p) (f : ((F.obj j).str.Map X' Y').X q) :
    mk ((F.obj j).str.comp h g f) hX hZ = comp h (mk g hY hZ) (mk f hX hY) :=
  ((exists_comp h (mk g hY hZ) (mk f hX hY)).choose_spec j X' Y' Z' hX hY hZ g f rfl rfl).symm

private def one (X : Ob F) : Hom X X 0 := (exists_one X).choose

private theorem mk_one {X' : (F.obj j).carrier} {X : Ob F} (hX : ob X' = X) :
    mk ((F.obj j).str.one X') hX hX = one X :=
  ((exists_one X).choose_spec j X' hX).symm

private theorem comp_add_left {X Y Z : Ob F} {p q : ℤ} (hpq : p + q = n) (y y' : Hom Y Z p)
    (x : Hom X Y q) : comp hpq (y + y') x = comp hpq y x + comp hpq y' x := by
  obtain ⟨j, _, X', Y', Z', _, hX, hY, hZ, g, g', f, _, _, rfl, rfl, rfl, -, -⟩ :=
    exists_chain y y' x (0 : Hom X X 0) 0
  rw [← mk_add, ← mk_comp hX, ← mk_comp hX, ← mk_comp hX, ← mk_add, map_add, LinearMap.add_apply]

private theorem comp_smul_left {X Y Z : Ob F} {p q : ℤ} (hpq : p + q = n) (r : k) (y : Hom Y Z p)
    (x : Hom X Y q) : comp hpq (r • y) x = r • comp hpq y x := by
  obtain ⟨j, _, X', Y', Z', _, hX, hY, hZ, g, _, f, _, _, rfl, -, rfl, -, -⟩ :=
    exists_chain y y x (0 : Hom X X 0) 0
  rw [← mk_smul, ← mk_comp hX, ← mk_comp hX, ← mk_smul, map_smul, LinearMap.smul_apply]

private theorem comp_add_right {X Y Z : Ob F} {p q : ℤ} (hpq : p + q = n) (y : Hom Y Z p)
    (x x' : Hom X Y q) : comp hpq y (x + x') = comp hpq y x + comp hpq y x' := by
  obtain ⟨j, X', Y', Z', _, hX, hY, hZ, _, _, _, g, f, f', -, -, rfl, rfl, rfl⟩ :=
    exists_chain (0 : Hom Z Z 0) 0 y x x'
  rw [← mk_add, ← mk_comp hX, ← mk_comp hX, ← mk_comp hX, ← mk_add, map_add]

private theorem comp_smul_right {X Y Z : Ob F} {p q : ℤ} (hpq : p + q = n) (r : k) (y : Hom Y Z p)
    (x : Hom X Y q) : comp hpq y (r • x) = r • comp hpq y x := by
  obtain ⟨j, X', Y', Z', _, hX, hY, hZ, _, _, _, g, f, _, -, -, rfl, rfl, -⟩ :=
    exists_chain (0 : Hom Z Z 0) 0 y x x
  rw [← mk_smul, ← mk_comp hX, ← mk_comp hX, ← mk_smul, map_smul]

private theorem comp_assoc {W X Y Z : Ob F} {p q r a b : ℤ} (hrq : r + q = a) (hqp : q + p = b)
    (ha : a + p = n) (hb : r + b = n) (x : Hom W X p) (y : Hom X Y q) (z : Hom Y Z r) :
    comp ha (comp hrq z y) x = comp hb z (comp hqp y x) := by
  obtain ⟨j, W', X', Y', Z', hW, hX, hY, hZ, h, _, g, f, _, rfl, -, rfl, rfl, -⟩ :=
    exists_chain z z y x x
  rw [← mk_comp hX, ← mk_comp hW, ← mk_comp hW, ← mk_comp hW, (F.obj j).str.assoc hrq hqp ha hb]

private theorem d_comp {X Y Z : Ob F} {p q : ℤ} (h : p + q = n) (y : Hom Y Z p) (x : Hom X Y q) :
    d X Z n (n - 1) (comp h y x) =
      comp (by lia : p - 1 + q = n - 1) (d Y Z p (p - 1) y) x +
        p.negOnePow • comp (by lia : p + (q - 1) = n - 1) y (d X Y q (q - 1) x) := by
  obtain ⟨j, X', Y', Z', _, hX, hY, hZ, _, _, _, g, f, _, -, -, rfl, rfl, -⟩ :=
    exists_chain (0 : Hom Z Z 0) 0 y x x
  rw [← mk_comp hX, ← mk_d, ← mk_d, ← mk_d, ← mk_comp hX, ← mk_comp hX, ← mk_units_smul, ← mk_add,
    (F.obj j).str.leibniz h]

private theorem comp_one {X Y : Ob F} (x : Hom X Y n) : comp (add_zero n) x (one X) = x := by
  obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
  rw [← mk_one hX, ← mk_comp hX, (F.obj j).str.comp_one]

private theorem one_comp {X Y : Ob F} (x : Hom X Y n) : comp (zero_add n) (one Y) x = x := by
  obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
  rw [← mk_one hY, ← mk_comp hX, (F.obj j).str.one_comp]

variable (F) in
private def category : DGCategory.{u, u} k (Ob F) where
  Map X Y :=
    { X n := ModuleCat.of k (Hom X Y n)
      d n m := ModuleCat.ofHom
        { toFun := d X Y n m
          map_add' x y := by
            obtain ⟨j, X', Y', hX, hY, f, g, _, rfl, rfl, -⟩ := exists_mk₃ x y y
            simp only [← mk_add, ← mk_d, map_add]
          map_smul' r x := by
            obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
            simp only [← mk_smul, ← mk_d, map_smul, RingHom.id_apply] }
      shape n m h := by
        ext x
        obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
        refine (mk_d hX hY m f).symm.trans ?_
        rw [((F.obj j).str.Map X' Y').shape n m h]
        exact mk_zero hX hY
      d_comp_d' n m l _ _ := by
        ext x
        obtain ⟨j, X', Y', hX, hY, f, rfl⟩ := exists_mk x
        refine (congrArg (d X Y m l) (mk_d hX hY m f)).symm.trans ((mk_d hX hY l _).symm.trans ?_)
        rw [DGCategory.d_d]
        exact mk_zero hX hY }
  comp {X Y Z p q n} h := LinearMap.mk₂ k (comp h : Hom Y Z p → Hom X Y q → Hom X Z n)
    (comp_add_left h) (comp_smul_left h) (comp_add_right h) (fun r y x => comp_smul_right h r y x)
  one := one
  leibniz h y x := d_comp h y x
  comp_one x := comp_one x
  one_comp x := one_comp x
  assoc hrq hqp ha hb x y z := comp_assoc hrq hqp ha hb x y z

variable (F) in
private def cocone : Cocone F where
  pt := ⟨Ob F, category F⟩
  ι :=
    { app j := DGFunctor.ofMapHom (D₂ := category F) ob (fun f => mk f rfl rfl)
        (mk_add rfl rfl) (mk_smul rfl rfl) (fun n m f => mk_d rfl rfl m f) (fun _ => mk_one rfl)
        (mk_comp rfl rfl rfl)
      naturality i j a := hom_ext fun n f => by
        have key {X Y X' Y' : Ob F} (hX : X = X') (hY : Y = Y') (x : Hom X Y n) (x' : Hom X' Y' n)
            (h : x.1 = x'.1) : (⟨X, Y, x⟩ : Arrow ⟨Ob F, category F⟩ n) = ⟨X', Y', x'⟩ := by
          subst hX hY
          exact congrArg _ (Subtype.ext h)
        exact key (ob_map a _) (ob_map a _) _ _ (ar_map a f) }

private theorem exists_arrow {n : ℤ} (x : (cocone F).pt.Arrow n) :
    ∃ (j : J) (f : (F.obj j).Arrow n), Arrow.map ((cocone F).ι.app j) f = x := by
  obtain ⟨X, Y, x⟩ := x
  obtain ⟨j, X', Y', rfl, rfl, f, rfl⟩ := exists_mk x
  exact ⟨j, ⟨X', Y', f⟩, rfl⟩

private theorem eq_of_heq_op {E : DGCat.{u, u} k} {A A' B B' : E.carrier} (hA : A = A')
    (hB : B = B') {n m : ℤ}
    (op : ∀ A B, (E.str.Map A B).X n × (E.str.Map A B).X n → (E.str.Map A B).X m)
    {e₁ e₂ : (E.str.Map A B).X n} {f₁ f₂ : (E.str.Map A' B').X n} (h₁ : e₁ ≍ f₁) (h₂ : e₂ ≍ f₂)
    {e : (E.str.Map A B).X m} (h : e ≍ op A' B' (f₁, f₂)) : e = op A B (e₁, e₂) := by
  subst hA hB
  cases h₁
  cases h₂
  exact eq_of_heq h

private theorem exists_hom (s : Cocone F) :
    ∃ G : (cocone F).pt ⟶ s.pt, ∀ j, (cocone F).ι.app j ≫ G = s.ι.app j := by
  let obj : Ob F → s.pt.carrier := colimit.desc (objects F)
    { pt := s.pt.carrier
      ι := { app j := ↾(DGFunctor.obj (s.ι.app j))
             naturality i j a := by rw [← s.w a]; rfl } }
  have hobj (j : J) (X : (F.obj j).carrier) : obj (ob X) = DGFunctor.obj (s.ι.app j) X :=
    ConcreteCategory.congr_hom (colimit.ι_desc (F := objects F) _ j) X
  have hhom {X Y : Ob F} {n : ℤ} (x : Hom X Y n) : ∃ e : (s.pt.str.Map (obj X) (obj Y)).X n,
      ∀ (j : J) (X' Y' : (F.obj j).carrier) (hX : ob X' = X) (hY : ob Y' = Y)
        (f : ((F.obj j).str.Map X' Y').X n), mk f hX hY = x →
          (⟨_, _, e⟩ : s.pt.Arrow n) = Arrow.map (s.ι.app j) ⟨X', Y', f⟩ := by
    obtain ⟨i, X₁, Y₁, rfl, rfl, f₁, rfl⟩ := exists_mk x
    have lift (A B : s.pt.carrier) (e : s.pt.Arrow n) (hA : A = e.src) (hB : B = e.tgt) :
        ∃ e', (⟨A, B, e'⟩ : s.pt.Arrow n) = e := by
      subst hA hB
      exact ⟨e.hom, rfl⟩
    obtain ⟨e, he⟩ := lift _ _ (Arrow.map (s.ι.app i) ⟨X₁, Y₁, f₁⟩) (hobj i X₁) (hobj i Y₁)
    refine ⟨e, fun j X' Y' hX hY f hf => he.trans ?_⟩
    obtain ⟨l, a, b, h, -⟩ := common (G := F ⋙ arrows k n) (H := F ⋙ arrows k n)
      (congrArg Subtype.val hf.symm) (congrArg Subtype.val hf.symm)
    rw [← s.w a, ← s.w b, Arrow.map_comp, Arrow.map_comp]
    exact congrArg (Arrow.map (s.ι.app l)) h
  choose hom hhom using @hhom
  have hmk (j : J) {X' Y' : (F.obj j).carrier} {n : ℤ} (f : ((F.obj j).str.Map X' Y').X n) :
      hom (mk f rfl rfl) ≍ DGFunctor.mapHom (s.ι.app j) f :=
    (Arrow.mk.inj (hhom (mk f rfl rfl) j X' Y' rfl rfl f rfl)).2.2
  refine ⟨DGFunctor.ofMapHom (D₁ := category F) obj (fun x => hom x) (fun {X Y n} x y => ?_)
    (fun {X Y n} r x => ?_) (fun {X Y} n m x => ?_) (fun X => ?_) (fun {X Y Z p q n} h y x => ?_),
    fun j => DGFunctor.ext_of_heq (hobj j) fun f => hmk j f⟩
  · obtain ⟨j, X', Y', rfl, rfl, f, g, _, rfl, rfl, -⟩ := exists_mk₃ x y y
    have h := hmk j (f + g)
    rw [mk_add, DGFunctor.mapHom_add] at h
    exact eq_of_heq_op (hobj j X') (hobj j Y') (fun _ _ e => e.1 + e.2) (hmk j f) (hmk j g) h
  · obtain ⟨j, X', Y', rfl, rfl, f, rfl⟩ := exists_mk x
    have h := hmk j (r • f)
    rw [mk_smul, DGFunctor.mapHom_smul] at h
    exact eq_of_heq_op (hobj j X') (hobj j Y') (fun _ _ e => r • e.1) (hmk j f) (hmk j f) h
  · obtain ⟨j, X', Y', rfl, rfl, f, rfl⟩ := exists_mk x
    have h := hmk j (((F.obj j).str.Map X' Y').d n m f)
    rw [mk_d, DGFunctor.mapHom_d] at h
    exact eq_of_heq_op (hobj j X') (hobj j Y') (fun A B e => (s.pt.str.Map A B).d n m e.1)
      (hmk j f) (hmk j f) h
  · obtain ⟨j, X', _, rfl, -⟩ := exists_ob₂ X X
    have h := hmk j ((F.obj j).str.one X')
    rw [mk_one, DGFunctor.mapHom_one, ← hobj j X'] at h
    exact eq_of_heq h
  · obtain ⟨j, X', Y', Z', _, rfl, rfl, rfl, _, _, _, g, f, _, -, -, rfl, rfl, -⟩ :=
      exists_chain (0 : Hom Z Z 0) 0 y x x
    have h := hmk j ((F.obj j).str.comp h g f)
    rw [mk_comp rfl rfl rfl, DGFunctor.mapHom_comp] at h
    have hg := hmk j g
    have hf := hmk j f
    revert h hg hf
    generalize DGFunctor.mapHom (s.ι.app j) g = g', DGFunctor.mapHom (s.ι.app j) f = f'
    revert g' f'
    rw [← hobj j X', ← hobj j Y', ← hobj j Z']
    rintro _ _ h ⟨⟩ ⟨⟩
    exact eq_of_heq h

private def isColimit : IsColimit (cocone F) where
  desc s := (exists_hom s).choose
  fac s := (exists_hom s).choose_spec
  uniq s m h := hom_ext fun n f => by
    obtain ⟨j, f, rfl⟩ := exists_arrow f
    rw [← Arrow.map_comp, ← Arrow.map_comp, h, (exists_hom s).choose_spec]

end

end FilteredColimit

open FilteredColimit in
/-- The arrows of a filtered colimit of small differential graded categories are the filtered
colimit of the arrows. -/
instance (n : ℤ) : PreservesFilteredColimitsOfSize.{u, u} (arrows.{u, u} k n) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone (isColimit (F := F))
        (Types.FilteredColimit.isColimitOf _ _
          (fun x => let ⟨j, f, h⟩ := exists_arrow (F := F) x; ⟨j, f, h.symm⟩)
          fun _ _ _ _ h => (Types.FilteredColimit.colimit_eq_iff (F ⋙ arrows k n)).1
            (congrArg (fun x : (cocone F).pt.Arrow n => (show Hom _ _ _ from x.hom).1) h)) }

end HigherAlgebra.DGCat
