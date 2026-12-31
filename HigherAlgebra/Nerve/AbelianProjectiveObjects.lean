module

public import HigherToposTheory.Chapter5.CompactProjectiveObjects
public import Mathlib.CategoryTheory.Abelian.Basic
import HigherAlgebra.Nerve.ProjectiveObjects
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.Tactic.Abel

/-!
# Projective objects in the nerve of an abelian category

Let `A` be an abelian category. An object of the nerve of `A` is projective if the functor to spaces
that it corepresents commutes with geometric realizations. We prove that only the zero objects of
`A` have this property. So this notion differs from that of a projective object of `A`, which uses
the functor to sets.

Let `P` be projective in the nerve. We consider the simplicial object that has in degree `n` the
quotient of `P ^ (n + 1)` by the diagonal. It is the bar construction of `P`, and it is zero in
degree `0`. So its colimit is zero, and the category of arrows from `P` to its values is weakly
contractible. The difference of two coordinates defines a functor from this category to the additive
group of endomorphisms of `P`, seen as a category with one object. Such a functor has the same value
on parallel arrows. For the two arrows from degree `1` to degree `0`, this gives `𝟙 P = 0`.
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite SSet
open scoped Simplicial

universe w v u

namespace HigherAlgebra

section Bar

variable {A : Type u} [Category.{v} A] [Abelian A] (P : A)

private noncomputable abbrev power (n : SimplexCategory) : A := ∏ᶜ fun _ : Fin (n.len + 1) => P

private noncomputable abbrev coord (n : SimplexCategory) (i : Fin (n.len + 1)) : power P n ⟶ P :=
  Pi.π (fun _ : Fin (n.len + 1) => P) i

private noncomputable def powerMap {m n : SimplexCategory} (α : m ⟶ n) : power P n ⟶ power P m :=
  Pi.lift fun j => coord P n (α.toOrderHom j)

private noncomputable def diagonal (n : SimplexCategory) : P ⟶ power P n := Pi.lift fun _ => 𝟙 P

private theorem powerMap_coord {m n : SimplexCategory} (α : m ⟶ n) (j) :
    powerMap P α ≫ coord P m j = coord P n (α.toOrderHom j) := limit.lift_π _ _

private theorem diagonal_coord (n : SimplexCategory) (j) : diagonal P n ≫ coord P n j = 𝟙 P :=
  limit.lift_π _ _

private theorem diagonal_powerMap {m n : SimplexCategory} (α : m ⟶ n) :
    diagonal P n ≫ powerMap P α = diagonal P m := Pi.hom_ext _ _ fun j => by
  rw [Category.assoc, powerMap_coord, diagonal_coord, diagonal_coord]

/-- The simplicial object with the quotient of `P ^ (n + 1)` by the diagonal in degree `n`. -/
private noncomputable def bar : SimplexCategoryᵒᵖ ⥤ A where
  obj n := cokernel (diagonal P n.unop)
  map α := cokernel.map _ _ (𝟙 P) (powerMap P α.unop) (by rw [diagonal_powerMap, Category.id_comp])
  map_id n := by
    have h : powerMap P (𝟙 n.unop) = 𝟙 _ := Pi.hom_ext _ _ fun j => by
      rw [powerMap_coord, Category.id_comp]; rfl
    ext
    simp [h]
  map_comp α β := by
    have h : powerMap P (β.unop ≫ α.unop) = powerMap P α.unop ≫ powerMap P β.unop :=
      Pi.hom_ext _ _ fun j => by
        rw [powerMap_coord, Category.assoc, powerMap_coord, powerMap_coord]; rfl
    ext
    simp [h]

private noncomputable def barπ (n : SimplexCategory) : power P n ⟶ (bar P).obj (op n) :=
  cokernel.π (diagonal P n)

private instance (n : SimplexCategory) : Epi (barπ P n) :=
  inferInstanceAs (Epi (cokernel.π (diagonal P n)))

private theorem barπ_map {m n : SimplexCategory} (α : m ⟶ n) :
    barπ P n ≫ (bar P).map α.op = powerMap P α ≫ barπ P m := cokernel.π_desc _ _ _

/-- The difference of the coordinates at the image of the last vertex and at the last vertex. -/
private noncomputable def barDifference {m n : SimplexCategory} (α : m ⟶ n) :
    (bar P).obj (op n) ⟶ P :=
  cokernel.desc _ (coord P n (α.toOrderHom (Fin.last _)) - coord P n (Fin.last _))
    (by rw [Preadditive.comp_sub, diagonal_coord, diagonal_coord, sub_self])

private theorem barπ_barDifference {m n : SimplexCategory} (α : m ⟶ n) :
    barπ P n ≫ barDifference P α =
      coord P n (α.toOrderHom (Fin.last _)) - coord P n (Fin.last _) := cokernel.π_desc _ _ _

private theorem barDifference_id (n : SimplexCategory) : barDifference P (𝟙 n) = 0 := by
  refine (cancel_epi (barπ P n)).1 ?_
  rw [barπ_barDifference, comp_zero]
  exact sub_self _

private theorem barDifference_comp {l m n : SimplexCategory} (β : l ⟶ m) (α : m ⟶ n) :
    barDifference P (β ≫ α) = barDifference P α + (bar P).map α.op ≫ barDifference P β := by
  refine (cancel_epi (barπ P n)).1 ?_
  rw [Preadditive.comp_add, barπ_barDifference, barπ_barDifference, ← Category.assoc, barπ_map,
    Category.assoc, barπ_barDifference, Preadditive.comp_sub, powerMap_coord, powerMap_coord]
  change coord P n (α.toOrderHom (β.toOrderHom (Fin.last _))) - _ = _
  abel

private theorem isZero_bar_zero : IsZero ((bar P).obj (op ⦋0⦌)) := by
  have h : coord P ⦋0⦌ 0 ≫ diagonal P ⦋0⦌ = 𝟙 _ := Pi.hom_ext _ _ fun j => by
    rw [Category.assoc, diagonal_coord, Category.comp_id, Category.id_comp,
      Subsingleton.elim (α := Fin 1) j 0]
  have : IsSplitEpi (diagonal P ⦋0⦌) := ⟨⟨⟨_, h⟩⟩⟩
  exact isZero_cokernel_of_epi _

/-- The arrow `P ⟶ P ^ 2 ⟶ (bar P)₁` given by the identity in the first coordinate. -/
private noncomputable def barEdge : P ⟶ (bar P).obj (op ⦋1⦌) :=
  Pi.lift (fun i : Fin 2 => if i = 0 then 𝟙 P else 0) ≫ barπ P ⦋1⦌

private theorem barEdge_barDifference (i : Fin 2) :
    barEdge P ≫ barDifference P (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) = if i = 0 then 𝟙 P else 0 := by
  have h (j : Fin 2) : Pi.lift (fun i : Fin 2 => if i = 0 then 𝟙 P else 0) ≫ coord P ⦋1⦌ j =
      if j = 0 then 𝟙 P else 0 := limit.lift_π _ _
  rw [barEdge, Category.assoc, barπ_barDifference, Preadditive.comp_sub, h, h]
  exact sub_zero _

end Bar

/-- A functor from a category with weakly contractible nerve to a groupoid has the same value on
parallel arrows. -/
private theorem map_eq_map_of_isWeaklyContractible {C D : Type w} [SmallCategory C]
    [SmallCategory D] [IsGroupoid D] (hC : IsWeaklyContractible (nerve C)) (F : C ⥤ D) {a b : C}
    (p q : a ⟶ b) : F.map p = F.map q := by
  obtain ⟨d, ⟨e⟩⟩ := exists_iso_const_of_isWeaklyContractible_nerve hC F
  exact (cancel_epi (e.hom.app a)).1 ((e.hom.naturality p).symm.trans (e.hom.naturality q))

private instance {G : Type v} [Group G] : IsGroupoid (AsSmall.{w} (SingleObj G)) where
  all_isIso f := by
    have : IsIso ((AsSmall.equiv (C := SingleObj G)).inverse.map f) := IsGroupoid.all_isIso _
    exact isIso_of_reflects_iso f AsSmall.equiv.inverse

variable {A : Type u} [Category.{v} A]

/-- The nerves of a category and of its copy with morphisms in a larger universe. -/
private def nerveAsSmallIso : (nerve (AsSmall.{max u v} A) : SSet.{max u v}) ≅ nerve A where
  hom := { app _ := ↾fun x => (x ⋙ AsSmall.down : ComposableArrows _ _) }
  inv := { app _ := ↾fun x => (x ⋙ AsSmall.up : ComposableArrows _ _) }

private theorem isProjectiveObject_up_iff (P : A) :
    IsProjectiveObject (C := nerve (AsSmall.{max u v} A)) (nerveVertex (AsSmall.up.obj P)) ↔
      IsProjectiveObject (C := nerve A) (ComposableArrows.mk₀ P) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact Eq.mp (congrArg (IsProjectiveObject (C := nerve A)) (ComposableArrows.ext₀ rfl))
      (isProjectiveObject_iso_app nerveAsSmallIso h)
  · exact Eq.mp (congrArg (IsProjectiveObject (C := nerve (AsSmall.{max u v} A)))
      (ComposableArrows.ext₀ rfl)) (isProjectiveObject_iso_app nerveAsSmallIso.symm h)

private theorem isZero_up [HasZeroMorphisms A] {Z : A} (h : IsZero Z) :
    IsZero ((AsSmall.up.{v, u, max u v} (C := A)).obj Z) :=
  ⟨fun _ => ⟨⟨⟨ULift.up (h.to_ _)⟩, fun _ => ULift.ext (h.eq_of_src _ _)⟩⟩,
    fun _ => ⟨⟨⟨ULift.up (h.from_ _)⟩, fun _ => ULift.ext (h.eq_of_tgt _ _)⟩⟩⟩

variable [Abelian A]

private theorem isZero_of_isProjectiveObject {P : A}
    (h : IsProjectiveObject (C := nerve A) (ComposableArrows.mk₀ P)) : IsZero P := by
  let D : LiftedSimplexOp.{max u v} ⥤ AsSmall.{max u v} A :=
    (AsSmall.down (C := SimplexCategory)).op ⋙ bar P ⋙ AsSmall.up
  have h₀ : IsZero (D.obj (op (AsSmall.up.obj ⦋0⦌))) := isZero_up (isZero_bar_zero P)
  -- The colimit of the bar construction is zero.
  let s : Cocone D :=
    ⟨_, { app := fun _ => h₀.from_ _, naturality := fun _ _ _ => h₀.eq_of_tgt _ _ }⟩
  have hs : IsColimit s := by
    refine ⟨fun t => h₀.to_ _, fun t j => ?_, fun t m _ => h₀.eq_of_src _ _⟩
    let q : j ⟶ op (AsSmall.up.obj ⦋0⦌) :=
      (AsSmall.up.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj j.unop) 0)).op
    rw [← t.w q, ← s.w q, Category.assoc]
    exact congrArg (D.map q ≫ ·) (h₀.eq_of_src _ _)
  have hE := isWeaklyContractible_nerve_structuredArrow_of_isProjectiveObject
    ((isProjectiveObject_up_iff P).2 h) hs h₀.isTerminal
  -- The functor to the group of endomorphisms of `P`.
  let Φ : StructuredArrow (AsSmall.up.obj P : AsSmall.{max u v} A) D ⥤
      SingleObj (Multiplicative (P ⟶ P)) :=
    { obj := fun _ => SingleObj.star _
      map := fun {a b} f => Multiplicative.ofAdd (a.hom.down ≫ barDifference P f.right.unop.down)
      map_id := fun a => congrArg Multiplicative.ofAdd
        ((congrArg (a.hom.down ≫ ·) (barDifference_id P _)).trans comp_zero)
      map_comp := fun {a b c} f g => by
        have e : b.hom.down = a.hom.down ≫ (bar P).map f.right.unop.down.op :=
          (congrArg ULift.down (StructuredArrow.w f)).symm
        refine congrArg Multiplicative.ofAdd
          ((congrArg (a.hom.down ≫ ·) (barDifference_comp P _ _)).trans ?_)
        exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) rfl
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e.symm))).trans (add_comm _ _)) }
  let a : StructuredArrow (AsSmall.up.obj P : AsSmall.{max u v} A) D :=
    StructuredArrow.mk (Y := op (AsSmall.up.obj ⦋1⦌)) (ULift.up (barEdge P))
  let b : StructuredArrow (AsSmall.up.obj P : AsSmall.{max u v} A) D :=
    StructuredArrow.mk (Y := op (AsSmall.up.obj ⦋0⦌)) (h₀.from_ _)
  let g (i : Fin 2) : a ⟶ b := StructuredArrow.homMk
    (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op (h₀.eq_of_tgt _ _)
  have key : barEdge P ≫ barDifference P (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
      barEdge P ≫ barDifference P (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    congrArg (fun f => Multiplicative.toAdd (ULift.down f)) (map_eq_map_of_isWeaklyContractible hE
      (Φ ⋙ AsSmall.up.{v, 0, max u v}) (g 0) (g 1))
  rw [barEdge_barDifference, barEdge_barDifference] at key
  exact (IsZero.iff_id_eq_zero P).2 key

/-- An abelian category has colimits of simplicial objects, since they are colimits over the
finite category of the objects `⦋0⦌` and `⦋1⦌`. -/
theorem hasColimitsOfShape_simplexCategoryOp : HasColimitsOfShape SimplexCategoryᵒᵖ A := by
  let J := SimplexCategory.Truncated 1
  have : Finite J := Finite.of_injective
    (fun j : J => (⟨j.obj.len, by have := j.property; lia⟩ : Fin 2)) fun i j h =>
      ObjectProperty.FullSubcategory.ext (SimplexCategory.ext (congrArg Fin.val h))
  have (i j : J) : Finite (i ⟶ j) :=
    Finite.of_injective (fun f => f.hom) fun _ _ h => ObjectProperty.hom_ext _ h
  have : Finite Jᵒᵖ := Finite.of_equiv _ equivToOpposite
  have (i j : Jᵒᵖ) : Finite (i ⟶ j) := Finite.of_equiv _ (opEquiv i j).symm
  let : FinCategory Jᵒᵖ := ⟨Fintype.ofFinite _, fun _ _ => Fintype.ofFinite _⟩
  exact Functor.Final.hasColimitsOfShape_of_final (SimplexCategory.Truncated.inclusion 1).op

/-- An object of an abelian category is projective in the nerve exactly when it is a zero object.
Here projective means that the corepresented functor to spaces commutes with geometric
realizations. -/
theorem isProjectiveObject_nerve_iff_isZero (P : A) :
    IsProjectiveObject (C := nerve A) (ComposableArrows.mk₀ P) ↔ IsZero P := by
  refine ⟨isZero_of_isProjectiveObject, fun h => (isProjectiveObject_up_iff P).1 ?_⟩
  have := hasColimitsOfShape_simplexCategoryOp (A := A)
  have : HasColimitsOfShape LiftedSimplexOp.{max u v} A :=
    hasColimitsOfShape_of_equivalence (AsSmall.equiv.{0, 0, max u v} (C := SimplexCategory)).op
  have : HasColimitsOfShape LiftedSimplexOp.{max u v} (AsSmall.{max u v} A) :=
    Adjunction.hasColimitsOfShape_of_equivalence (AsSmall.equiv.{v, u, max u v} (C := A)).inverse
  exact isProjectiveObject_nerveVertex_of_isInitial (isZero_up h).isInitial

end HigherAlgebra
