module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Quasicategories.NerveHomotopyCategory
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
public import Mathlib.CategoryTheory.Limits.HasLimits
import HigherAlgebra.Limits.ColimitPreservation
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

/-!
# Colimits in the nerve of a category

Let `A` be an ordinary category and let `J` be a small category.

* The nerve of `A` has colimits of shape `nerve J` exactly when `A` has colimits of shape `J`
  (`hasColimitsOfShape_nerve_iff`).
* Let `f` be a functor from a quasicategory `C` to the nerve of `A`, and let `q` be a cone diagram
  in `C` that `f` sends to a colimit diagram. The functor from the homotopy category of `C` to `A`
  sends the legs of `q` to a colimit cocone in `A` (`exists_isColimit_homotopyCategory`). The same
  holds for every isomorphic functor (`exists_isColimit_of_iso`).
-/

public section

open CategoryTheory Opposite HigherToposTheory HigherAlgebra.Quasicategories
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Limits

/-- The legs of the image of a cone are the images of the legs. -/
private theorem joinConeLeg_comp_edge {K C D : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (f : C ⟶ D) (x : K _⦋0⦌) :
    (joinConeLeg (q ≫ f) x).edge = f.app (op ⦋1⦌) (joinConeLeg q x).edge :=
  SSet.yonedaEquiv_comp (joinConeLegMap x ≫ q) f

section Small

open scoped CategoryTheory.Join

variable {J A : Type u} [SmallCategory J] [SmallCategory A]

/-- Every cone in the nerve of a category is given by a cocone. -/
private theorem exists_nerveCoconeDiagram_eq (F : J ⥤ A)
    (c : simplicialJoin (nerve J) (Δ[0] : SSet.{u}) ⟶ nerve A)
    (hc : simplicialJoinInl _ _ ≫ c = nerveMap F) :
    ∃ s : Limits.Cocone F, nerveCoconeDiagram s = c := by
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨c, hc⟩
  let s : Limits.Cocone F := nerveEquiv ((nerveCoconeIso F).inv.app (op ⦋0⦌) x)
  refine ⟨s, ?_⟩
  have hx : (nerveCoconeIso F).hom.app (op ⦋0⦌) (nerveEquiv.symm s) = x :=
    (congrArg _ (nerveEquiv.symm_apply_apply _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveCoconeIso F).inv_hom_id _) x)
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  exact (congrArg (fun y ↦ (simplicialUndercategoryVertexEquiv (nerveMap F) y).val) hx).trans
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

/-- An edge between vertices with at most one morphism is the edge of this morphism. -/
private theorem edge_eq_mk₁ {x y : (nerve A) _⦋0⦌} (e : Edge x y) {a b : A}
    (hx : x = nerveEquiv.symm a) (hy : y = nerveEquiv.symm b) (f : a ⟶ b)
    (h : Subsingleton (a ⟶ b)) : e.edge = ComposableArrows.mk₁ f := by
  subst hx hy
  exact congrArg Edge.edge (nerve.homEquiv.injective (h.elim _ _) : e = nerve.edgeMk f)

/-- The legs of the cone given by a cocone. -/
private theorem joinConeLeg_nerveCoconeDiagram_edge {F : J ⥤ A} (s : Limits.Cocone F) (j : J) :
    (joinConeLeg (nerveCoconeDiagram s) (nerveEquiv.symm j)).edge =
      ComposableArrows.mk₁ (s.ι.app j) := by
  let B := ULift.{u} (Fin 1)
  let b : B := ⟨0⟩
  let c : Limits.Cocone (Join.inclLeft J B) :=
    { pt := Join.right b
      ι := { app i := Join.edge i b
             naturality _ _ _ := Subsingleton.elim (α := (Join.left _ ⟶ Join.right _)) _ _ } }
  let K : J ⋆ B ⥤ A := coconeJoinExtension ((Functor.const B).obj s)
  have h : nerveCoconeDiagram s = nerveCoconeDiagram c ≫ nerveMap K :=
    (WeakExponentialLimit.nerveCoconeDiagram_comp_nerveMap c K).symm
  have hc : (joinConeLeg (nerveCoconeDiagram c) (nerveEquiv.symm j)).edge =
      ComposableArrows.mk₁ (Join.edge j b) := by
    refine edge_eq_mk₁ _ ?_ ?_ _ inferInstance
    · rw [nerveCoconeDiagram_inl]
      exact ComposableArrows.ext₀ rfl
    · rw [nerveCoconeDiagram_inr]
      exact Equiv.apply_symm_apply _ _
  rw [h]
  exact (joinConeLeg_comp_edge _ _ _).trans
    ((congrArg ((nerveMap K).app (op ⦋1⦌)) hc).trans (nerveMap_app_mk₁ _ _))

private theorem hasColimitsOfShape_nerve_iff_of_small :
    HasColimitsOfShape (nerve J) (nerve A) ↔ CategoryTheory.Limits.HasColimitsOfShape J A := by
  refine ⟨fun h ↦ ⟨fun F ↦ ?_⟩, fun h p ↦ ?_⟩
  · obtain ⟨c, hc, hcol⟩ := h (nerveMap F)
    obtain ⟨s, rfl⟩ := exists_nerveCoconeDiagram_eq F c hc
    exact ⟨⟨s, ((isColimitDiagram_nerveCoconeDiagram_iff s).1 hcol).some⟩⟩
  · exact ⟨nerveCoconeDiagram (Limits.colimit.cocone (nerveFunctorPreimage p)),
      (nerveCoconeDiagram_inl _).trans (nerveMap_nerveFunctorPreimage p),
      (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨Limits.colimit.isColimit _⟩⟩

end Small

variable {J : Type (max w v)} [SmallCategory J] (A : Type w) [Category.{v} A]

/-- The nerve of a category and the nerve of its copy with morphisms in a larger universe. -/
@[expose] def nerveAsSmallIso : nerve A ≅ nerve (AsSmall.{0} A) where
  hom := { app _ := ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
  inv := { app _ := ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }

/-- The nerve of a category `A` has colimits of shape `nerve J` exactly when `A` has colimits of
shape `J`. -/
theorem hasColimitsOfShape_nerve_iff :
    HasColimitsOfShape (nerve J) (nerve A) ↔ CategoryTheory.Limits.HasColimitsOfShape J A := by
  have h₁ : HasColimitsOfShape (nerve J) (nerve A) ↔
      HasColimitsOfShape (nerve J) (nerve (AsSmall.{0} A)) :=
    ⟨.of_iso (nerveAsSmallIso A), .of_iso (nerveAsSmallIso A).symm⟩
  rw [h₁, hasColimitsOfShape_nerve_iff_of_small]
  exact ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := A)).functor,
    fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := A)).inverse⟩

variable {A}

/-- The morphism of an edge of the nerve of `A`, computed in the copy of `A`. -/
private theorem homEquiv_eq_of_app_eq {x y : (nerve A) _⦋0⦌} (e : Edge x y) {a b : AsSmall.{0} A}
    (φ : a ⟶ b) (h : (nerveAsSmallIso A).hom.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ φ) :
    ∃ (hx : nerveEquiv x = AsSmall.down.obj a) (hy : nerveEquiv y = AsSmall.down.obj b),
      nerve.homEquiv e = eqToHom hx ≫ AsSmall.down.map φ ≫ eqToHom hy.symm := by
  have h' : e.edge = ComposableArrows.mk₁ (AsSmall.down.map φ) := by
    refine Eq.trans ?_ ((congrArg ((nerveAsSmallIso A).inv.app (op ⦋1⦌)) h).trans ?_)
    · exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (nerveAsSmallIso A).hom_inv_id (op ⦋1⦌)) e.edge).symm
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain rfl : x = nerveEquiv.symm (AsSmall.down.obj a) := by
    rw [← e.src_eq, h']; exact ComposableArrows.ext₀ rfl
  obtain rfl : y = nerveEquiv.symm (AsSmall.down.obj b) := by
    rw [← e.tgt_eq, h']; exact ComposableArrows.ext₀ rfl
  obtain rfl : e = nerve.edgeMk (AsSmall.down.map φ) := Edge.ext h'
  exact ⟨rfl, rfl, (nerve.homEquiv_edgeMk _).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- A cocone is a colimit cocone if its data agree with those of a colimit cocone. -/
private theorem exists_isColimit_of_eq {F D : J ⥤ A} {s : Limits.Cocone F}
    (hs : Limits.IsColimit s) (h₀ : ∀ j, D.obj j = F.obj j)
    (h₁ : ∀ i j (g : i ⟶ j), D.map g = eqToHom (h₀ i) ≫ F.map g ≫ eqToHom (h₀ j).symm) {x : A}
    (hx : x = s.pt) (ι : ∀ j, D.obj j ⟶ x)
    (h : ∀ j, ι j = eqToHom (h₀ j) ≫ s.ι.app j ≫ eqToHom hx.symm) :
    ∃ w, Nonempty (Limits.IsColimit (Limits.Cocone.mk x { app := ι, naturality := w })) := by
  obtain rfl : D = F := CategoryTheory.Functor.ext h₀ h₁
  subst hx
  obtain rfl : ι = s.ι.app := funext fun j ↦ (h j).trans (by simp)
  exact ⟨s.ι.naturality, ⟨hs⟩⟩

/-- Let `q` be a cone diagram in `C` which the functor `f : C ⟶ nerve A` sends to a colimit diagram.
Then the images of the legs of `q` in `A` form a colimit cocone. -/
theorem exists_isColimit_homotopyCategory {C : SSet.{max w v}} [C.Quasicategory] (f : C ⟶ nerve A)
    (q : simplicialRightCone (nerve J) ⟶ C) (hq : IsColimitDiagram (q ≫ f)) :
    let G := mapHomotopyCategory f ⋙ nerveHomotopyCategoryFunctor A
    ∃ w, Nonempty (Limits.IsColimit (Limits.Cocone.mk (G.obj (mk (colimitConeApex q)))
      { app j := G.map (homMk (joinConeLeg q (nerveEquiv.symm j))), naturality := w } :
        Limits.Cocone (homotopyCategoryFunctor (simplicialJoinInl _ _ ≫ q) ⋙ G))) := by
  intro G
  let I := nerveAsSmallIso A
  let F := nerveFunctorPreimage (simplicialJoinInl _ _ ≫ q ≫ f ≫ I.hom)
  have hF : simplicialJoinInl _ _ ≫ q ≫ f ≫ I.hom = nerveMap F :=
    (nerveMap_nerveFunctorPreimage _).symm
  obtain ⟨s, hs⟩ := exists_nerveCoconeDiagram_eq F _ hF
  have hc : IsColimitDiagram (nerveCoconeDiagram s) := by
    rw [hs]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso I.hom) (q ≫ f)).2 hq
  obtain ⟨hc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff s).1 hc
  have hG {x y : C _⦋0⦌} (e : Edge x y) : G.map (homMk e) = nerve.homEquiv (e.map f) :=
    (congrArg (nerveHomotopyCategoryFunctor A).map (SSet.mapHomotopyCategory_map_homMk f e)).trans
      (nerveHomotopyCategoryFunctor_map A _)
  have hl (j : J) := homEquiv_eq_of_app_eq ((joinConeLeg q (nerveEquiv.symm j)).map f)
    (s.ι.app j) (by
      refine Eq.trans ?_ (joinConeLeg_nerveCoconeDiagram_edge s j)
      rw [hs]
      exact (joinConeLeg_comp_edge q (f ≫ I.hom) _).symm)
  have hm {i j : J} (g : i ⟶ j) := homEquiv_eq_of_app_eq
    (((nerve.edgeMk g).map (simplicialJoinInl _ _ ≫ q)).map f) (F.map g)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌)) (nerve.edgeMk g).edge).trans
      (nerveMap_app_mk₁ _ _))
  have hx : nerveEquiv (f.app (op ⦋0⦌) (colimitConeApex q)) = AsSmall.down.obj s.pt := by
    refine congrArg (nerveEquiv ∘ (nerveAsSmallIso A).inv.app (op ⦋0⦌))
      (?_ : I.hom.app (op ⦋0⦌) _ = nerveEquiv.symm s.pt)
    refine (SSet.yonedaEquiv_comp (simplicialJoinInr _ _ ≫ q) (f ≫ I.hom)).symm.trans ?_
    refine Eq.trans (congrArg (fun k ↦ SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ k)) hs.symm) ?_
    exact (congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr s)).trans (Equiv.apply_symm_apply _ _)
  exact exists_isColimit_of_eq (Limits.isColimitOfPreserves (AsSmall.equiv (C := A)).inverse hc)
    (fun j ↦ (hl j).choose) (fun i j g ↦ (hG _).trans (hm g).choose_spec.choose_spec)
    hx _ fun j ↦ (hG _).trans (hl j).choose_spec.choose_spec

/-- A colimit cocone that is the image of a family of morphisms under a functor gives a colimit
cocone for an isomorphic functor. -/
private theorem exists_isColimit_map_of_iso {D : Type*} [Category* D] {G G' : D ⥤ A} (i : G' ≅ G)
    {F : J ⥤ D} {x : D} (l : ∀ j, F.obj j ⟶ x)
    (h : ∃ w, Nonempty (Limits.IsColimit (Limits.Cocone.mk (G'.obj x)
      { app j := G'.map (l j), naturality := w } : Limits.Cocone (F ⋙ G')))) :
    ∃ w, Nonempty (Limits.IsColimit (Limits.Cocone.mk (G.obj x)
      { app j := G.map (l j), naturality := w } : Limits.Cocone (F ⋙ G))) := by
  obtain ⟨w, ⟨h⟩⟩ := h
  have hi (j : J) : i.inv.app _ ≫ G'.map (l j) ≫ i.hom.app _ = G.map (l j) := by
    rw [i.hom.naturality, Iso.inv_hom_id_app_assoc]
  have w' ⦃j k : J⦄ (g : j ⟶ k) : (F ⋙ G).map g ≫ G.map (l k) =
      G.map (l j) ≫ ((Functor.const J).obj (G.obj x)).map g := by
    have hw := w g
    dsimp at hw ⊢
    rw [Category.comp_id] at hw ⊢
    rw [← hi k, i.inv.naturality_assoc, reassoc_of% hw, hi]
  let c : Limits.Cocone (F ⋙ G) := Limits.Cocone.mk (G.obj x)
    { app j := G.map (l j), naturality := w' }
  let c' : Limits.Cocone (F ⋙ G') := Limits.Cocone.mk (G'.obj x)
    { app j := G'.map (l j), naturality := w }
  exact ⟨w', ⟨Limits.IsColimit.equivOfNatIsoOfIso (Functor.isoWhiskerLeft F i) c' c
    (Limits.Cocone.ext (i.app x) fun j ↦ (Category.assoc _ _ _).trans (hi j)) h⟩⟩

/-- Let `q` be a cone diagram in `C` which the functor `f : C ⟶ nerve A` sends to a colimit diagram,
and let the functor `G` from the homotopy category of `C` to `A` be isomorphic to the one given by
`f`. If the morphisms `l j` are represented by the legs of `q`, then the morphisms `G (l j)` form a
colimit cocone. -/
theorem exists_isColimit_of_iso {C : SSet.{max w v}} [C.Quasicategory] {f : C ⟶ nerve A}
    {G : C.HomotopyCategory ⥤ A} (i : mapHomotopyCategory f ⋙ nerveHomotopyCategoryFunctor A ≅ G)
    {q : simplicialRightCone (nerve J) ⟶ C} (hq : IsColimitDiagram (q ≫ f)) {X : nerve J ⟶ C}
    (hX : simplicialJoinInl _ _ ≫ q = X)
    {l : ∀ j : J, mk (X.app (op ⦋0⦌) (nerveEquiv.symm j)) ⟶ mk (colimitConeApex q)}
    (hl : ∀ j, Represents (SSet.yonedaEquiv.symm (joinConeLeg q (nerveEquiv.symm j)).edge) (l j)) :
    ∃ w, Nonempty (Limits.IsColimit (Limits.Cocone.mk (G.obj (mk (colimitConeApex q)))
      { app j := G.map (l j), naturality := w } :
        Limits.Cocone (homotopyCategoryFunctor X ⋙ G))) := by
  subst hX
  obtain rfl : l = fun j ↦ homMk (joinConeLeg q (nerveEquiv.symm j)) := funext fun j ↦ by
    obtain ⟨e, he, hl⟩ := hl j
    exact hl.symm.trans (congrArg homMk (Edge.ext (SSet.yonedaEquiv.symm.injective he)))
  exact exists_isColimit_map_of_iso i _ (exists_isColimit_homotopyCategory f q hq)

end HigherAlgebra.Limits
