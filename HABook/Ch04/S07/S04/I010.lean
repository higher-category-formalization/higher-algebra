module

public import HASpec.Ch04.S07.S04.I010
import HigherAlgebra.BiCartesian.ModelStructure
import HigherAlgebra.ModelCategory.Recognition
import HigherAlgebra.SimplicialCategory.Recognition
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Presentable.Adjunction

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherAlgebra.BiCartesian HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration IsCombinatorialModelCategory IsLeftProper isLeftProper_iff)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HABook

namespace BiCartesianTransport

attribute [local instance] HigherToposTheory.KanModelStructure.originalKanModel

private theorem kanComplex_of_iso {X Y : SSet.{u}} [Y.KanComplex] (e : X ≅ Y) :
    X.KanComplex :=
  HomotopicalAlgebra.isFibrant_of_fibration e.hom

private theorem hasSimplicialHomotopyInverse_iff_of_iso {X Y X' Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    {f : X ⟶ Y} {g : X' ⟶ Y'} (e₁ : X ≅ X') (e₂ : Y ≅ Y') (hsq : f ≫ e₂.hom = e₁.hom ≫ g) :
    HasSimplicialHomotopyInverse f ↔ HasSimplicialHomotopyInverse g := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  have h : toKanHomotopyCategory.map f ≫ (toKanHomotopyCategory.mapIso e₂).hom =
      (toKanHomotopyCategory.mapIso e₁).hom ≫ toKanHomotopyCategory.map g := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, hsq]
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.mapIso e₂).hom, h, isIso_comp_left_iff]

/-- The explicit sigma-type of doubly marked simplicial sets over `S` from `HASpec`. -/
private abbrev DoublyMarked (S : SSet.{u}) : Type (u + 1) :=
  Σ (X : SSet.{u}) (_ : X ⟶ S),
    {E : Set ((Δ[1] : SSet.{u}) ⟶ X) // ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ E} ×
    {E' : Set ((Δ[1] : SSet.{u}) ⟶ X) // ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ E'}

local instance instCategory (S : SSet.{u}) : Category.{u} (DoublyMarked S) where
  Hom A B :=
    {f : A.1 ⟶ B.1 //
      f ≫ B.2.1 = A.2.1 ∧
      (∀ e ∈ A.2.2.1.1, e ≫ f ∈ B.2.2.1.1) ∧
      (∀ e ∈ A.2.2.2.1, e ≫ f ∈ B.2.2.2.1)}
  id A := ⟨𝟙 A.1, Category.id_comp _, fun _ h ↦ by simpa using h, fun _ h ↦ by simpa using h⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2.1, f.2.1],
    fun e h ↦ by rw [← Category.assoc]; exact g.2.2.1 _ (f.2.2.1 e h),
    fun e h ↦ by rw [← Category.assoc]; exact g.2.2.2 _ (f.2.2.2 e h)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

private abbrev isBifibered {S : SSet.{u}} (A : DoublyMarked S) : Prop :=
  IsCartesianFibration A.2.1 ∧ IsCocartesianFibration A.2.1 ∧
    A.2.2.1.1 = {e | IsCartesianEdge A.2.1 e} ∧
    A.2.2.2.1 = {e | IsCocartesianEdge A.2.1 e}

private abbrev mapSpace {S : SSet.{u}} (A B : DoublyMarked S) : SSet.{u} :=
  { obj := fun n ↦
      {h : (Δ[n.unop.len] : SSet.{u}) ⊗ A.1 ⟶ B.1 //
        h ≫ B.2.1 = snd _ _ ≫ A.2.1 ∧
        (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[n.unop.len] : SSet.{u}) ⊗ A.1,
          e ≫ snd _ _ ∈ A.2.2.1.1 → e ≫ h ∈ B.2.2.1.1) ∧
        (∀ e : (Δ[1] : SSet.{u}) ⟶ (Δ[n.unop.len] : SSet.{u}) ⊗ A.1,
          e ≫ snd _ _ ∈ A.2.2.2.1 → e ≫ h ∈ B.2.2.2.1)}
    map := fun {m n} θ ↦ TypeCat.ofHom fun h ↦
      ⟨(stdSimplex.map θ.unop ▷ A.1) ≫ h.1,
        by rw [Category.assoc, h.2.1, whiskerRight_snd_assoc],
        fun e he ↦ by
          rw [← Category.assoc]
          exact h.2.2.1 _ (by rwa [Category.assoc, whiskerRight_snd]),
        fun e he ↦ by
          rw [← Category.assoc]
          exact h.2.2.2 _ (by rwa [Category.assoc, whiskerRight_snd])⟩
    map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
      change (stdSimplex.map (𝟙 _) ▷ A.1) ≫ h.1 = h.1
      simp)
    map_comp := fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
      change (stdSimplex.map (_ ≫ _) ▷ A.1) ≫ h.1 =
        (stdSimplex.map _ ▷ A.1) ≫ (stdSimplex.map _ ▷ A.1) ≫ h.1
      simp [Category.assoc]) }

private abbrev preMap {S : SSet.{u}} {A B : DoublyMarked S} (α : A ⟶ B) (Z : DoublyMarked S) :
    mapSpace B Z ⟶ mapSpace A Z :=
  { app := fun n ↦ TypeCat.ofHom fun h ↦
      ⟨((Δ[n.unop.len] : SSet.{u}) ◁ α.1) ≫ h.1,
        by rw [Category.assoc, h.2.1, whiskerLeft_snd_assoc, α.2.1],
        fun e he ↦ by
          rw [← Category.assoc]
          exact h.2.2.1 _
            (by rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]; exact α.2.2.1 _ he),
        fun e he ↦ by
          rw [← Category.assoc]
          exact h.2.2.2 _
            (by rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]; exact α.2.2.2 _ he)⟩
    naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
      change ((Δ[_] : SSet.{u}) ◁ α.1) ≫ (stdSimplex.map θ.unop ▷ B.1) ≫ h.1 =
        (stdSimplex.map θ.unop ▷ A.1) ≫ ((Δ[_] : SSet.{u}) ◁ α.1) ≫ h.1
      rw [← Category.assoc, ← Category.assoc, whisker_exchange]) }

private def toOver (S : SSet.{u}) : DoublyMarked S ⥤ DoublyMarkedOver S where
  obj A := Over.mk (f := (⟨A.2.1, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨A.1, A.2.2.1.1, A.2.2.2.1, A.2.2.1.2, A.2.2.2.2⟩ ⟶ DoublyMarkedSSet.sharpSharp.obj S))
  map f := DoublyMarkedOver.homMk f.1 f.2.1 (fun h ↦ f.2.2.1 _ h) (fun h ↦ f.2.2.2 _ h)
  map_id _ := DoublyMarkedOver.hom_ext rfl
  map_comp _ _ := DoublyMarkedOver.hom_ext rfl

private def fromOver (S : SSet.{u}) : DoublyMarkedOver S ⥤ DoublyMarked S where
  obj X := ⟨X.left.obj, X.hom.hom, ⟨X.left.cart, X.left.const_mem_cart⟩,
    ⟨X.left.cocart, X.left.const_mem_cocart⟩⟩
  map f := ⟨f.left.hom, congrArg DoublyMarkedSSet.Hom.hom (Over.w f),
    fun _ h ↦ f.left.map_mem_cart h, fun _ h ↦ f.left.map_mem_cocart h⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

private def eqv (S : SSet.{u}) : DoublyMarked S ≌ DoublyMarkedOver S where
  functor := toOver S
  inverse := fromOver S
  unitIso := NatIso.ofComponents (fun A ↦ Iso.refl A)
    (fun _ ↦ Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := DoublyMarkedOver.homMk (𝟙 X.left.obj) (Category.id_comp _)
          (fun {e} h ↦ by
            let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj := e
            change e' ≫ 𝟙 X.left.obj ∈ X.left.cart
            rwa [Category.comp_id])
          (fun {e} h ↦ by
            let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj := e
            change e' ≫ 𝟙 X.left.obj ∈ X.left.cocart
            rwa [Category.comp_id])
        inv := DoublyMarkedOver.homMk (𝟙 X.left.obj) (Category.id_comp _)
          (fun {e} h ↦ by
            let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj := e
            change e' ≫ 𝟙 X.left.obj ∈ X.left.cart
            rwa [Category.comp_id])
          (fun {e} h ↦ by
            let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj := e
            change e' ≫ 𝟙 X.left.obj ∈ X.left.cocart
            rwa [Category.comp_id])
        hom_inv_id := DoublyMarkedOver.hom_ext (Category.id_comp _)
        inv_hom_id := DoublyMarkedOver.hom_ext (Category.id_comp _) })
    (fun _ ↦ DoublyMarkedOver.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := DoublyMarkedOver.hom_ext (Category.id_comp _)

private def mapIso {S : SSet.{u}} (A B : DoublyMarked S) :
    mapSpace A B ≅ ((toOver S).obj A ⟶[SSet.{u}] (toOver S).obj B) :=
  NatIso.ofComponents (fun n ↦
    { hom := TypeCat.ofHom fun h ↦
        let h1 : (Δ[n.unop.len] : SSet.{u}) ⊗ A.1 ⟶ B.1 := h.1
        DoublyMarkedOver.homMk (X := ((DoublyMarkedOver.tensor S).obj ((toOver S).obj A)).obj
            (stdSimplex.obj n.unop)) (Y := (toOver S).obj B)
          ((β_ A.1 Δ[n.unop.len]).hom ≫ h1)
          (show ((β_ A.1 Δ[n.unop.len]).hom ≫ h1) ≫ B.2.1 = fst A.1 Δ[n.unop.len] ≫ A.2.1 by
            rw [Category.assoc, h.2.1, braiding_hom_snd_assoc])
          (fun {e} he ↦ by
            let e' : (Δ[1] : SSet.{u}) ⟶ A.1 ⊗ Δ[n.unop.len] := e
            have he' : e' ≫ fst A.1 Δ[n.unop.len] ∈ A.2.2.1.1 := he
            change e' ≫ (β_ A.1 Δ[n.unop.len]).hom ≫ h1 ∈ B.2.2.1.1
            rw [← Category.assoc]
            exact h.2.2.1 _ (by rwa [Category.assoc, braiding_hom_snd]))
          (fun {e} he ↦ by
            let e' : (Δ[1] : SSet.{u}) ⟶ A.1 ⊗ Δ[n.unop.len] := e
            have he' : e' ≫ fst A.1 Δ[n.unop.len] ∈ A.2.2.2.1 := he
            change e' ≫ (β_ A.1 Δ[n.unop.len]).hom ≫ h1 ∈ B.2.2.2.1
            rw [← Category.assoc]
            exact h.2.2.2 _ (by rwa [Category.assoc, braiding_hom_snd]))
      inv := TypeCat.ofHom fun f ↦
        let fh : A.1 ⊗ Δ[n.unop.len] ⟶ B.1 := f.left.hom
        have hw : fh ≫ B.2.1 = fst A.1 Δ[n.unop.len] ≫ A.2.1 :=
          congrArg DoublyMarkedSSet.Hom.hom (Over.w f)
        have hfc : ∀ {e : (Δ[1] : SSet.{u}) ⟶ A.1 ⊗ Δ[n.unop.len]},
            e ≫ fst A.1 Δ[n.unop.len] ∈ A.2.2.1.1 → e ≫ fh ∈ B.2.2.1.1 :=
          fun h ↦ f.left.map_mem_cart h
        have hfcc : ∀ {e : (Δ[1] : SSet.{u}) ⟶ A.1 ⊗ Δ[n.unop.len]},
            e ≫ fst A.1 Δ[n.unop.len] ∈ A.2.2.2.1 → e ≫ fh ∈ B.2.2.2.1 :=
          fun h ↦ f.left.map_mem_cocart h
        ⟨(β_ Δ[n.unop.len] A.1).hom ≫ fh,
          by rw [Category.assoc, hw, braiding_hom_fst_assoc],
          fun e he ↦ by
            rw [← Category.assoc]
            exact hfc (by rwa [Category.assoc, braiding_hom_fst]),
          fun e he ↦ by
            rw [← Category.assoc]
            exact hfcc (by rwa [Category.assoc, braiding_hom_fst])⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (by
        let h1 : (Δ[n.unop.len] : SSet.{u}) ⊗ A.1 ⟶ B.1 := h.1
        change (β_ Δ[n.unop.len] A.1).hom ≫ (β_ A.1 Δ[n.unop.len]).hom ≫ h1 = h1
        rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp])
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun f ↦ DoublyMarkedOver.hom_ext (by
        let fh : A.1 ⊗ Δ[n.unop.len] ⟶ B.1 := f.left.hom
        change (β_ A.1 Δ[n.unop.len]).hom ≫ (β_ Δ[n.unop.len] A.1).hom ≫ fh = fh
        rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]) })
    (fun {m n} θ ↦ ConcreteCategory.hom_ext _ _ fun h ↦ DoublyMarkedOver.hom_ext (by
      let h1 : (Δ[m.unop.len] : SSet.{u}) ⊗ A.1 ⟶ B.1 := h.1
      change (β_ A.1 Δ[n.unop.len]).hom ≫ (stdSimplex.map θ.unop ▷ A.1) ≫ h1 =
        (A.1 ◁ stdSimplex.map θ.unop) ≫ (β_ A.1 Δ[m.unop.len]).hom ≫ h1
      rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right]))

private theorem preMap_comp_mapIso {S : SSet.{u}} {A B : DoublyMarked S} (α : A ⟶ B)
    (Z : DoublyMarked S) :
    preMap α Z ≫ (mapIso A Z).hom =
      (mapIso B Z).hom ≫ precomp ((toOver S).map α) ((toOver S).obj Z) :=
  NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ DoublyMarkedOver.hom_ext (by
    let h1 : (Δ[n.unop.len] : SSet.{u}) ⊗ B.1 ⟶ Z.1 := h.1
    change (β_ A.1 Δ[n.unop.len]).hom ≫ ((Δ[n.unop.len] : SSet.{u}) ◁ α.1) ≫ h1 =
      lift (𝟙 _) (snd _ _) ≫ ((fst A.1 _ ≫ α.1) ▷ _) ≫ (β_ B.1 Δ[n.unop.len]).hom ≫ h1
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1)

private theorem hasInv_preMap_iff {S : SSet.{u}} {A B : DoublyMarked S} (α : A ⟶ B)
    (Z : DoublyMarked S) (hZ : isBifibered Z) :
    HasSimplicialHomotopyInverse (preMap α Z) ↔
      HasSimplicialHomotopyInverse (precomp ((toOver S).map α) ((toOver S).obj Z)) := by
  have : ((toOver S).obj A ⟶[SSet.{u}] (toOver S).obj Z).KanComplex :=
    DoublyMarkedOver.kanComplex_mapping_of_isBifibered ((toOver S).obj A) hZ
  have : ((toOver S).obj B ⟶[SSet.{u}] (toOver S).obj Z).KanComplex :=
    DoublyMarkedOver.kanComplex_mapping_of_isBifibered ((toOver S).obj B) hZ
  have : (mapSpace A Z).KanComplex := kanComplex_of_iso (mapIso A Z)
  have : (mapSpace B Z).KanComplex := kanComplex_of_iso (mapIso B Z)
  exact hasSimplicialHomotopyInverse_iff_of_iso (mapIso B Z) (mapIso A Z) (preMap_comp_mapIso α Z)

private theorem hasInv_precomp_iff {S : SSet.{u}} {A B : DoublyMarked S} (α : A ⟶ B) :
    (∀ Z : DoublyMarkedOver S, DoublyMarkedOver.IsBifibered Z →
        HasSimplicialHomotopyInverse (precomp ((toOver S).map α) Z)) ↔
      (∀ Z : DoublyMarked S, isBifibered Z → HasSimplicialHomotopyInverse (preMap α Z)) := by
  constructor
  · intro h Z hZ
    exact (hasInv_preMap_iff α Z hZ).2 (h ((toOver S).obj Z) hZ)
  · intro h Z hZ
    have hZ' : isBifibered ((fromOver S).obj Z) := hZ
    have h1 := (hasInv_preMap_iff α ((fromOver S).obj Z) hZ').1 (h ((fromOver S).obj Z) hZ')
    have eZ : (toOver S).obj ((fromOver S).obj Z) ≅ Z := (eqv S).counitIso.app Z
    let eA : ((toOver S).obj A ⟶[SSet.{u}] (toOver S).obj ((fromOver S).obj Z)) ≅
        ((toOver S).obj A ⟶[SSet.{u}] Z) :=
      { hom := eHomWhiskerLeft SSet.{u} ((toOver S).obj A) eZ.hom
        inv := eHomWhiskerLeft SSet.{u} ((toOver S).obj A) eZ.inv
        hom_inv_id := by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id]
        inv_hom_id := by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id] }
    let eB : ((toOver S).obj B ⟶[SSet.{u}] (toOver S).obj ((fromOver S).obj Z)) ≅
        ((toOver S).obj B ⟶[SSet.{u}] Z) :=
      { hom := eHomWhiskerLeft SSet.{u} ((toOver S).obj B) eZ.hom
        inv := eHomWhiskerLeft SSet.{u} ((toOver S).obj B) eZ.inv
        hom_inv_id := by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id]
        inv_hom_id := by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id] }
    have : ((toOver S).obj A ⟶[SSet.{u}] (toOver S).obj ((fromOver S).obj Z)).KanComplex :=
      DoublyMarkedOver.kanComplex_mapping_of_isBifibered ((toOver S).obj A) hZ'
    have : ((toOver S).obj B ⟶[SSet.{u}] (toOver S).obj ((fromOver S).obj Z)).KanComplex :=
      DoublyMarkedOver.kanComplex_mapping_of_isBifibered ((toOver S).obj B) hZ'
    have : ((toOver S).obj A ⟶[SSet.{u}] Z).KanComplex :=
      DoublyMarkedOver.kanComplex_mapping_of_isBifibered ((toOver S).obj A) hZ
    have : ((toOver S).obj B ⟶[SSet.{u}] Z).KanComplex :=
      DoublyMarkedOver.kanComplex_mapping_of_isBifibered ((toOver S).obj B) hZ
    exact (hasSimplicialHomotopyInverse_iff_of_iso eB eA
      (((eHomFunctor SSet.{u} (DoublyMarkedOver S)).map ((toOver S).map α).op).naturality
        eZ.hom).symm).1 h1

private theorem exists_transported (S : SSet.{u})
    (M₀ : ModelCategory (DoublyMarkedOver S))
    (hComb₀ : letI := M₀; IsCombinatorialModelCategory.{u} (DoublyMarkedOver S))
    (hLeft₀ : letI := M₀; IsLeftProper (DoublyMarkedOver S))
    (hC₀ : letI := M₀; ∀ ⦃A B : DoublyMarkedOver S⦄ (α : A ⟶ B),
      Cofibration α ↔ Mono α.left.hom)
    (hW₀ : letI := M₀; ∀ ⦃A B : DoublyMarkedOver S⦄ (α : A ⟶ B),
      WeakEquivalence α ↔
        ∀ Z : DoublyMarkedOver S, DoublyMarkedOver.IsBifibered Z →
          HasSimplicialHomotopyInverse (precomp α Z)) :
    let isC {A B : DoublyMarked S} (α : A ⟶ B) : Prop := Mono α.1
    let isW {A B : DoublyMarked S} (α : A ⟶ B) : Prop :=
      ∀ Z : DoublyMarked S, isBifibered Z → HasSimplicialHomotopyInverse (preMap α Z)
    ∃ M : ModelCategory (DoublyMarked S),
      (letI := M;
        IsCombinatorialModelCategory.{u} (DoublyMarked S) ∧
        IsLeftProper (DoublyMarked S) ∧
        (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), Cofibration α ↔ isC α) ∧
        (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), WeakEquivalence α ↔ isW α) ∧
        (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), Fibration α ↔
          ∀ ⦃X Y : DoublyMarked S⦄ (β : X ⟶ Y), isC β → isW β → HasLiftingProperty β α)) ∧
      ∀ M' : ModelCategory (DoublyMarked S),
        (letI := M';
          (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), Cofibration α ↔ isC α) ∧
          (∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B), WeakEquivalence α ↔ isW α)) →
        M' = M := by
  intro isC isW
  let : ModelCategory (DoublyMarkedOver S) := M₀
  let : CategoryWithCofibrations (DoublyMarked S) :=
    ⟨(cofibrations (DoublyMarkedOver S)).inverseImage (eqv S).functor⟩
  let : CategoryWithFibrations (DoublyMarked S) :=
    ⟨(fibrations (DoublyMarkedOver S)).inverseImage (eqv S).functor⟩
  let : CategoryWithWeakEquivalences (DoublyMarked S) :=
    ⟨(weakEquivalences (DoublyMarkedOver S)).inverseImage (eqv S).functor⟩
  let M : ModelCategory (DoublyMarked S) := ModelCategory.transport (eqv S) rfl rfl rfl
  have hComb : let := M; IsCombinatorialModelCategory.{u} (DoublyMarked S) := by
    let := M
    have := hComb₀.isLocallyPresentable
    have : IsLocallyPresentable.{u} (DoublyMarked S) := (eqv S).symm.isLocallyPresentable
    obtain ⟨I, J, _, _, -, -, hI, hJ⟩ := hComb₀.exists_generators
    obtain ⟨I', _, hI'⟩ := HigherAlgebra.exists_rlp_eq_inverseImage.{u} (eqv S).symm.toAdjunction I
    obtain ⟨J', _, hJ'⟩ := HigherAlgebra.exists_rlp_eq_inverseImage.{u} (eqv S).symm.toAdjunction J
    exact IsCombinatorialModelCategory.of_rlp (hI'.trans (by rw [hI]; rfl))
      (hJ'.trans (by rw [hJ]; rfl))
  have hLeft : let := M; IsLeftProper (DoublyMarked S) := by
    let := M
    have := (eqv S).toAdjunction.isLeftAdjoint
    rw [isLeftProper_iff]
    intro A B C D f g h k sq hf hg
    have hf' : Cofibration ((eqv S).functor.map f) := (cofibration_iff _).2 hf.mem
    have hg' : WeakEquivalence ((eqv S).functor.map g) := (weakEquivalence_iff _).2 hg.mem
    have hh' : WeakEquivalence ((eqv S).functor.map h) :=
      (isLeftProper_iff (DoublyMarkedOver S)).1 hLeft₀ (sq.map (eqv S).functor) hf' hg'
    exact (weakEquivalence_iff h).2 hh'.mem
  have hC : ∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B),
      (let := M; Cofibration α) ↔ isC α := fun A B α ↦ by
    let := M
    rw [cofibration_iff]
    change (cofibrations (DoublyMarkedOver S)) ((toOver S).map α) ↔ _
    exact (cofibration_iff ((toOver S).map α)).symm.trans (hC₀ ((toOver S).map α))
  have hW : ∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B),
      (let := M; WeakEquivalence α) ↔ isW α := fun A B α ↦ by
    let := M
    rw [weakEquivalence_iff]
    change (weakEquivalences (DoublyMarkedOver S)) ((toOver S).map α) ↔ _
    rw [← weakEquivalence_iff, hW₀]
    exact hasInv_precomp_iff α
  have hF : ∀ ⦃A B : DoublyMarked S⦄ (α : A ⟶ B),
      (let := M; Fibration α) ↔
        ∀ ⦃X Y : DoublyMarked S⦄ (β : X ⟶ Y), isC β → isW β → HasLiftingProperty β α := by
    intro A B α
    let := M
    rw [fibration_iff, ← trivialCofibrations_rlp]
    constructor
    · intro h X Y β hCβ hWβ
      exact h β ((mem_trivialCofibrations_iff β).2 ⟨(hC β).2 hCβ, (hW β).2 hWβ⟩)
    · intro h X Y β hβ
      rw [mem_trivialCofibrations_iff] at hβ
      exact h β ((hC β).1 hβ.1) ((hW β).1 hβ.2)
  refine ⟨M, ⟨hComb, hLeft, hC, hW, hF⟩, fun M' ⟨hC', hW'⟩ ↦ ?_⟩
  have hC_eq : @cofibrations (DoublyMarked S) _ M'.categoryWithCofibrations =
      @cofibrations (DoublyMarked S) _ M.categoryWithCofibrations :=
    MorphismProperty.ext _ _ fun _ _ α ↦
      (@cofibration_iff _ _ _ _ α M'.categoryWithCofibrations).symm.trans
        ((hC' α).trans ((hC α).symm.trans (@cofibration_iff _ _ _ _ α M.categoryWithCofibrations)))
  have hW_eq : @weakEquivalences (DoublyMarked S) _ M'.categoryWithWeakEquivalences =
      @weakEquivalences (DoublyMarked S) _ M.categoryWithWeakEquivalences :=
    MorphismProperty.ext _ _ fun _ _ α ↦
      (@weakEquivalence_iff _ _ _ _ α M'.categoryWithWeakEquivalences).symm.trans
        ((hW' α).trans ((hW α).symm.trans
          (@weakEquivalence_iff _ _ _ _ α M.categoryWithWeakEquivalences)))
  exact modelCategory_eq_of_cofibrations_weakEquivalences hC_eq hW_eq

end BiCartesianTransport

public section

/-- Higher Algebra, Theorem 4.7.4.10. Transport the biCartesian model structure from
`DoublyMarkedOver S` along the canonical equivalence to the explicit sigma-type category of doubly
marked simplicial sets over `S`. -/
theorem biCartesianModelStructure : HASpec.biCartesianModelStructure.{u} := fun S ↦ by
  obtain ⟨M₀, hComb₀, hLeft₀, -, hC₀, hW₀, -, -⟩ := DoublyMarkedOver.exists_modelCategory S
  exact BiCartesianTransport.exists_transported S M₀ hComb₀ hLeft₀ hC₀ hW₀

end

end HABook
