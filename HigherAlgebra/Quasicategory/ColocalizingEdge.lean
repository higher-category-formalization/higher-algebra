module

public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-!
# Colocalizing edges

Let `X` be a quasicategory and `P` a property of its objects. An edge `e : d ⟶ x` is colocalizing
for `P` if composition with `e` is a homotopy equivalence `Map(z, d) ⟶ Map(z, x)` for every object
`z` with `P`. If `d` has `P`, then `e` exhibits `d` as the best approximation of `x` by an object
with `P`.

The class of these edges depends only on the classes of edges in the homotopy category, it contains
the invertible edges, and it has a cancellation property. Composition with a colocalizing edge is
bijective on morphisms in the homotopy category. Hence the source is unique up to equivalence.

The inclusion of the full subcategory on `P` has a right adjoint if every object is the target of a
colocalizing edge whose source has `P`. The counit of such an adjunction consists of colocalizing
edges.

The pinned libraries state the universal property of an adjunction for units, that is, for edges
`x ⟶ g y` and precomposition. This file gives the form for counits of full subcategories in terms of
postcomposition. The two forms are compared through the opposite quasicategories.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory (IsQuasicategoryLeftAdjoint fullSubcategory mem_fullSubcategory_obj_zero
  opEdge)
open HigherToposTheory.CohomologyProductFunctoriality (sharedRightMappingComponentsEquiv
  sharedRightMappingComponentsEquiv_postcompose)
open HigherToposTheory.SimplicialMap
  (isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  exists_edge_of_homotopyCategory_hom isIso_toKanHomotopyCategory_map_iff_of_kan rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}

/-- An edge `e : d ⟶ x` is colocalizing for `P` if composition with `e` is a homotopy equivalence
`Map(z, d) ⟶ Map(z, x)` for every object `z` with the property `P`. -/
@[expose] def IsColocalizing (P : ObjectProperty X.HomotopyCategory) {d x : X _⦋0⦌}
    (e : Edge d x) : Prop :=
  ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
    HasSimplicialHomotopyInverse (rightMappingSpacePostcompose z e)

local instance (x y : X _⦋0⦌) : (rightMappingSpace x y).KanComplex :=
  LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y

/-! ### Closure properties -/

/-- The definition of a colocalizing edge in terms of the homotopy category of Kan complexes. -/
theorem isColocalizing_iff {d x : X _⦋0⦌} {e : Edge d x} :
    IsColocalizing P e ↔ ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z e)) :=
  forall₂_congr fun _ _ ↦ (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm

private theorem map_postcompose_comp (z : X _⦋0⦌) {a b c : X _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (w : homMk f ≫ homMk g = homMk h) :
    toKanHomotopyCategory.map (rightMappingSpacePostcompose z f) ≫
      toKanHomotopyCategory.map (rightMappingSpacePostcompose z g) =
        toKanHomotopyCategory.map (rightMappingSpacePostcompose z h) :=
  HigherToposTheory.rightMappingSpacePostcompose_comp_in_homotopyCategory z
    (nonempty_compStruct_iff.2 w).some

/-- If `g` is colocalizing, then `f` is colocalizing if and only if the composite of `f` and `g`
is. -/
theorem IsColocalizing.comp_iff {a b c : X _⦋0⦌} {f : Edge a b} {g : Edge b c} {h : Edge a c}
    (hg : IsColocalizing P g) (w : homMk f ≫ homMk g = homMk h) :
    IsColocalizing P f ↔ IsColocalizing P h := by
  rw [isColocalizing_iff] at hg
  rw [isColocalizing_iff, isColocalizing_iff]
  refine forall₂_congr fun z hz ↦ ?_
  have := hg z hz
  rw [← map_postcompose_comp z w]
  exact (isIso_comp_right_iff _ _).symm

/-- Invertible edges are colocalizing. -/
theorem isColocalizing_of_isIso_homMk {a b : X _⦋0⦌} (f : Edge a b) [IsIso (homMk f)] :
    IsColocalizing P f := by
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct f).1 ‹_›
  exact fun z _ ↦ ⟨_, nonempty_homotopy_postcompose_inv z I.homInvId,
    nonempty_homotopy_postcompose_inv z I.invHomId⟩

/-- Composition with a colocalizing edge is bijective on morphisms of the homotopy category that
start at an object with the property. -/
theorem IsColocalizing.bijective_comp_homMk {d x : X _⦋0⦌} {e : Edge d x} (h : IsColocalizing P e)
    {z : X _⦋0⦌} (hz : P (HomotopyCategory.mk z)) :
    Function.Bijective fun g : HomotopyCategory.mk z ⟶ HomotopyCategory.mk d ↦ g ≫ homMk e := by
  have h₁ : Function.Bijective (mapπ₀ (rightMappingSpacePostcompose z e)) :=
    HigherToposTheory.bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory _
      (isColocalizing_iff.1 h z hz)
  have h₂ : (fun g : HomotopyCategory.mk z ⟶ HomotopyCategory.mk d ↦ g ≫ homMk e) ∘
      sharedRightMappingComponentsEquiv z d =
        sharedRightMappingComponentsEquiv z x ∘ mapπ₀ (rightMappingSpacePostcompose z e) :=
    funext fun c ↦ (sharedRightMappingComponentsEquiv_postcompose z e c).symm
  rw [← Function.Bijective.of_comp_iff _ (sharedRightMappingComponentsEquiv z d).bijective, h₂]
  exact (sharedRightMappingComponentsEquiv z x).bijective.comp h₁

/-- Two colocalizing edges with the same target whose sources have the property differ by an
isomorphism of the homotopy category. -/
theorem IsColocalizing.exists_isIso {d d' x : X _⦋0⦌} {e : Edge d x} {e' : Edge d' x}
    (h : IsColocalizing P e) (h' : IsColocalizing P e') (hd : P (HomotopyCategory.mk d))
    (hd' : P (HomotopyCategory.mk d')) :
    ∃ g : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d', IsIso g ∧ g ≫ homMk e' = homMk e := by
  obtain ⟨g, hg⟩ := (h'.bijective_comp_homMk hd).2 (homMk e)
  obtain ⟨k, hk⟩ := (h.bijective_comp_homMk hd').2 (homMk e')
  dsimp only at hg hk
  refine ⟨g, ⟨k, (h.bijective_comp_homMk hd).1 ?_, (h'.bijective_comp_homMk hd').1 ?_⟩, hg⟩
  · simp only [Category.assoc, hk, hg, Category.id_comp]
  · simp only [Category.assoc, hk, hg, Category.id_comp]

/-! ### Comparison with the opposite quasicategory -/

/-- Isomorphisms of simplicial sets are fully faithful. -/
theorem isFullyFaithful_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    HigherToposTheory.SimplicialMap.IsFullyFaithful f :=
  ((HigherToposTheory.SimplicialMap.isGeometricEquivalence_iff f).1
    (HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

private theorem isIso_map_rightMappingSpaceMap {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {f : A ⟶ B} (h : HigherToposTheory.SimplicialMap.IsFullyFaithful f)
    (x y : A _⦋0⦌) : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap f x y)) :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 h x y)

/-- A fully faithful functor preserves and detects the property that postcomposition with an edge is
an equivalence on the maps out of a given object. -/
theorem isIso_map_postcompose_iff {Y : SSet.{u}} [Y.Quasicategory] {f : X ⟶ Y}
    (h : HigherToposTheory.SimplicialMap.IsFullyFaithful f) (z : X _⦋0⦌) {d x : X _⦋0⦌}
    (e : Edge d x) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z e)) ↔
      IsIso (toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (f.app (op ⦋0⦌) z) (e.map f))) := by
  have := isIso_map_rightMappingSpaceMap h z d
  have := isIso_map_rightMappingSpaceMap h z x
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (rightMappingSpaceMap f z x)),
    ← HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory f z e,
    isIso_comp_left_iff]

/-- Postcomposition with an edge is an equivalence if and only if postcomposition with its double
reversal in the double opposite is one. -/
theorem isIso_map_postcompose_opEdge_iff [X.op.Quasicategory] [X.op.op.Quasicategory]
    (z : X _⦋0⦌) {d x : X _⦋0⦌} (e : Edge d x) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm (opObjEquiv.symm z)) (opEdge (opEdge e)))) ↔
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z e)) :=
  isIso_map_postcompose_iff (X := X.op.op) (Y := X)
    (isFullyFaithful_of_isIso (opFunctorCompOpFunctorIso.{u}.app X).hom)
    (opObjEquiv.symm (opObjEquiv.symm z)) (opEdge (opEdge e))

/-- An edge whose source has the property is colocalizing if and only if its reversal is a pointwise
unit for the opposite of the inclusion of the full subcategory. -/
private theorem isPointwiseUnit_opEdge_iff [X.op.Quasicategory]
    {d : (fullSubcategory X P : SSet.{u}) _⦋0⦌} {x : X _⦋0⦌} (e : Edge d.val x) :
    HigherToposTheory.IsPointwiseUnit (opFunctor.map (fullSubcategory X P).ι)
      (y := opObjEquiv.symm d) (opEdge e) ↔ IsColocalizing P e := by
  have : X.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (fullSubcategory X P : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (fullSubcategory X P : SSet.{u}).op.op.Quasicategory :=
    HigherToposTheory.quasicategory_op
  have hι := HigherToposTheory.SimplicialMap.isFullyFaithful_op
    (HigherToposTheory.SimplicialMap.isFullyFaithful_op
      (HigherToposTheory.isFullyFaithful_fullSubcategory_ι P))
  have key (z : (fullSubcategory X P : SSet.{u}) _⦋0⦌) : IsIso (toKanHomotopyCategory.map
      (HigherToposTheory.pointwiseUnitComparison (opFunctor.map (fullSubcategory X P).ι)
        (y := opObjEquiv.symm d) (opEdge e) (opObjEquiv.symm z))) ↔
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z.val e)) := by
    have := isIso_map_rightMappingSpaceMap hι (opObjEquiv.symm (opObjEquiv.symm z))
      (opObjEquiv.symm (opObjEquiv.symm d))
    refine Iff.trans ?_ (isIso_map_postcompose_opEdge_iff z.val e)
    let i := opFunctor.map (opFunctor.map (fullSubcategory X P).ι)
    exact (iff_of_eq (congrArg IsIso (toKanHomotopyCategory.map_comp
      (rightMappingSpaceMap i (opObjEquiv.symm (opObjEquiv.symm z))
        (opObjEquiv.symm (opObjEquiv.symm d)))
      (rightMappingSpacePostcompose (opObjEquiv.symm (opObjEquiv.symm z.val))
        (opEdge (opEdge e)))))).trans (isIso_comp_left_iff _ _)
  rw [isColocalizing_iff]
  refine ⟨fun h z hz ↦ (key ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hz⟩).1 (h _), fun h z ↦ ?_⟩
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  exact (key z).2 (h z.val (prop_fullSubcategory z))

/-! ### Right adjoints of the inclusion of a full subcategory -/

private theorem exists_isColocalizing {R : X ⟶ (fullSubcategory X P : SSet.{u})}
    (h : IsQuasicategoryLeftAdjoint (fullSubcategory X P).ι R) (x : X _⦋0⦌) :
    ∃ e : Edge (R.app (op ⦋0⦌) x).val x, IsColocalizing P e := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (fullSubcategory X P : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨θ, hθ⟩ :=
    (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  let G : Edge (X := X.op) (opObjEquiv.symm x) (opObjEquiv.symm (R.app (op ⦋0⦌) x).val) :=
    θ.component (opObjEquiv.symm x)
  let e : Edge (R.app (op ⦋0⦌) x).val x := Edge.mk (opObjEquiv G.edge)
    (by simp [δ_opObjEquiv, G.tgt_eq]) (by simp [δ_opObjEquiv, G.src_eq])
  have he : opEdge e = G := Edge.ext (Equiv.symm_apply_apply _ _)
  exact ⟨e, (isPointwiseUnit_opEdge_iff (d := R.app (op ⦋0⦌) x) e).1
    ((congrArg (HigherToposTheory.IsPointwiseUnit (opFunctor.map (fullSubcategory X P).ι)
      (y := opObjEquiv.symm (R.app (op ⦋0⦌) x))) he).mpr
        (θ.isPointwiseUnit_component hθ (opObjEquiv.symm x)))⟩

/-- Let `c` and `e` be morphisms with the same source and target that factor through each other by
morphisms in the image of `F`. If cancellation holds for `c` and `e`, then the factors are
isomorphisms. -/
private theorem isIso_map_of_factorization {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a : C} {x : D} {c e : F.obj a ⟶ x}
    (he : Function.Injective fun g : F.obj a ⟶ F.obj a ↦ g ≫ e)
    (hc : Function.Injective fun g : a ⟶ a ↦ F.map g ≫ c) {u k : a ⟶ a} (hu : F.map u ≫ e = c)
    (hk : F.map k ≫ c = e) : IsIso (F.map u) := by
  have huk : u ≫ k = 𝟙 a := hc (by simp [hk, hu])
  exact ⟨F.map k, by rw [← F.map_comp, huk, F.map_id], he (by simp [hk, hu])⟩

/-- If the inclusion of the full subcategory on `P` has a right adjoint `R`, then there is a natural
transformation from `R`, as a functor to `X`, to the identity whose components are colocalizing
edges. -/
theorem exists_homotopy_isColocalizing {R : X ⟶ (fullSubcategory X P : SSet.{u})}
    (h : IsQuasicategoryLeftAdjoint (fullSubcategory X P).ι R) :
    ∃ ε : SSet.Homotopy (R ≫ (fullSubcategory X P).ι) (𝟙 X),
      ∀ x, IsColocalizing P (homEdge ε x) := by
  obtain ⟨η, hη⟩ :=
    (HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h
  obtain ⟨ε, -, hε⟩ := HigherToposTheory.SliceClassification.exists_counit η hη
  refine ⟨ε, fun x ↦ ?_⟩
  -- The component at `x` and a colocalizing edge `e` factor through each other.
  obtain ⟨e, he⟩ := exists_isColocalizing h x
  have he' := he.bijective_comp_homMk (prop_fullSubcategory (R.app (op ⦋0⦌) x))
  obtain ⟨g, hg⟩ := he'.2 (homMk (homEdge ε x))
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  obtain ⟨k, hk⟩ := (hε (R.app (op ⦋0⦌) x) x).2 (homMk e)
  obtain ⟨u, rfl⟩ := exists_fullSubcategory_edge (P := P) (x := R.app (op ⦋0⦌) x)
    (y := R.app (op ⦋0⦌) x) g
  have : IsIso (homMk (u.map (fullSubcategory X P).ι)) :=
    isIso_map_of_factorization (mapHomotopyCategory (fullSubcategory X P).ι)
      (a := HomotopyCategory.mk (R.app (op ⦋0⦌) x)) he'.1 (hε (R.app (op ⦋0⦌) x) x).1
      (u := homMk u) (k := k) hg hk
  exact (he.comp_iff hg).1 (isColocalizing_of_isIso_homMk (u.map (fullSubcategory X P).ι))

/-- If every object of `X` is the target of a colocalizing edge whose source has the property `P`,
then the inclusion of the full subcategory on `P` has a right adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint_fullSubcategory_ι
    (h : ∀ x : X _⦋0⦌, ∃ (d : X _⦋0⦌) (e : Edge d x), P (HomotopyCategory.mk d) ∧
      IsColocalizing P e) :
    ∃ R, IsQuasicategoryLeftAdjoint (fullSubcategory X P).ι R := by
  have : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : (fullSubcategory X P : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨G, hG⟩ := HigherToposTheory.exists_leftAdjoint_of_forall_exists_isPointwiseUnit
    (opFunctor.map (fullSubcategory X P).ι) fun x ↦ by
      obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
      obtain ⟨d, e, hd, he⟩ := h x
      have hd' := (mem_fullSubcategory_obj_zero P _).2 hd
      exact ⟨opObjEquiv.symm ⟨d, hd'⟩, opEdge e,
        (isPointwiseUnit_opEdge_iff (d := ⟨d, hd'⟩) e).2 he⟩
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  obtain ⟨R, rfl⟩ := opFunctor.map_surjective G
  exact ⟨R, HigherToposTheory.isQuasicategoryLeftAdjoint_of_op hG⟩

/-- Let `α` be a natural transformation from `L`, as a functor to `X`, to the identity whose
components are colocalizing edges. Then `L` inverts the components of `α`, and the components of
`α` at the values of `L` are invertible. -/
theorem isIso_homMk_homEdge_of_isColocalizing {L : X ⟶ (fullSubcategory X P : SSet.{u})}
    (α : SSet.Homotopy (L ≫ (fullSubcategory X P).ι) (𝟙 X))
    (hα : ∀ x, IsColocalizing P (homEdge α x)) (x : X _⦋0⦌) :
    IsIso (homMk ((homEdge α x).map (L ≫ (fullSubcategory X P).ι))) ∧
      IsIso (homMk (homEdge α ((L ≫ (fullSubcategory X P).ι).app (op ⦋0⦌) x))) := by
  let l := L ≫ (fullSubcategory X P).ι
  have hl (y : X _⦋0⦌) : P (HomotopyCategory.mk (l.app (op ⦋0⦌) y)) :=
    prop_fullSubcategory (L.app _ y)
  have h₁ : IsIso (homMk (homEdge α (l.app (op ⦋0⦌) x))) := by
    have : IsIso (homMk (Edge.id (l.app (op ⦋0⦌) x))) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    obtain ⟨g, hg, hg'⟩ := (hα (l.app (op ⦋0⦌) x)).exists_isIso
      (isColocalizing_of_isIso_homMk (P := P) (Edge.id (l.app (op ⦋0⦌) x))) (hl _) (hl x)
    rw [HomotopyCategory.homMk_id] at hg'
    exact ((Category.comp_id g).symm.trans hg') ▸ hg
  have h₂ := homEdge_naturality α (homEdge α x)
  exact ⟨((hα x).bijective_comp_homMk (hl _)).1 h₂ ▸ h₁, h₁⟩

end HigherAlgebra.Quasicategory
