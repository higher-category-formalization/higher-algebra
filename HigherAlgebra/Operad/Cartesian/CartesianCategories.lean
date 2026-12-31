module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.UnderlyingCategoryFunctor
public import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherAlgebra.Operad.BifibrantPreoperads
import HigherAlgebra.Operad.Cartesian.FiniteProducts
import HigherAlgebra.Operad.Cartesian.ProductOperad
import HigherAlgebra.Operad.Cartesian.ProductOperadCartesian
import HigherAlgebra.Operad.Cartesian.SubsetDiagramObjects
import HigherAlgebra.Operad.Cartesian.SymmetricMonoidalFunctors
import HigherAlgebra.Operad.Cartesian.SymmetricMonoidalRestriction
import HigherAlgebra.Quasicategory.CocartesianFunctors
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.SimplicialSubcategoryEquivalence
import HigherAlgebra.Quasicategory.SpannedCores
import HigherAlgebra.SimplicialSet.InternalHomLift
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
import HigherToposTheory.Chapter6.LTopCoherentNerve

/-!
# Cartesian symmetric monoidal ∞-categories and ∞-categories with finite products

The functor `SmallInfinityOperad.underlyingFunctor` sends an ∞-operad to its fiber over `⟨1⟩`. We
show that it gives an equivalence from the ∞-category of Cartesian symmetric monoidal ∞-categories
and symmetric monoidal functors to the ∞-category of ∞-categories with finite products and functors
that preserve finite products (`SmallInfinityOperad.exists_categoricalEquivalences_isCartesian`).

On mapping spaces we use that restriction to the fibers over `⟨1⟩` is an equivalence of
∞-categories of functors, and pass to the largest Kan complexes. Every ∞-category `C` with finite
products is equivalent to the fiber of the symmetric monoidal ∞-category of objects with product
values in `C`, so the functor is essentially surjective.
-/

public section

open CategoryTheory EnrichedCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AdmitsFiniteProducts AreHomotopic IsCocartesianEdge IsCocartesianFibration
  PreservesFiniteProductDiagrams catInfinity catInfinitySimplicial fullSubcategory
  nerveSubcategory overMappingSpace simplicialGeometricWeakEquivalences simplicialNerveFunctor
  simplicialULiftExpComparison vertexSpannedSubcomplex)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.SmallInfinityOperad

/-- A small ∞-operad is a Cartesian symmetric monoidal ∞-category. -/
@[expose] def IsCartesian (P : simplicialCategory.{u}) : Prop :=
  IsCocartesianFibration P.1.2 ∧ IsCartesianMonoidal P.1.2

/-- The map of ∞-operads given by a vertex of a mapping space preserves coCartesian edges. -/
@[expose] def PreservesCocartesianEdges (P Q : simplicialCategory.{u})
    (v : (P ⟶[SSet.{u + 1}] Q) _⦋0⦌) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ P.1.1, IsCocartesianEdge P.1.2 e →
    IsCocartesianEdge Q.1.2 (e ≫ (functionSpaceVertexEquiv P.1.1 Q.1.1).symm
      ((homInclusion (preoperad P) (preoperad Q)).app (op ⦋0⦌) v.down))

/-- The functor given by a vertex of a mapping space preserves finite products. -/
@[expose] def PreservesFiniteProducts (C D : catInfinitySimplicial.{u})
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) : Prop :=
  PreservesFiniteProductDiagrams (catInfinity.homVertexEquiv C D v)

/-- The functor given by a vertex of a mapping space of ∞-categories is given by the corresponding
vertex of the largest Kan complex in the ∞-category of functors. -/
private theorem homVertexEquiv_eq {C D : HigherToposTheory.SmallQuasicategory.{u}}
    (x : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv C D x = (functionSpaceVertexEquiv C.1 D.1).symm
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x).down.1 := by
  have := HigherToposTheory.isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  let φ := simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  have h : ULift.up (functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x)) =
      (SSet.uliftFunctor.{u + 1, u}.map (equivalenceCore _).ι).app (op ⦋0⦌)
        ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x) := by
    apply (mono_iff_injective (φ.app (op ⦋0⦌))).1 inferInstance
    refine (HigherToposTheory.simplicialULiftExpComparison_vertex _).trans ?_
    refine (catInfinity.homInclusion_app_vertex x).symm.trans ?_
    exact (ConcreteCategory.congr_hom (C := Type (u + 1)) (NatTrans.congr_app
      (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D) (op ⦋0⦌)) x).symm
  exact (Equiv.eq_symm_apply _).2 (congrArg ULift.down h)

/-- The part of the mapping space of two Cartesian symmetric monoidal ∞-categories that consists of
the symmetric monoidal functors is equivalent to the part of the mapping space of the underlying
∞-categories that consists of the functors that preserve finite products. -/
private theorem exists_weakEquivalence_restrict (P Q : simplicialCategory.{u})
    (hP : IsCartesian P) (hQ : IsCartesian Q) :
    ∃ f : (vertexSpannedSubcomplex (PreservesCocartesianEdges P Q) : SSet.{u + 1}) ⟶
        (vertexSpannedSubcomplex (PreservesFiniteProducts (underlying P) (underlying Q)) :
          SSet.{u + 1}),
      f ≫ (vertexSpannedSubcomplex _).ι = (vertexSpannedSubcomplex _).ι ≫ underlyingMap P Q ∧
        simplicialGeometricWeakEquivalences f := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have : P.1.1.Quasicategory := P.2.choose
  have : Q.1.1.Quasicategory := Q.2.choose
  let p := P.1.2
  let q := Q.1.2
  obtain ⟨θ, hθ⟩ := exists_hom_naturalPreoperad_iso p (isInfinityOperad Q)
  obtain ⟨ψ, hψ, hψe⟩ := hP.2.exists_categoricalEquivalences_restrict hP.1 (isInfinityOperad P)
    hQ.2 hQ.1 (isInfinityOperad Q)
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2
    inferInstance
  have : (overMappingSpace (Over.mk p) (Over.mk q)).Quasicategory :=
    have : InnerFibration (Over.mk q).hom := this
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have : (underlying Q).1.Quasicategory := (underlying Q).2
  have : ((ihom (underlying P).1).obj (underlying Q).1).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  let h : (P ⟶[SSet.{u + 1}] Q) ⟶ L.obj (overMappingSpace (Over.mk p) (Over.mk q)) :=
    L.map (θ.hom ≫ (equivalenceCore _).ι ≫ (mapsOverSubcomplex p q (IsOperadMap p q)).ι)
  let h' : ((underlying P : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] underlying Q) ⟶
      L.obj ((ihom (underlying P).1).obj (underlying Q).1) :=
    (catInfinity.homIsoULiftEquivalenceCore (underlying P) (underlying Q)).hom ≫
      L.map (equivalenceCore _).ι
  have : Mono h := mono_uliftFunctor_map _
  have := mono_uliftFunctor_map.{u, u + 1}
    (equivalenceCore ((ihom (underlying P).1).obj (underlying Q).1)).ι
  have : Mono h' := mono_comp _ _
  let i : (underlying Q).1 ⟶ Q.1.1 := nerveFiberι q (.obj 1)
  have : Mono i := inferInstanceAs (Mono (fiberι vertexOne (preoperad Q)))
  have := mono_uliftFunctor_map.{u, u + 1} i
  have := HigherToposTheory.isIso_simplicialULiftExpComparison.{u, u + 1}
    (underlying P).1 (underlying Q).1
  let j : L.obj ((ihom (underlying P).1).obj (underlying Q).1) ⟶
      (ihom (L.obj (underlying P).1)).obj (L.obj Q.1.1) :=
    simplicialULiftExpComparison.{u, u + 1} _ _ ≫ (ihom _).map (L.map i)
  have hj : Mono j := mono_comp _ _
  refine exists_weakEquivalence_vertexSpannedSubcomplex h h' _ _ ?_ ?_ ?_ ?_ _ ?_ _ ?_ ψ hψe _
    (L.map (pullback.fst _ (functionSpaceDiagramPoint p)) ≫
      simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
        (pre (L.map (nerveFiberι p (.obj 1)))).app (L.obj Q.1.1))
    j hj ?_ ?_
  · exact fun n x ↦ (mem_equivalenceCore_fullSubcategory_iff _ _).1 (θ.hom.app n x.down).2
  · intro n s hs hs'
    have h₁ : s ∈ (mapsOverSubcomplex p q (IsOperadMap p q)).obj n := by
      refine (HigherToposTheory.mem_fullSubcategory_obj _ _).2 fun i ↦ ?_
      exact ((HigherToposTheory.mem_fullSubcategory_obj _ _).1 hs' i).1
    let t : (equivalenceCore (mapsOverSubcomplex p q (IsOperadMap p q)) : SSet.{u}).obj n :=
      ⟨⟨s, h₁⟩, (mem_equivalenceCore_fullSubcategory_iff _ _).2 hs⟩
    refine ⟨ULift.up (θ.inv.app n t), congrArg ULift.up ?_⟩
    have h₂ := ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app θ.inv_hom_id n) t
    exact congrArg (fun z ↦ z.1.1) h₂
  · exact fun n x ↦ ((catInfinity.homIsoULiftEquivalenceCore _ _).hom.app n x).down.2
  · intro n s hs _
    let e := catInfinity.homIsoULiftEquivalenceCore (underlying P) (underlying Q)
    refine ⟨e.inv.app n (ULift.up ⟨s, hs⟩), ?_⟩
    have h₂ : (e.inv ≫ e.hom).app n (ULift.up ⟨s, hs⟩) = ULift.up ⟨s, hs⟩ := by
      rw [e.inv_hom_id]
      rfl
    exact congrArg (fun z ↦ ULift.up z.down.1) h₂
  · intro x
    have h₁ : (HigherToposTheory.overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
        (h.app (op ⦋0⦌) x).down).left = (functionSpaceVertexEquiv P.1.1 Q.1.1).symm
          ((homInclusion (preoperad P) (preoperad Q)).app (op ⦋0⦌) x.down) :=
      (overMappingSpaceVertexEquiv_left _).trans (congrArg (functionSpaceVertexEquiv _ _).symm
        (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hθ (op ⦋0⦌)) x.down))
    have h₂ : IsOperadMap p q (HigherToposTheory.overMappingSpaceVertexEquiv (Over.mk p)
        (Over.mk q) (h.app (op ⦋0⦌) x).down).left :=
      (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 (θ.hom.app (op ⦋0⦌) x.down).1.2
    refine Iff.trans (iff_of_eq (congrArg (fun F : P.1.1 ⟶ Q.1.1 ↦
      ∀ e : (Δ[1] : SSet.{u}) ⟶ P.1.1, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F))
        h₁.symm)) ?_
    exact ⟨fun H ↦ ⟨h₂, H⟩, fun H ↦ H.2⟩
  · intro x
    exact iff_of_eq (congrArg PreservesFiniteProductDiagrams (homVertexEquiv_eq x))
  · have h₁ : h' ≫ j = catInfinity.homInclusion (underlying P) (underlying Q) ≫
        (ihom _).map (L.map i) := by
      rw [← catInfinity.homIsoULiftEquivalenceCore_hom_comp]
      simp only [h', j, L, Category.assoc]
    have h₂ : h ≫ L.map (pullback.fst _ (functionSpaceDiagramPoint p)) =
        L.map (homInclusion (preoperad P) (preoperad Q)) :=
      (L.map_comp _ _).symm.trans (congrArg L.map ((Category.assoc _ _ _).trans
        ((congrArg (θ.hom ≫ ·) (Category.assoc _ _ _)).trans hθ)))
    refine (congrArg (underlyingMap P Q ≫ ·) h₁).trans ?_
    refine (underlyingMap_comp_homInclusion P Q).trans ?_
    exact (congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _)
  · refine (congrArg (· ≫ j) (L.map_comp _ _)).trans ?_
    have h₁ : L.map ((ihom (underlying P).1).map i) ≫
        simplicialULiftExpComparison.{u, u + 1} (underlying P).1 Q.1.1 = j :=
      HigherAlgebra.InternalHom.simplicialULiftExpComparison_ihom_map _ _
    have h₂ := HigherToposTheory.simplicialULiftExpComparison_pre.{u, u + 1}
      (nerveFiberι p (.obj 1)) Q.1.1
    have h₃ := congrArg (fun t ↦ L.map t ≫
      simplicialULiftExpComparison.{u, u + 1} (underlying P).1 Q.1.1) hψ
    rw [← h₁, ← h₂]
    simp only [mapsOverInclusion, Category.assoc] at h₃ ⊢
    exact h₃

/-- Homotopic functors are joined by an edge in the mapping space of ∞-categories. -/
private theorem exists_edge_of_areHomotopic {C D : HigherToposTheory.SmallQuasicategory.{u}}
    {v w : (C ⟶[SSet.{u + 1}] D) _⦋0⦌}
    (h : AreHomotopic (catInfinity.homVertexEquiv C D v) (catInfinity.homVertexEquiv C D w)) :
    Nonempty (SSet.Edge v w) := by
  have : D.1.Quasicategory := D.2
  have : (HigherToposTheory.functorSimplicialSet C.1 D.1).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  obtain ⟨s, hs₁, h₀, h₁⟩ := (HigherToposTheory.areHomotopic_iff_exists_equivalenceEdge _ _).1 h
  let e := catInfinity.homIsoULiftEquivalenceCore C D
  have : ((ihom C.1).obj D.1).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  have hs : s ∈ (equivalenceCore ((ihom C.1).obj D.1)).obj (op ⦋1⦌) :=
    (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
      (SSet.Edge.mk' s)).2 h₁
  have he (x : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) : (e.hom.app (op ⦋0⦌) x).down.1 =
      functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x) :=
    ((Equiv.eq_symm_apply _).1 (homVertexEquiv_eq x)).symm
  have hd (i : Fin 2) (x : (C ⟶[SSet.{u + 1}] D) _⦋0⦌)
      (hx : ((ihom C.1).obj D.1).δ i s = functionSpaceVertexEquiv C.1 D.1
        (catInfinity.homVertexEquiv C D x)) :
      (C ⟶[SSet.{u + 1}] D).δ i (e.inv.app (op ⦋1⦌) (ULift.up ⟨s, hs⟩)) = x := by
    refine ((e.app (op ⦋0⦌)).toEquiv.injective ?_)
    have h₂ := ConcreteCategory.congr_hom (C := Type (u + 1)) (e.hom.naturality
      (SimplexCategory.δ i).op) (e.inv.app (op ⦋1⦌) (ULift.up ⟨s, hs⟩))
    have h₃ : (e.inv ≫ e.hom).app (op ⦋1⦌) (ULift.up ⟨s, hs⟩) = ULift.up ⟨s, hs⟩ := by
      rw [e.inv_hom_id]
      rfl
    refine h₂.trans ((congrArg ((SSet.uliftFunctor.{u + 1, u}.obj
      (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u})).map (SimplexCategory.δ i).op) h₃).trans ?_)
    exact congrArg ULift.up (Subtype.ext (hx.trans (he x).symm))
  exact ⟨SSet.Edge.mk _ (hd 1 v hs₁) (hd 0 w h₀)⟩

/-- The map given by the identity vertex is the identity. -/
private theorem vertex_id (P : simplicialCategory.{u}) :
    (functionSpaceVertexEquiv P.1.1 P.1.1).symm ((homInclusion (preoperad P) (preoperad P)).app
      (op ⦋0⦌) (HigherToposTheory.idVertex P).down) = 𝟙 _ := by
  refine (Equiv.symm_apply_eq _).2 ?_
  refine (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app
    (eId_comp_homInclusion (preoperad P)) (op ⦋0⦌)) PUnit.unit).trans ?_
  exact congrArg (SSet.unitHomEquiv _) (curry'_id P.1.1).symm

/-- The map given by a composite of vertices is the composite of the maps. -/
private theorem vertex_comp {P Q R : simplicialCategory.{u}} (v : (P ⟶[SSet.{u + 1}] Q) _⦋0⦌)
    (w : (Q ⟶[SSet.{u + 1}] R) _⦋0⦌) :
    (functionSpaceVertexEquiv P.1.1 R.1.1).symm ((homInclusion (preoperad P) (preoperad R)).app
      (op ⦋0⦌) (HigherToposTheory.compVertex v w).down) =
        (functionSpaceVertexEquiv P.1.1 Q.1.1).symm
          ((homInclusion (preoperad P) (preoperad Q)).app (op ⦋0⦌) v.down) ≫
        (functionSpaceVertexEquiv Q.1.1 R.1.1).symm
          ((homInclusion (preoperad Q) (preoperad R)).app (op ⦋0⦌) w.down) := by
  refine (Equiv.symm_apply_eq _).2 ?_
  let t : ((preoperad P ⟶[SSet.{u}] preoperad Q) ⊗ (preoperad Q ⟶[SSet.{u}] preoperad R) :
    SSet.{u}) _⦋0⦌ := (v.down, w.down)
  have ht : (HigherToposTheory.compVertex v w).down =
      (eComp SSet.{u} (preoperad P) (preoperad Q) (preoperad R)).app (op ⦋0⦌) t :=
    congrArg (fun z ↦ (eComp SSet.{u} (preoperad P) (preoperad Q) (preoperad R)).app (op ⦋0⦌)
      (ULift.down z)) (HigherToposTheory.uliftFunctor_μ_app _ v w)
  refine (congrArg ((homInclusion (preoperad P) (preoperad R)).app (op ⦋0⦌)) ht).trans ?_
  refine (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app
    (eComp_comp_homInclusion (preoperad P) (preoperad Q) (preoperad R)) (op ⦋0⦌)) t).trans ?_
  have h (F : P.1.1 ⟶ Q.1.1) (G : Q.1.1 ⟶ R.1.1) :
      (MonoidalClosed.comp P.1.1 Q.1.1 R.1.1).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ F, functionSpaceVertexEquiv _ _ G) =
          functionSpaceVertexEquiv _ _ (F ≫ G) :=
    congrArg (SSet.unitHomEquiv _) (curry'_comp F G).symm
  refine Eq.trans ?_ (h _ _)
  exact congrArg ((MonoidalClosed.comp P.1.1 Q.1.1 R.1.1).app (op ⦋0⦌)) (Prod.ext
    (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm)

/-- Two vertices of a mapping space of ∞-operads that are joined by an edge are equivalent functors
over the nerve of finite pointed sets. So one of them preserves coCartesian edges if and only if the
other one does. -/
private theorem preservesCocartesianEdges_iff {P Q : simplicialCategory.{u}}
    (e : (P ⟶[SSet.{u + 1}] Q) _⦋1⦌) :
    PreservesCocartesianEdges P Q ((P ⟶[SSet.{u + 1}] Q).δ 1 e) ↔
      PreservesCocartesianEdges P Q ((P ⟶[SSet.{u + 1}] Q).δ 0 e) := by
  have : P.1.1.Quasicategory := P.2.choose
  have : Q.1.1.Quasicategory := Q.2.choose
  let p := P.1.2
  let q := Q.1.2
  obtain ⟨θ, hθ⟩ := exists_hom_naturalPreoperad_iso p (isInfinityOperad Q)
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2
    inferInstance
  have : (overMappingSpace (Over.mk p) (Over.mk q)).Quasicategory :=
    have : InnerFibration (Over.mk q).hom := this
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  let k : (preoperad P ⟶[SSet.{u}] preoperad Q) ⟶ overMappingSpace (Over.mk p) (Over.mk q) :=
    θ.hom ≫ (equivalenceCore _).ι ≫ (mapsOverSubcomplex p q (IsOperadMap p q)).ι
  let s := k.app (op ⦋1⦌) e.down
  have hs : IsIso (HomotopyCategory.homMk (SSet.Edge.mk' s)) :=
    (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk _).1
      ((mem_equivalenceCore_fullSubcategory_iff _ _).1 (θ.hom.app _ e.down).2)
  have hk (i : Fin 2) : (HigherToposTheory.overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q)
      ((overMappingSpace (Over.mk p) (Over.mk q)).δ i s)).left =
        (functionSpaceVertexEquiv P.1.1 Q.1.1).symm
          ((homInclusion (preoperad P) (preoperad Q)).app (op ⦋0⦌)
            ((P ⟶[SSet.{u + 1}] Q).δ i e).down) := by
    refine (overMappingSpaceVertexEquiv_left _).trans
      (congrArg (functionSpaceVertexEquiv _ _).symm ?_)
    have h₁ := ConcreteCategory.congr_hom (C := Type u)
      (k.naturality (SimplexCategory.δ i).op) e.down
    refine (congrArg ((pullback.fst _ (functionSpaceDiagramPoint p)).app (op ⦋0⦌)) h₁).symm.trans ?_
    exact ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hθ (op ⦋0⦌)) _
  have h := (cocartesianFunctorProperty_isClosedUnderIsomorphisms p q)
  have h₂ := (cocartesianFunctorProperty p q).prop_iff_of_iso
    (asIso (HomotopyCategory.homMk (SSet.Edge.mk' s)))
  have hF {F F' : P.1.1 ⟶ Q.1.1} (hF : F = F') :
      (∀ e : (Δ[1] : SSet.{u}) ⟶ P.1.1, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)) ↔
        ∀ e : (Δ[1] : SSet.{u}) ⟶ P.1.1, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F') := by
    rw [hF]
  exact (hF (hk 1)).symm.trans (h₂.trans (hF (hk 0)))

/-- An equivalence of ∞-categories preserves finite products. -/
private theorem preservesFiniteProductDiagrams_of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : categoricalEquivalences F) :
    PreservesFiniteProductDiagrams F := fun _ _ g hg ↦
  (HigherToposTheory.isLimitDiagram_comp_iff_of_categoricalEquivalences hF g).2 hg

/-- An equivalence of ∞-categories is given by a vertex of the mapping space that has a homotopy
inverse, and both vertices preserve finite products. -/
private theorem exists_inverse_vertices {C D : HigherToposTheory.SmallQuasicategory.{u}}
    {E : C.1 ⟶ D.1} (hE : categoricalEquivalences E) :
    ∃ (f : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) (g : (D ⟶[SSet.{u + 1}] C) _⦋0⦌),
      PreservesFiniteProducts C D f ∧ PreservesFiniteProducts D C g ∧
        Nonempty (SSet.Edge
          (HigherToposTheory.compVertex (C := catInfinitySimplicial.{u}) f g)
          (HigherToposTheory.idVertex (C := catInfinitySimplicial.{u}) C)) ∧
        Nonempty (SSet.Edge
          (HigherToposTheory.compVertex (C := catInfinitySimplicial.{u}) g f)
          (HigherToposTheory.idVertex (C := catInfinitySimplicial.{u}) D)) := by
  have : C.1.Quasicategory := C.2
  have : D.1.Quasicategory := D.2
  obtain ⟨G, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse E).1 hE
  have hG : categoricalEquivalences G :=
    (categoricalEquivalences_iff_exists_inverse G).2 ⟨E, h₂, h₁⟩
  refine ⟨(catInfinity.homVertexEquiv C D).symm E, (catInfinity.homVertexEquiv D C).symm G,
    ?_, ?_, exists_edge_of_areHomotopic ?_, exists_edge_of_areHomotopic ?_⟩
  · exact cast (congrArg PreservesFiniteProductDiagrams (Equiv.apply_symm_apply _ _).symm)
      (preservesFiniteProductDiagrams_of_categoricalEquivalences hE)
  · exact cast (congrArg PreservesFiniteProductDiagrams (Equiv.apply_symm_apply _ _).symm)
      (preservesFiniteProductDiagrams_of_categoricalEquivalences hG)
  · rw [catInfinity.homVertexEquiv_compVertex, catInfinity.homVertexEquiv_idVertex,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  · rw [catInfinity.homVertexEquiv_compVertex, catInfinity.homVertexEquiv_idVertex,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂

/-- **Cartesian symmetric monoidal ∞-categories.** The functor that sends an ∞-operad to its
underlying ∞-category gives an equivalence from the ∞-category of Cartesian symmetric monoidal
∞-categories and symmetric monoidal functors to the ∞-category of ∞-categories with finite products
and functors that preserve finite products. -/
theorem exists_categoricalEquivalences_isCartesian :
    ∃ θ : (nerveSubcategory (C := simplicialCategory.{u}) IsCartesian PreservesCocartesianEdges :
        SSet.{u + 1}) ⟶
          (nerveSubcategory (C := catInfinitySimplicial.{u}) (fun C ↦ AdmitsFiniteProducts C.1)
            PreservesFiniteProducts : SSet.{u + 1}),
      θ ≫ (nerveSubcategory _ _).ι =
          (nerveSubcategory _ _).ι ≫ simplicialNerveFunctor.map underlyingFunctor ∧
        categoricalEquivalences θ := by
  have hK (C D : catInfinitySimplicial.{u}) : (C ⟶[SSet.{u + 1}] D).KanComplex :=
    catInfinity.kanComplex_hom C D
  have := @kanComplex_hom.{u}
  refine exists_categoricalEquivalences_nerveSubcategory (F := underlyingFunctor)
    ⟨fun P _ e he ↦ ?_, fun {P Q R} _ _ _ v w hv hw e he ↦ ?_⟩
    (catInfinity.isSimplicialSubcategoryData (fun C _ J hJ g hg ↦ ?_)
      fun _ _ _ F G hF hG J hJ g hg ↦ ?_) ?_ ?_ ?_ ?_ ?_
  · exact cast (congrArg (IsCocartesianEdge P.1.2) ((congrArg (e ≫ ·) (vertex_id P)).trans
      (Category.comp_id e)).symm) he
  · exact cast (congrArg (IsCocartesianEdge R.1.2) ((congrArg (e ≫ ·) (vertex_comp v w)).trans
      (Category.assoc _ _ _).symm).symm) (hw _ (hv _ he))
  · exact cast (congrArg HigherToposTheory.IsProductDiagram (Category.comp_id g).symm) hg
  · exact cast (congrArg HigherToposTheory.IsProductDiagram (Category.assoc g F G))
      (@hG J hJ _ (@hF J hJ _ hg))
  · intro P Q e _ _
    exact preservesCocartesianEdges_iff e
  · intro C D e _ _
    have : D.1.Quasicategory := D.2
    have h := HigherToposTheory.areHomotopic_of_hom_edge (SSet.Edge.mk' e)
    exact ⟨fun H ↦ preservesFiniteProductDiagrams_of_areHomotopic H h,
      fun H ↦ preservesFiniteProductDiagrams_of_areHomotopic H h.symm⟩
  · intro P hP
    have : P.1.1.Quasicategory := P.2.choose
    exact hP.2.admitsFiniteProducts hP.1 (isInfinityOperad P)
  · exact fun P Q hP hQ ↦ exists_weakEquivalence_restrict P Q hP hQ
  · intro C hC
    have : C.1.Quasicategory := C.2
    -- the symmetric monoidal ∞-category of the objects with product values in `C`
    let c := (SubsetDiagrams.classifier C.1).hom
    let ev := SubsetDiagrams.diagramEquiv C.1 c (𝟙 _)
    have h : IsSubsetDiagramObject c ev := isSubsetDiagramObject_classifier C.1
    have := h.quasicategory
    have hq := HigherToposTheory.fullSubcategory_quasicategory (productObjects ev)
    let P : simplicialCategory.{u} :=
      ⟨⟨(fullSubcategory _ (productObjects ev) : SSet.{u}),
        (fullSubcategory _ (productObjects ev)).ι ≫ c⟩, hq, h.isInfinityOperad_productObjects hC⟩
    let E : (underlying P).1 ⟶ C.1 := nerveFiberι ((fullSubcategory _ (productObjects ev)).ι ≫ c)
      (.obj 1) ≫ (fullSubcategory _ (productObjects ev)).ι ≫ allInputsSection c ≫ ev
    have hE : categoricalEquivalences E := h.categoricalEquivalences_nerveFiberι_comp hC
    obtain ⟨f, g, hf, hg, hfg, hgf⟩ := exists_inverse_vertices (C := underlying P) (D := C) hE
    exact ⟨P, f, g, ⟨h.isCocartesianFibration_productObjects,
      h.isCartesianMonoidal_productObjects hC⟩, hf, hg, hfg, hgf⟩

end HigherAlgebra.Operad.SmallInfinityOperad
