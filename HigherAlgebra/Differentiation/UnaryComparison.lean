module

public import HigherAlgebra.Differentiation.Defs
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherAlgebra.Spectra.Stability
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Comparing unary derivatives

By the universal property in [HA 6.2.1.1](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1072),
a natural transformation between two functors induces a comparison between their chosen
derivatives. Its class is characterized by the square with the two universal arrows.
The square also detects equivalences by testing maps into evaluated exact functors.
As in `ExhibitsUnaryDerivative`, we use preservation of finite limits as the test for
exactness. The arguments only require a quasicategory structure on the target.

This gives the functor comparison used in the derivative test of
[HA 7.3.1.13](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1285).
Evaluation on the sphere spectrum is a separate step.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open MonoidalClosed (pre)
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpaceMap_comp)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Differentiation

variable {C D : SSet.{u + 1}}
  {s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}}
  {F G : C ⟶ D}

/-- The class of the original transformation after precomposition by `Ω∞`. -/
@[expose] public noncomputable def unaryDerivativeInput
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (a : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G)) :
    mk (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F)) ⟶
      mk (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ G)) :=
  eqToHom (congrArg mk (functionSpaceVertexEquiv_pre (omegaInfinity C s) F)).symm ≫
    homMk (a.map ((pre (omegaInfinity C s)).app D)) ≫
    eqToHom (congrArg mk (functionSpaceVertexEquiv_pre (omegaInfinity C s) G))

local notation "Sp" A:arg => (Subcomplex.toSSet (spectrumObjects A))

variable [D.Quasicategory] {f g : Sp C ⟶ Sp D}
  {η : Edge (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F))
    (((ihom (Sp C)).map (omegaInfinity D s)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (Sp C) (Sp D) f))}
  {θ : Edge (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ G))
    (((ihom (Sp C)).map (omegaInfinity D s)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (Sp C) (Sp D) g))}

attribute [local instance] LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex

private noncomputable def mapClass {A B : SSet.{u}} (e : A ⟶ B)
    {y z : A _⦋0⦌} (r : mk y ⟶ mk z) :
    mk (e.app (op ⦋0⦌) y) ⟶ mk (e.app (op ⦋0⦌) z) :=
  (mapHomotopyCategory e).map r

private theorem restrictUniversalBijection {A V W : SSet.{u}}
    [A.Quasicategory] [W.Quasicategory] (i : A ⟶ V) (e : V ⟶ W)
    (ff : (mapHomotopyCategory i).FullyFaithful) {x : W _⦋0⦌} {y : A _⦋0⦌}
    (a : Edge x ((i ≫ e).app (op ⦋0⦌) y)) (ha : IsUniversalArrow (i ≫ e) x y a)
    (z : A _⦋0⦌) :
    Function.Bijective (fun r : mk (i.app (op ⦋0⦌) y) ⟶ mk (i.app (op ⦋0⦌) z) ↦
      homMk a ≫ mapClass e r) := by
  apply (Function.Bijective.of_comp_iff _ (ff.map_bijective (mk y) (mk z))).1
  have h := bijective_homMk_comp_map_of_universalArrow _ _ ha (mk z)
  refine (congrArg Function.Bijective ?_).mpr h
  funext r
  obtain ⟨d, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom r
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On homotopy classes the universal map is bijective for every exact test functor.
Pass to the full subcategory to apply the universal-arrow criterion and then return
to the ambient homotopy category by full faithfulness. -/
private theorem unaryHomBijection (hf : ExhibitsUnaryDerivative s F f η)
    (k : Sp C ⟶ Sp D) (hk : PreservesFiniteLimits k) :
    Function.Bijective (fun r : mk (functionSpaceVertexEquiv (Sp C) (Sp D) f) ⟶
      mk (functionSpaceVertexEquiv (Sp C) (Sp D) k) ↦
      homMk η ≫ mapClass ((ihom (Sp C)).map (omegaInfinity D s)) r) := by
  let E := (ihom (Sp C)).map (omegaInfinity D s)
  let V := (ihom (Sp C)).obj (Sp D)
  let W := (ihom (Sp C)).obj D
  let x : W _⦋0⦌ := functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F)
  let : (Sp D).Quasicategory := quasicategory_spectrumObjects D
  let : V.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : W.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : V.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : W.op.Quasicategory := HigherToposTheory.quasicategory_op
  let P : ObjectProperty V.HomotopyCategory := fun y ↦
    PreservesFiniteLimits ((functionSpaceVertexEquiv (Sp C) (Sp D)).symm
      (HomotopyCategory.objEquiv y))
  let K := fullSubcategory V P
  let : (K : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : (K : SSet.{u + 1}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let lift (h : Sp C ⟶ Sp D) (hh : PreservesFiniteLimits h) : (K : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ h, (mem_fullSubcategory_obj_zero P _).2 (by
      change PreservesFiniteLimits
        ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ h))
      rwa [Equiv.symm_apply_apply])⟩
  have universal : IsUniversalArrow (K.ι ≫ E) x (lift f hf.1) η := by
    intro v
    have hv := (mem_fullSubcategory_obj_zero P v.val).1 v.property
    let t := (functionSpaceVertexEquiv (Sp C) (Sp D)).symm v.val
    have ht : PreservesFiniteLimits t := hv
    have test := hf.2 t ht
    dsimp only [t] at test
    rw [Equiv.apply_symm_apply] at test
    have hi :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        _).1 (SimplicialMap.isFullyFaithful_op (isFullyFaithful_fullSubcategory_ι P))
      (opObjEquiv.symm v) (opObjEquiv.symm (lift f hf.1))
    apply (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    unfold UniversalMappingMap
    have hc := rightMappingSpaceMap_comp (opFunctor.map K.ι) (opFunctor.map E)
      (opObjEquiv.symm v) (opObjEquiv.symm (lift f hf.1))
    erw [hc]
    refine (congrArg HasSimplicialHomotopyInverse (Category.assoc _ _ _)).mpr ?_
    exact HigherAlgebra.Quasicategories.hasSimplicialHomotopyInverse_comp hi test
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  exact restrictUniversalBijection K.ι E ff (x := x) (y := lift f hf.1)
    η universal (lift k hk)

/-- In the commutative square obtained by testing a comparison with `z`, both
vertical functions are bijections. Either horizontal function detects the other. -/
private theorem testPrecomp {V W : SSet.{u}} (q : V ⟶ W)
    {x y : W _⦋0⦌} {b c : V _⦋0⦌} (a : mk x ⟶ mk y)
    (η : Edge x (q.app (op ⦋0⦌) b)) (θ : Edge y (q.app (op ⦋0⦌) c))
    (e : Edge b c) (h : homMk η ≫ homMk (e.map q) = a ≫ homMk θ)
    (z : V _⦋0⦌)
    (hf : Function.Bijective (fun r : mk b ⟶ mk z ↦ homMk η ≫ mapClass q r))
    (hg : Function.Bijective (fun r : mk c ⟶ mk z ↦ homMk θ ≫ mapClass q r)) :
    Function.Bijective (fun r : mk c ⟶ mk z ↦ homMk e ≫ r) ↔
      Function.Bijective (fun r : mk y ⟶ mk (q.app (op ⦋0⦌) z) ↦ a ≫ r) := by
  rw [← Function.Bijective.of_comp_iff' hf, ← Function.Bijective.of_comp_iff _ hg]
  apply iff_of_eq
  apply congrArg Function.Bijective
  funext r
  dsimp only [Function.comp_apply, mapClass]
  erw [Functor.map_comp, mapHomotopyCategory_map_homMk, ← Category.assoc, h, Category.assoc]
  rfl

variable (a : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G))

/-- A natural transformation induces a comparison of any two chosen unary derivatives.
Its square with the given universal arrows commutes up to homotopy. -/
public theorem ExhibitsUnaryDerivative.exists_map (hf : ExhibitsUnaryDerivative s F f η)
    (hg : ExhibitsUnaryDerivative s G g θ) :
    ∃ e : Edge (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g),
      homMk η ≫ homMk (e.map ((ihom (Sp C)).map (omegaInfinity D s))) =
        unaryDerivativeInput s a ≫ homMk θ := by
  let : (Sp D).Quasicategory := quasicategory_spectrumObjects D
  let : ((ihom (Sp C)).obj (Sp D)).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨r, hr⟩ := (unaryHomBijection hf g hg.1).2 (unaryDerivativeInput s a ≫ homMk θ)
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom r
  exact ⟨e, hr⟩

/-- Two compatible comparisons represent the same homotopy class. -/
public theorem ExhibitsUnaryDerivative.map_unique (hf : ExhibitsUnaryDerivative s F f η)
    (hg : ExhibitsUnaryDerivative s G g θ)
    {e e' : Edge (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g)}
    (he : homMk η ≫ homMk (e.map ((ihom (Sp C)).map (omegaInfinity D s))) =
      unaryDerivativeInput s a ≫ homMk θ)
    (he' : homMk η ≫ homMk (e'.map ((ihom (Sp C)).map (omegaInfinity D s))) =
      unaryDerivativeInput s a ≫ homMk θ) : homMk e = homMk e' :=
  (unaryHomBijection hf g hg.1).1 (he.trans he'.symm)

/-- The comparison is an equivalence exactly when precomposition by the input
transformation after `Ω∞` is bijective on classes of maps into each `Ω∞ ∘ k`,
for `k` an exact functor between the two spectrum categories. -/
public theorem ExhibitsUnaryDerivative.isEquivalenceEdge_map_iff
    (hf : ExhibitsUnaryDerivative s F f η) (hg : ExhibitsUnaryDerivative s G g θ)
    {e : Edge (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g)}
    (he : homMk η ≫ homMk (e.map ((ihom (Sp C)).map (omegaInfinity D s))) =
      unaryDerivativeInput s a ≫ homMk θ) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ k : Sp C ⟶ Sp D, PreservesFiniteLimits k →
        Function.Bijective (fun r : mk (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ G)) ⟶
          mk (((ihom (Sp C)).map (omegaInfinity D s)).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ _ k)) ↦ unaryDerivativeInput s a ≫ r) := by
  let : (Sp D).Quasicategory := quasicategory_spectrumObjects D
  let : ((ihom (Sp C)).obj (Sp D)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have test (k : Sp C ⟶ Sp D) (hk : PreservesFiniteLimits k) :=
    testPrecomp ((ihom (Sp C)).map (omegaInfinity D s)) (unaryDerivativeInput s a) η θ e he
      (functionSpaceVertexEquiv _ _ k) (unaryHomBijection hf k hk) (unaryHomBijection hg k hk)
  rw [EdgeClass.isEquivalenceEdge_edge_iff]
  constructor
  · intro hi k hk
    exact (test k hk).1 ((isIso_iff_coyoneda_map_bijective (homMk e)).1 hi _)
  · intro h
    obtain ⟨r, hr⟩ := ((test f hf.1).2 (h f hf.1)).2 (𝟙 _)
    refine ⟨r, hr, ((test g hg.1).2 (h g hg.1)).1 ?_⟩
    dsimp only at hr ⊢
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

end HigherAlgebra.Differentiation
