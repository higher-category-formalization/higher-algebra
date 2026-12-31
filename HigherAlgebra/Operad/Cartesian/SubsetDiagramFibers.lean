module

public import HigherAlgebra.FinitePointed.ChosenSubsetFiber
public import HigherAlgebra.Limits.ProductDiagramsOnSubsets
public import HigherAlgebra.Operad.Cartesian.ProductObjects
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.DiscreteFunctionSpaces
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# The fibers of an object that classifies diagrams on chosen subsets

Let `q : E ⟶ N(Fin∗)` with `ev` classify diagrams on chosen subsets in `D`. The fiber of `q` over
`M` is the simplicial set of diagrams in `D` on the opposite of the ordered set of subsets of the
elements of `M` (`IsSubsetDiagramObject.isIso_fiberDiagram`). The objects with product values
correspond to the diagrams with product values. If `D` is a quasicategory with finite products, then
such a diagram is determined by its values at the subsets with one element. So the values at these
subsets give an equivalence from the fiber of the objects with product values to a power of `D`
(`IsSubsetDiagramObject.categoricalEquivalences_piLift_valueAt`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.FinitePointed (ChosenSubset)
open HigherAlgebra.FinitePointed.ChosenSubset hiding lift
open HigherAlgebra.Limits (HasProductValues singletonArrow singletonFunctor)
open HigherToposTheory (AdmitsFiniteProducts comp_evalAtVertex evalAtVertex fullSubcategory
  nerveEdge nerveVertex pre_app_comp_evalAtVertex)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_curry sliceLeft_uncurry)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors
  restrictFunctors_ι_assoc)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {D E Y : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}

/-- The fiber over `M` lies over the constant map at `M`. -/
theorem nerveFiberι_comp (q : E ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) :
    nerveFiberι q M ≫ q = SSet.const (ComposableArrows.mk₀ M) :=
  pullback.condition.trans (SSet.comp_const _ _)

/-- The fiber over `M` lies over the image of every pair of `M` and a subset. -/
theorem nerveFiberι_comp_eq (q : E ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u})
    (S : Set (ULift.{u} (Fin M.arity))) : nerveFiberι q M ≫ q =
      SSet.const (nerveVertex (ChosenSubset.mk M S)) ≫ nerveMap projection :=
  (nerveFiberι_comp q M).trans ((SSet.const_comp _ _).trans
    (congrArg SSet.const (nerveMap_app_mk₀ projection (ChosenSubset.mk M S)))).symm

/-- The value at the subset `S` of the diagrams in the fiber over `M`. -/
noncomputable def valueAt (ev : pullback q (nerveMap projection.{u}) ⟶ D) (M : FinitePointed.{u})
    (S : Set (ULift.{u} (Fin M.arity))) : nerveFiber q M ⟶ D :=
  pullback.lift (nerveFiberι q M) (SSet.const (nerveVertex (ChosenSubset.mk M S)))
    (by exact nerveFiberι_comp_eq q M S) ≫ ev

/-- The value at `S` is a composite with the universal diagram. -/
theorem valueAt_eq (ev : pullback q (nerveMap projection.{u}) ⟶ D) (M : FinitePointed.{u})
    (S : Set (ULift.{u} (Fin M.arity))) : valueAt ev M S =
      pullback.lift (nerveFiberι q M) (SSet.const (nerveVertex (ChosenSubset.mk M S)))
        (nerveFiberι_comp_eq q M S) ≫ ev := by
  rfl

/-- The value at the subset of all elements, in terms of the section `allInputsSection q`. -/
theorem valueAt_univ (ev : pullback q (nerveMap projection.{u}) ⟶ D) (M : FinitePointed.{u}) :
    valueAt ev M Set.univ = nerveFiberι q M ≫ allInputsSection q ≫ ev := by
  rw [valueAt_eq, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, allInputsSection, pullback.lift_fst, Category.comp_id]
  · rw [pullback.lift_snd, Category.assoc, allInputsSection, pullback.lift_snd]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (nerveFiberι_comp q M)).symm
    exact ((SSet.const_comp _ _).trans
      (congrArg SSet.const (nerveMap_app_mk₀ allInputs M))).symm

/-- The pairs of an object of the fiber over `M` and a subset of the elements of `M`. -/
noncomputable def fiberPairs (q : E ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) :
    nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ ⊗ nerveFiber q M ⟶
      pullback q (nerveMap projection.{u}) :=
  pullback.lift (snd _ _ ≫ nerveFiberι q M) (fst _ _ ≫ nerveMap (fiberInclusion M)) (by
    rw [Category.assoc, Category.assoc, nerveFiberι_comp, (isPullback_nerveMap_fiberInclusion M).w]
    rfl)

/-- The map that sends an object of the fiber over `M` to its diagram on the subsets of the
elements of `M`. -/
noncomputable def fiberDiagram (ev : pullback q (nerveMap projection.{u}) ⟶ D)
    (M : FinitePointed.{u}) :
    nerveFiber q M ⟶ (ihom (nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ)).obj D :=
  curry (fiberPairs q M ≫ ev)

/-- The value at a subset is the value of the diagram on subsets. -/
theorem fiberDiagram_comp_evalAtVertex (ev : pullback q (nerveMap projection.{u}) ⟶ D)
    (M : FinitePointed.{u}) (S : Set (ULift.{u} (Fin M.arity))) :
    fiberDiagram ev M ≫ evalAtVertex (nerveVertex (op S)) D = valueAt ev M S := by
  rw [comp_evalAtVertex, fiberDiagram, uncurry_curry, valueAt, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [fiberPairs, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  · rw [fiberPairs, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    exact congrArg SSet.const (nerveMap_app_mk₀ _ _)

/-- The pairs of an object of `Y` and a subset, for a constant map `Y ⟶ N(Fin∗)`. -/
private theorem isPullback_pairs (Y : SSet.{u}) (M : FinitePointed.{u}) :
    IsPullback (snd (nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ) Y)
      (fst _ Y ≫ nerveMap (fiberInclusion M))
      (SSet.const (ComposableArrows.mk₀ M) : Y ⟶ FinitePointed.nerve.{u})
      (nerveMap projection) := by
  let t := stdSimplex.isTerminalObj₀.{u}.from Y
  let W := nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ
  have h : IsPullback (snd W Y) (fst W Y) t (stdSimplex.isTerminalObj₀.{u}.from W) :=
    (IsPullback.of_isLimit (isPullbackOfIsTerminalIsProduct _ _
      (fst W Y) (snd W Y) stdSimplex.isTerminalObj₀
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct W Y))).flip
  have ht : t ≫ SSet.const (ComposableArrows.mk₀ M) =
      (SSet.const (ComposableArrows.mk₀ M) : Y ⟶ FinitePointed.nerve.{u}) := SSet.comp_const _ _
  exact ht ▸ (h.flip.paste_horiz (isPullback_nerveMap_fiberInclusion M)).flip

/-- The diagram of a map to the fiber, in terms of the map between base changes. -/
private theorem uncurry_comp_fiberDiagram (ev : pullback q (nerveMap projection.{u}) ⟶ D)
    (M : FinitePointed.{u}) (f : Y ⟶ nerveFiber q M) (hf : (f ≫ nerveFiberι q M) ≫ q =
      SSet.const (ComposableArrows.mk₀ M)) :
    uncurry (f ≫ fiberDiagram ev M) =
      (isPullback_pairs Y M).isoPullback.hom ≫ subsetPairsMap (f ≫ nerveFiberι q M) hf ≫ ev := by
  rw [uncurry_natural_left, fiberDiagram, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [fiberPairs, subsetPairsMap]
  · simp [fiberPairs, subsetPairsMap]

/-- **The fibers of an object that classifies diagrams.** The fiber over `M` is the simplicial set
of diagrams on the opposite of the ordered set of subsets of the elements of `M`. -/
theorem IsSubsetDiagramObject.isIso_fiberDiagram
    {ev : pullback q (nerveMap projection.{u}) ⟶ D} (h : IsSubsetDiagramObject q ev)
    (M : FinitePointed.{u}) : IsIso (fiberDiagram ev M) := by
  apply isIso_of_yoneda_map_bijective
  intro Y
  have hf (f : Y ⟶ nerveFiber q M) :
      (f ≫ nerveFiberι q M) ≫ q = SSet.const (ComposableArrows.mk₀ M) :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (nerveFiberι_comp q M)).trans
      (SSet.comp_const _ _))
  constructor
  · intro f f' hff
    have h₁ := congrArg uncurry hff
    dsimp only at h₁
    rw [uncurry_comp_fiberDiagram ev M f (hf f), uncurry_comp_fiberDiagram ev M f' (hf f'),
      cancel_epi] at h₁
    have h₂ := congrArg Subtype.val ((h Y _).1 (a₁ := ⟨_, hf f⟩) (a₂ := ⟨_, hf f'⟩) h₁)
    exact pullback.hom_ext h₂ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro G
    obtain ⟨⟨f, hf₀⟩, hfG⟩ := (h Y (SSet.const (ComposableArrows.mk₀ M))).2
      ((isPullback_pairs Y M).isoPullback.inv ≫ uncurry G)
    let g : Y ⟶ nerveFiber q M := pullback.lift f (stdSimplex.isTerminalObj₀.from Y)
      (hf₀.trans (SSet.comp_const _ _).symm)
    have hg : g ≫ nerveFiberι q M = f := pullback.lift_fst _ _ _
    refine ⟨g, uncurry_injective ?_⟩
    dsimp only
    rw [uncurry_comp_fiberDiagram ev M g (hf g)]
    have : subsetPairsMap (g ≫ nerveFiberι q M) (hf g) = subsetPairsMap f hf₀ := by
      congr 1
    rw [this]
    exact ((congrArg _ hfG).trans (Iso.hom_inv_id_assoc _ _))

/-! ### Objects with product values -/

variable {ev : pullback q (nerveMap projection.{u}) ⟶ D}

/-- The diagram of an object of the fiber, as a composite with the universal diagram. -/
private theorem fiberDiagram_vertex (M : FinitePointed.{u}) (x : (nerveFiber q M) _⦋0⦌) :
    (functionSpaceVertexEquiv _ D).symm ((fiberDiagram ev M).app (op ⦋0⦌) x) =
      lift (𝟙 _) (SSet.const x) ≫ fiberPairs q M ≫ ev := by
  rw [← sliceLeft_uncurry, fiberDiagram, uncurry_curry, sliceLeft]

/-- The pairs of one object of the fiber and varying subsets. -/
private theorem comp_lift_const_fiberPairs {T : SSet.{u}} (M : FinitePointed.{u})
    (x : (nerveFiber q M) _⦋0⦌) (t : T ⟶ nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ)
    (k : T ⟶ nerve ChosenSubset.{u}) (hk : t ≫ nerveMap (fiberInclusion M) = k)
    (h : SSet.const ((nerveFiberι q M).app (op ⦋0⦌) x) ≫ q = k ≫ nerveMap projection) :
    t ≫ lift (𝟙 _) (SSet.const x) ≫ fiberPairs q M =
      pullback.lift (SSet.const ((nerveFiberι q M).app (op ⦋0⦌) x)) k h := by
  apply pullback.hom_ext
  · rw [fiberPairs, Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp, SSet.comp_const]
  · rw [fiberPairs, Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, hk]

/-- An object of the fiber has product values if and only if its diagram has. -/
private theorem hasProductValues_iff [D.Quasicategory] (M : FinitePointed.{u})
    (x : (nerveFiber q M) _⦋0⦌) :
    HasProductValues ((functionSpaceVertexEquiv _ D).symm
        ((fiberDiagram ev M).app (op ⦋0⦌) x)) ↔
      productObjects ev (HomotopyCategory.mk ((nerveFiberι q M).app (op ⦋0⦌) x)) := by
  rw [fiberDiagram_vertex, productObjects_iff _ (nerveFiber_over x)]
  refine forall_congr' fun S ↦ ?_
  have hx : (lift (𝟙 _) (SSet.const x) ≫ fiberPairs q M ≫ ev).app (op ⦋0⦌) (nerveVertex (op S)) =
      ev.app (op ⦋0⦌) (pullbackVertex ((nerveFiberι q M).app (op ⦋0⦌) x) (ChosenSubset.mk M S)
        (nerveFiber_over x)) := by
    refine congrArg (ev.app (op ⦋0⦌)) (SSet.yonedaEquiv.symm.injective ?_)
    refine Eq.trans ?_ (yonedaEquiv_symm_pullbackVertex _).symm
    refine (SSet.yonedaEquiv_symm_zero _).trans ((SSet.const_comp _
      (lift (𝟙 _) (SSet.const x) ≫ fiberPairs q M)).symm.trans ?_)
    exact comp_lift_const_fiberPairs M x _ _ ((SSet.const_comp _ _).trans
      (congrArg SSet.const (nerveMap_app_mk₀ _ _))) _
  have he (s : S) : SSet.yonedaEquiv.symm ((nerve.edgeMk (singletonArrow s)).map
      (lift (𝟙 _) (SSet.const x) ≫ fiberPairs q M ≫ ev)).edge =
        pullback.lift (SSet.const ((nerveFiberι q M).app (op ⦋0⦌) x))
          (nerveEdge (toSingleton (ChosenSubset.mk M S) s))
          (const_comp_eq_nerveEdge_toSingleton (nerveFiber_over x) S s) ≫ ev := by
    refine (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map _ _).trans ?_
    refine (congrArg _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ ev) (comp_lift_const_fiberPairs M x _ _
      (nerveEdge_comp_nerveMap (fiberInclusion M) (singletonArrow s)) _)
  refine (isProductCone_iff_exhibitsProduct _).symm.trans (Iff.of_eq ?_)
  exact congrArg₂ IsProductCone hx (funext he)

/-- **The values at the elements.** The objects with product values over `M` are families of objects
of `D` indexed by the elements of `M`. -/
theorem IsSubsetDiagramObject.categoricalEquivalences_piLift_valueAt [D.Quasicategory]
    (h : IsSubsetDiagramObject q ev) (hD : AdmitsFiniteProducts D) (M : FinitePointed.{u}) :
    categoricalEquivalences (Pi.lift fun i : ULift.{u} (Fin M.arity) ↦
      valueAt (subsetPairsMap (fullSubcategory E (productObjects ev)).ι rfl ≫ ev) M {i}) := by
  let W := fullSubcategory E (productObjects ev)
  let ev' : pullback (W.ι ≫ q) (nerveMap projection.{u}) ⟶ D := subsetPairsMap W.ι rfl ≫ ev
  let i : nerveFiber (W.ι ≫ q) M ⟶ nerveFiber q M :=
    pullback.lift (nerveFiberι (W.ι ≫ q) M ≫ W.ι) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hi : i ≫ nerveFiberι q M = nerveFiberι (W.ι ≫ q) M ≫ W.ι := pullback.lift_fst _ _ _
  have hiev : i ≫ fiberDiagram ev M = fiberDiagram ev' M := by
    apply uncurry_injective
    rw [uncurry_natural_left, fiberDiagram, fiberDiagram, uncurry_curry, uncurry_curry,
      ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp [fiberPairs, subsetPairsMap, hi]
    · simp [fiberPairs, subsetPairsMap]
  let χ : nerveFiber (W.ι ≫ q) M ⟶
      (functorSubcategory (nerve (Set (ULift.{u} (Fin M.arity)))ᵒᵖ) D HasProductValues : SSet) :=
    liftFunctors (fiberDiagram ev' M) fun x ↦ by
      rw [← hiev]
      refine (hasProductValues_iff M (i.app (op ⦋0⦌) x)).2 ?_
      have hx : (nerveFiberι q M).app (op ⦋0⦌) (i.app (op ⦋0⦌) x) =
          W.ι.app (op ⦋0⦌) ((nerveFiberι (W.ι ≫ q) M).app (op ⦋0⦌) x) :=
        ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hi (op ⦋0⦌)) x
      refine (congrArg (fun v ↦ productObjects ev (HomotopyCategory.mk v)) hx).mpr ?_
      exact (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1
        ((nerveFiberι (W.ι ≫ q) M).app (op ⦋0⦌) x).2
  have hχ : IsIso χ := by
    have := h.isIso_fiberDiagram M
    apply isIso_of_yoneda_map_bijective
    intro Y
    constructor
    · intro f f' hff
      have h₁ : (f ≫ χ) ≫ (functorSubcategory _ D _).ι = (f' ≫ χ) ≫ (functorSubcategory _ D _).ι :=
        congrArg (· ≫ _) hff
      rw [Category.assoc, Category.assoc, liftFunctors_ι, ← hiev, ← Category.assoc,
        ← Category.assoc, cancel_mono] at h₁
      have h₂ : (f ≫ i) ≫ nerveFiberι q M = (f' ≫ i) ≫ nerveFiberι q M := congrArg (· ≫ _) h₁
      rw [Category.assoc, Category.assoc, hi, ← Category.assoc, ← Category.assoc, cancel_mono] at h₂
      exact pullback.hom_ext h₂ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · intro g
      let g₁ : Y ⟶ nerveFiber q M := g ≫ (functorSubcategory _ D _).ι ≫ inv (fiberDiagram ev M)
      have hg₁ : g₁ ≫ fiberDiagram ev M = g ≫ (functorSubcategory _ D _).ι := by simp [g₁]
      obtain ⟨g₂, hg₂⟩ : ∃ g₂ : Y ⟶ (W : SSet), g₂ ≫ W.ι = g₁ ≫ nerveFiberι q M := by
        refine HigherAlgebra.Quasicategories.exists_comp_fullSubcategory_ι_eq _ fun y ↦ ?_
        obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
        refine (hasProductValues_iff M (g₁.app (op ⦋0⦌) y)).1 ?_
        have hy : (fiberDiagram ev M).app (op ⦋0⦌) (g₁.app (op ⦋0⦌) y) =
            (g ≫ (functorSubcategory _ D _).ι).app (op ⦋0⦌) y :=
          ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hg₁ (op ⦋0⦌)) y
        rw [hy]
        exact property_of_hom g y
      let f : Y ⟶ nerveFiber (W.ι ≫ q) M := pullback.lift g₂ (stdSimplex.isTerminalObj₀.from Y) (by
        rw [← Category.assoc, hg₂, Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      refine ⟨f, (cancel_mono (functorSubcategory _ D _).ι).1 ?_⟩
      dsimp only
      rw [Category.assoc, liftFunctors_ι, ← hiev, ← Category.assoc, ← hg₁]
      congr 1
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc]
      refine (congrArg (f ≫ ·) hi).trans ?_
      rw [← Category.assoc, pullback.lift_fst, hg₂]
  have h₁ := isIso_functorSubcategory_ι (K := nerve (Discrete (ULift.{u} (Fin M.arity)))) (C := D)
    (R := fun _ ↦ True) fun _ ↦ trivial
  have h₂ := isIso_piLift_evalAtVertex_discrete (J := ULift.{u} (Fin M.arity)) (D := D)
  have key : (Pi.lift fun i : ULift.{u} (Fin M.arity) ↦ valueAt ev' M {i}) =
      χ ≫ restrictFunctors (nerveMap (singletonFunctor _)) (fun _ _ ↦ trivial) ≫
        (functorSubcategory _ D fun _ ↦ True).ι ≫
          Pi.lift fun j ↦ evalAtVertex (nerveVertex (Discrete.mk j)) D := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Limits.Pi.lift_comp_π, Category.assoc, Category.assoc, Category.assoc,
      Limits.Pi.lift_comp_π, restrictFunctors_ι_assoc, pre_app_comp_evalAtVertex,
      liftFunctors_ι_assoc, ← fiberDiagram_comp_evalAtVertex]
    congr 2
  rw [key]
  refine (categoricalEquivalences.cancel_left_of_respectsIso _ _).2 ?_
  refine (categoricalEquivalences.cancel_right_of_respectsIso _ _).2 ?_
  have h₃ := HigherAlgebra.Limits.trivialKanFibrations_restrictFunctors_singletonFunctor
    (A := ULift.{u} (Fin M.arity)) hD
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h₃
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms h₃

end HigherAlgebra.Operad
