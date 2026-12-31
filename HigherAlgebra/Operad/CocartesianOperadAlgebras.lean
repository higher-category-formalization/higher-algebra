module

public import HigherAlgebra.Operad.AlgebraFiberRestriction
public import HigherAlgebra.Operad.ChosenInputColocalization
public import HigherAlgebra.Operad.CoproductDiagramMaps
import HigherAlgebra.Operad.CoproductDiagramAlgebras
import HigherAlgebra.Operad.CoproductDiagramEdges
import HigherAlgebra.Operad.CoproductDiagramOperad
import HigherAlgebra.Quasicategory.ColocalizationFunctors
import HigherAlgebra.SimplicialCategory.NerveToOrdinary
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleCompactRestriction

/-!
# Algebras in coCartesian ∞-operads

Let `r` be a unital ∞-operad, and let `q` be an ∞-operad that is equivalent to the ∞-operad of
coproduct diagrams with values in a quasicategory `C`. We show that an algebra over `r` in `q` is
the same as a functor between the underlying quasicategories, that is, between the fibers over
`⟨1⟩` (`exists_isCategoricalEquivalence_restriction`).

For the ∞-operad of coproduct diagrams itself, algebras correspond to the functors to `C` on the
pullback of `r` to finite pointed sets with a chosen ordinary element that invert the colocalizing
edges of a colocalization. The colocalization is given by the objects over the ordinary element of
`⟨1⟩`, and these form the fiber of `r` over `⟨1⟩`. The general case follows because both sides are
invariant under equivalences of ∞-operads.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories (IsInitial)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed.ChosenInput

variable {O C : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}

private theorem eq_const {Y : SSet.{u}} (g : Y ⟶ nerve FinitePointed.ChosenInput.{u})
    (h : ∀ y : Y _⦋0⦌, g.app (op ⦋0⦌) y = ComposableArrows.mk₀ unit) :
    g = SSet.const (ComposableArrows.mk₀ unit) := by
  refine nerve_hom_ext_of_edges fun s ↦ ?_
  obtain ⟨f, hf⟩ := exists_edgeOver (p := g) (Edge.mk' s) (h _) (h _)
  obtain rfl : f = 𝟙 unit := (eq_fromUnit f).trans (eq_fromUnit _).symm
  exact Eq.trans hf (nerve.σ₀_mk₀_eq _).symm

/-- The inclusion of the fiber over `⟨1⟩`. -/
private noncomputable def fiberInclusion (r : O ⟶ FinitePointed.nerve.{u}) :
    nerveFiber r (FinitePointed.obj 1) ⟶ pullback r (nerveMap projection) :=
  pullback.lift (nerveFiberι r _) (SSet.const (chosenInputVertex (FinitePointed.obj 1) ⟨0⟩)) (by
    rw [SSet.const_comp]
    exact pullback.condition.trans ((SSet.comp_const _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

private theorem fiberInclusion_fst (r : O ⟶ FinitePointed.nerve.{u}) :
    fiberInclusion r ≫ pullback.fst _ _ = nerveFiberι r (FinitePointed.obj 1) :=
  pullback.lift_fst _ _ _

private theorem fiberInclusion_snd (r : O ⟶ FinitePointed.nerve.{u}) :
    fiberInclusion r ≫ pullback.snd _ _ =
      SSet.const (chosenInputVertex (FinitePointed.obj 1) ⟨0⟩) :=
  pullback.lift_snd _ _ _

private theorem exists_iso_overUnit (r : O ⟶ FinitePointed.nerve.{u}) :
    ∃ θ : nerveFiber r (FinitePointed.obj 1) ≅ (fullSubcategory (pullback r (nerveMap projection))
      (overUnit (pullback.snd r (nerveMap projection))) : SSet.{u}),
      θ.hom ≫ (fullSubcategory _ _).ι = fiberInclusion r := by
  let T := fullSubcategory (pullback r (nerveMap projection))
    (overUnit (pullback.snd r (nerveMap projection)))
  change ∃ θ : _ ≅ (T : SSet.{u}), θ.hom ≫ T.ι = _
  have h₁ : T.ι ≫ pullback.snd _ _ =
      SSet.const (ComposableArrows.mk₀ unit) :=
    eq_const _ fun y ↦ (HigherToposTheory.mem_fullSubcategory_obj_zero _ y.1).1 y.2
  have h₂ : fiberInclusion r ≫ pullback.snd _ _ = SSet.const (ComposableArrows.mk₀ unit) :=
    fiberInclusion_snd r
  let i : nerveFiber r (FinitePointed.obj 1) ⟶ (T : SSet.{u}) :=
    Subcomplex.lift (fiberInclusion r) (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _
      fun y ↦ (ConcreteCategory.congr_hom (congr_app h₂ (op ⦋0⦌)) y :
        (pullback.snd r _).app _ ((fiberInclusion r).app _ y) = _))
  have hi : i ≫ T.ι = fiberInclusion r := Subcomplex.lift_ι _ _
  let j : (T : SSet.{u}) ⟶
        nerveFiber r (FinitePointed.obj 1) :=
    pullback.lift (T.ι ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
      exact (SSet.const_comp _ _).trans
        ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.comp_const _ _).symm))
  have hj : j ≫ nerveFiberι r _ = T.ι ≫ pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have hj' : j ≫ fiberInclusion r = T.ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, fiberInclusion_fst, hj]
    · rw [Category.assoc, h₂, h₁]
      exact SSet.comp_const _ _
  refine ⟨⟨i, j, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _), ?_⟩, hi⟩
  · rw [Category.assoc]
    change i ≫ j ≫ nerveFiberι r _ = _
    rw [hj, reassoc_of% hi, fiberInclusion_fst, Category.id_comp]
  · rw [← cancel_mono T.ι, Category.assoc, hi, hj', Category.id_comp]

private theorem mono_nerveFiberι {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u})
    (M : FinitePointed.{u}) : Mono (nerveFiberι q M) := by
  have : Mono (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  infer_instance

/-- The ordinary element of `⟨1⟩` gives an isomorphism from the fiber over `⟨1⟩` to `C`. -/
instance isIso_fiberProjection_one (C : SSet.{u}) :
    IsIso (fiberProjection C (FinitePointed.obj 1) ⟨0⟩) := by
  have h (j : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) : j = ⟨(0 : Fin 1)⟩ :=
    ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  have : IsIso (Pi.π (fun _ : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity) ↦ C) ⟨0⟩) := by
    refine ⟨Pi.lift fun _ ↦ 𝟙 C, Pi.hom_ext _ _ fun j ↦ ?_, by simp⟩
    obtain rfl := h j
    simp
  rw [← fiberIsoProduct_hom_π]
  infer_instance

variable [O.Quasicategory] [C.Quasicategory]

/-- Let `r` be a unital ∞-operad. Restriction to the fibers over `⟨1⟩` is an equivalence from the
algebras over `r` in the family of diagrams in `C` to the functors between these fibers. -/
theorem isCategoricalEquivalence_restriction_family (hr : IsInfinityOperad r)
    (h₀ : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial O x)
    {R : (algebraSubcomplex r (family C).hom : SSet.{u}) ⟶
      (ihom (nerveFiber r (FinitePointed.obj 1))).obj
        (nerveFiber (family C).hom (FinitePointed.obj 1))}
    (hR : R ≫ (ihom (nerveFiber r (FinitePointed.obj 1))).map
      (nerveFiberι (family C).hom (FinitePointed.obj 1)) = (algebraSubcomplex r (family C).hom).ι ≫
        pullback.fst _ _ ≫ (pre (nerveFiberι r (FinitePointed.obj 1))).app (family C).left) :
    IsCategoricalEquivalence R := by
  let W := pullback r (nerveMap projection)
  let P : ObjectProperty W.HomotopyCategory := overUnit (pullback.snd r (nerveMap projection))
  have sq := IsPullback.of_hasPullback r (nerveMap projection.{u})
  have := mono_nerveFiberι (family C).hom (FinitePointed.obj 1)
  have hr' := (isCategoricalEquivalence_iff_categoricalEquivalences R).2
  -- The algebras are the functors that invert colocalizing edges.
  obtain ⟨Ψ, hΨ, hΨ'⟩ : ∃ Ψ : (algebraSubcomplex r (family C).hom : SSet.{u}) ⟶
      (functorSubcategory W C (InvertsColocalizing P) : SSet.{u}),
      Ψ ≫ (functorSubcategory W C (InvertsColocalizing P)).ι =
        (algebraSubcomplex r (family C).hom).ι ≫ toDiagrams r C ∧ categoricalEquivalences Ψ := by
    have hP (x : (overMappingSpace (Over.mk r) (family C)) _⦋0⦌) :
        operadMapProperty r (family C).hom (HomotopyCategory.mk x) ↔
          InvertsColocalizing P ((functionSpaceVertexEquiv W C).symm
            ((toDiagrams r C).app (op ⦋0⦌) x)) := by
      refine (isOperadMap_iff_invertsColocalizing hr h₀
        (overMappingSpaceVertexEquiv (Over.mk r) (family C) x)).trans ?_
      rw [← functionSpaceVertexEquiv_symm_toDiagrams]
    have hP' (y : ((ihom W).obj C) _⦋0⦌) :
        InvertsColocalizing P ((functionSpaceVertexEquiv W C).symm y) ↔
          operadMapProperty r (family C).hom
            (HomotopyCategory.mk ((inv (toDiagrams r C)).app (op ⦋0⦌) y)) := by
      rw [hP, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
      rfl
    exact ⟨_, Subcomplex.lift_ι _ _,
      HigherToposTheory.AccessibleLocalization.categoricalEquivalences_fullSubcategory_of_iff
        (operadMapProperty r (family C).hom)
        (fun z ↦ InvertsColocalizing P ((functionSpaceVertexEquiv W C).symm
          (HomotopyCategory.objEquiv z))) (toDiagrams r C)
        (categoricalEquivalences.of_isIso _) hP fun {y₁ y₂} ⟨i⟩ ↦
          (hP' y₁).trans (((operadMapProperty r (family C).hom).prop_iff_of_iso
            ((mapHomotopyCategory (inv (toDiagrams r C))).mapIso i)).trans (hP' y₂).symm)⟩
  -- Functors that invert colocalizing edges are determined by their restriction.
  have h₁ := isCategoricalEquivalence_restrict_invertsColocalizing (K := C) (P := P) fun w ↦ by
    obtain ⟨A, d, e, s, he, -, -, hs⟩ := hr.exists_edge_isColocalizing h₀ sq w
    exact ⟨d, s, he.target, hs⟩
  obtain ⟨θ, hθ⟩ := exists_iso_overUnit r
  obtain ⟨R₀, hR₀⟩ := exists_restriction_nerveFiber r (family C).hom (FinitePointed.obj 1)
  have hR' : R = (algebraSubcomplex r (family C).hom).ι ≫ R₀ := by
    rw [← cancel_mono ((ihom _).map (nerveFiberι (family C).hom (FinitePointed.obj 1))), hR,
      Category.assoc, hR₀]
  have h₂ : R ≫ (ihom _).map (fiberProjection C (FinitePointed.obj 1) ⟨0⟩) =
      Ψ ≫ ((functorSubcategory W C (InvertsColocalizing P)).ι ≫
        (pre (fullSubcategory W P).ι).app C) ≫ (pre θ.hom).app C := by
    rw [hR', Category.assoc, comp_map_fiberProjection r C _ _ (fiberInclusion_snd r)
      (hR₀.trans (by rw [fiberInclusion_fst]; rfl))]
    rw [Category.assoc, reassoc_of% hΨ, ← NatTrans.comp_app, ← pre_map, hθ]
  refine hr' (MorphismProperty.of_postcomp _ _ _ (categoricalEquivalences.of_isIso
    ((ihom _).map (fiberProjection C (FinitePointed.obj 1) ⟨0⟩))) ?_)
  rw [h₂]
  have : IsIso ((pre θ.hom).app C) :=
    inferInstanceAs (IsIso ((internalHom.map θ.hom.op).app C))
  exact MorphismProperty.comp_mem _ _ _ hΨ' (MorphismProperty.comp_mem _ _ _
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 h₁)
      (categoricalEquivalences.of_isIso _))

/-- Let `r` be a unital ∞-operad, and let `q` be an ∞-operad with an equivalence to an object `q'`
over the nerve of finite pointed sets that classifies diagrams in a quasicategory `C`. Then
restriction to the fibers over `⟨1⟩` is an equivalence from the algebras over `r` in `q` to the
functors between these fibers. -/
theorem exists_isCategoricalEquivalence_restriction (hr : IsInfinityOperad r)
    (h₀ : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial O x) {X Y : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}
    (hq : IsInfinityOperad q) {q' : Y ⟶ FinitePointed.nerve.{u}}
    (e : ∀ K : Over FinitePointed.nerve.{u},
      (K ⟶ Over.mk q') ≃ (pullback K.hom (nerveMap projection) ⟶ C))
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk q'),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g)
    {F : X ⟶ Y} (hF : F ≫ q' = q) (h : IsCategoricalEquivalence F) :
    ∃ R : (algebraSubcomplex r q : SSet.{u}) ⟶
        (ihom (nerveFiber r (FinitePointed.obj 1))).obj (nerveFiber q (FinitePointed.obj 1)),
      R ≫ (ihom (nerveFiber r (FinitePointed.obj 1))).map (nerveFiberι q (FinitePointed.obj 1)) =
        (algebraSubcomplex r q).ι ≫ pullback.fst _ _ ≫
          (pre (nerveFiberι r (FinitePointed.obj 1))).app X ∧ IsCategoricalEquivalence R := by
  obtain ⟨θ, -⟩ := exists_iso_family e he
  obtain ⟨R, hR⟩ := exists_restriction_nerveFiber r q (FinitePointed.obj 1)
  obtain ⟨R', hR'⟩ := exists_restriction_nerveFiber r (family C).hom (FinitePointed.obj 1)
  have h₁ : ((algebraSubcomplex r q).ι ≫ R) ≫ _ = _ :=
    (Category.assoc _ _ _).trans (congrArg ((algebraSubcomplex r q).ι ≫ ·) hR)
  have h₂ : ((algebraSubcomplex r (family C).hom).ι ≫ R') ≫ _ = _ :=
    (Category.assoc _ _ _).trans (congrArg ((algebraSubcomplex r (family C).hom).ι ≫ ·) hR')
  have hθ : θ.hom.left ≫ (family C).hom = q' := Over.w θ.hom
  exact ⟨_, h₁, isCategoricalEquivalence_restriction_of_equivalence r hq isInfinityOperad_family
    (F := F ≫ θ.hom.left) (by rw [Category.assoc, hθ, hF])
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).2 (MorphismProperty.comp_mem _ _ _
      ((isCategoricalEquivalence_iff_categoricalEquivalences F).1 h)
        (categoricalEquivalences.of_isIso _)))
    _ h₁ h₂ (isCategoricalEquivalence_restriction_family hr h₀ h₂)⟩

end HigherAlgebra.Operad.CoproductDiagrams
