module

public import HigherAlgebra.Operad.CoproductDiagrams
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherToposTheory.Chapter4.CoproductColimits
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Fibers of the family of coproduct diagrams

Lurie, Higher Algebra, September 18, 2017, Remark 2.4.3.2, p. 297.
The strict fiber of the constructed family is the product indexed by the
ordinary inputs. Its projections evaluate the universal diagram at the
corresponding vertices of the indexing nerve.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory
open scoped Simplicial

set_option autoImplicit false

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed.ChosenInput (projection)

private abbrev Input (M : FinitePointed.{u}) := ULift.{u} (Fin M.arity)

private def inputObject (M : FinitePointed.{u}) (i : Input M) :
    projection.Fiber M :=
  ⟨⟨M, i⟩, rfl⟩

private def inputFunctor (M : FinitePointed.{u}) :
    Discrete (Input M) ⥤ projection.Fiber M :=
  Discrete.functor (inputObject M)

private theorem inputFunctor_bijective (M : FinitePointed.{u}) :
    Function.Bijective (inputFunctor M).obj := by
  let e : Discrete (Input M) ≃ projection.Fiber M :=
    { toFun := (inputFunctor M).obj
      invFun := fun x ↦ by
        rcases x with ⟨⟨N, i⟩, h⟩
        change N = M at h
        subst N
        exact ⟨i⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨N, i⟩, h⟩
        change N = M at h
        subst N
        rfl }
  exact e.bijective

private theorem inputFunctor_map_base {M : FinitePointed.{u}}
    {i j : Discrete (Input M)} (f : (inputFunctor M).obj i ⟶ (inputFunctor M).obj j) :
    f.val.val = 𝟙 M := by
  exact (@IsHomLift.eq_of_isHomLift _ _ _ _ projection
    (inputObject M i.as).val (inputObject M j.as).val (𝟙 M) f.val f.property).symm

private theorem inputFunctor_objects_eq {M : FinitePointed.{u}}
    {i j : Discrete (Input M)} (f : (inputFunctor M).obj i ⟶ (inputFunctor M).obj j) :
    i = j := by
  have h := f.val.property
  change f.val.val.toFun (some i.as) = some j.as at h
  rw [inputFunctor_map_base f] at h
  exact Discrete.ext (Option.some.inj h)

private instance (M : FinitePointed.{u}) : (inputFunctor M).Full where
  map_surjective {i j} f := by
    cases inputFunctor_objects_eq f
    refine ⟨𝟙 _, ?_⟩
    rw [(inputFunctor M).map_id]
    apply Subtype.ext
    apply Subtype.ext
    exact (inputFunctor_map_base f).symm

private instance (M : FinitePointed.{u}) : (inputFunctor M).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The strict simplicial fiber of the actual chosen-input projection, with its
inclusion into the nerve of the indexing category. -/
private theorem exists_chosenInputFiberIso (M : FinitePointed.{u}) :
    ∃ e : nerve (Discrete (ULift.{u} (Fin M.arity))) ≅ nerveFiber (nerveMap projection) M,
      ∀ (n : SimplexCategoryᵒᵖ) (s : (nerve (Discrete (Input M))).obj n),
        (e.hom ≫ nerveFiberι _ M).app n s =
          s ⋙ inputFunctor M ⋙ Functor.Fiber.fiberInclusion :=
  exists_iso_nerveFiber (inputFunctor M) (inputFunctor_bijective M)

private noncomputable def chosenInputFiberIso (M : FinitePointed.{u}) :
    nerve (Discrete (Input M)) ≅ nerveFiber (nerveMap projection) M :=
  (exists_chosenInputFiberIso M).choose

private abbrev inputPoint (M : FinitePointed.{u}) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u} :=
  SSet.const (ComposableArrows.mk₀ M)

private abbrev constantBase (K : SSet.{u}) (M : FinitePointed.{u}) :
    K ⟶ FinitePointed.nerve.{u} :=
  stdSimplex.isTerminalObj₀.from K ≫ inputPoint M

private noncomputable abbrev parameter (K : SSet.{u}) (M : FinitePointed.{u}) : SSet.{u} :=
  pullback (constantBase K M) (nerveMap projection)

open CartesianMonoidalCategory (fst snd lift hom_ext)

private theorem parameter_isPullback (K : SSet.{u}) (M : FinitePointed.{u}) :
    IsPullback
      (fst K (nerveFiber (nerveMap projection) M))
      (snd K (nerveFiber (nerveMap projection) M) ≫ nerveFiberι _ M)
      (constantBase K M) (nerveMap projection) := by
  let p := nerveMap projection.{u}
  let W := nerveFiber p M
  let t := stdSimplex.isTerminalObj₀.from K
  have h : IsPullback (fst K W) (snd K W) t (pullback.snd p (inputPoint M)) :=
    IsPullback.of_isLimit (isPullbackOfIsTerminalIsProduct t (pullback.snd p (inputPoint M))
      (fst K W) (snd K W) stdSimplex.isTerminalObj₀
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct K W))
  exact (h.flip.paste_horiz (IsPullback.of_hasPullback p (inputPoint M))).flip

private noncomputable def parameterIso (K : SSet.{u}) (M : FinitePointed.{u}) :
    K ⊗ nerveFiber (nerveMap projection) M ≅ parameter K M :=
  (parameter_isPullback K M).isoPullback

@[reassoc (attr := simp)]
private theorem parameterIso_hom_fst (K : SSet.{u}) (M : FinitePointed.{u}) :
    (parameterIso K M).hom ≫ pullback.fst _ _ = fst K (nerveFiber (nerveMap projection) M) :=
  (parameter_isPullback K M).isoPullback_hom_fst

@[reassoc (attr := simp)]
private theorem parameterIso_hom_snd (K : SSet.{u}) (M : FinitePointed.{u}) :
    (parameterIso K M).hom ≫ pullback.snd _ _ =
      snd K (nerveFiber (nerveMap projection) M) ≫ nerveFiberι _ M :=
  (parameter_isPullback K M).isoPullback_hom_snd

private noncomputable def tensorPointIso (K : SSet.{u}) : K ⊗ (Δ[0] : SSet.{u}) ≅ K where
  hom := fst _ _
  inv := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := CartesianMonoidalCategory.lift_fst _ _

open HigherToposTheory (discreteNerveVertex discreteNerveIsoCoproduct)

private noncomputable def chosenInputLeg (M : FinitePointed.{u}) (i : Input M) :
    (Δ[0] : SSet.{u}) ⟶ nerveFiber (nerveMap projection) M :=
  discreteNerveVertex (Input M) i ≫ (chosenInputFiberIso M).hom

/-- The vertex of the indexing nerve associated to the actual pointed set and ordinary input. -/
@[expose] def chosenInputVertex (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    (nerve FinitePointed.ChosenInput.{u}) _⦋0⦌ :=
  ComposableArrows.mk₀ (C := FinitePointed.ChosenInput.{u}) ⟨M, i⟩

@[simp]
theorem chosenInputVertex_obj (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    (chosenInputVertex M i).obj 0 = ⟨M, i⟩ :=
  rfl

@[reassoc]
private theorem chosenInputLeg_ι (M : FinitePointed.{u}) (i : Input M) :
    chosenInputLeg M i ≫ nerveFiberι _ M =
      SSet.const (chosenInputVertex M i) := by
  apply SSet.yonedaEquiv.injective
  rw [chosenInputLeg, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hv : SSet.yonedaEquiv (discreteNerveVertex (Input M) i) =
      ComposableArrows.mk₀ (⟨i⟩ : Discrete (Input M)) := Equiv.apply_symm_apply _ _
  rw [hv]
  exact ((exists_chosenInputFiberIso M).choose_spec (op ⦋0⦌) _).trans
    (ComposableArrows.ext₀ rfl)

private noncomputable def chosenInputCofan (M : FinitePointed.{u}) :
    Cofan (fun _ : Input M ↦ (Δ[0] : SSet.{u})) :=
  Cofan.mk _ (chosenInputLeg M)

private noncomputable def chosenInputCofanIsColimit (M : FinitePointed.{u}) :
    IsColimit (chosenInputCofan M) :=
  IsColimit.ofIsoColimit (coproductIsCoproduct _)
    (Cofan.ext ((discreteNerveIsoCoproduct (Input M)).symm ≪≫ chosenInputFiberIso M)
      (fun i ↦ by
        simp only [chosenInputCofan, cofan_mk_inj, Iso.trans_hom, Iso.symm_hom, chosenInputLeg]
        rw [← Category.assoc, HigherToposTheory.discreteNerveIsoCoproduct_inv_comp_ι]))

private noncomputable def parameterLeg (K : SSet.{u}) (M : FinitePointed.{u}) (i : Input M) :
    K ⟶ parameter K M :=
  (tensorPointIso K).inv ≫ K ◁ chosenInputLeg M i ≫ (parameterIso K M).hom

@[reassoc (attr := simp)]
private theorem parameterLeg_fst (K : SSet.{u}) (M : FinitePointed.{u}) (i : Input M) :
    parameterLeg K M i ≫ pullback.fst _ _ = 𝟙 K := by
  simp [parameterLeg, tensorPointIso]

@[reassoc (attr := simp)]
private theorem parameterLeg_snd (K : SSet.{u}) (M : FinitePointed.{u}) (i : Input M) :
    parameterLeg K M i ≫ pullback.snd _ _ =
      stdSimplex.isTerminalObj₀.from K ≫ chosenInputLeg M i ≫ nerveFiberι _ M := by
  simp [parameterLeg, tensorPointIso]

private noncomputable def parameterCofanIsColimit (K : SSet.{u}) (M : FinitePointed.{u}) :
    IsColimit (Cofan.mk (parameter K M) (parameterLeg K M)) := by
  let F := tensorLeft K
  let mapped := F.mapCocone (chosenInputCofan M)
  let shape : Discrete.functor (fun _ : Input M ↦ K) ≅
      Discrete.functor (fun _ : Input M ↦ (Δ[0] : SSet.{u})) ⋙ F :=
    Discrete.natIso (fun _ ↦ (tensorPointIso K).symm)
  let h := (IsColimit.precomposeHomEquiv shape mapped).symm
    (isColimitOfPreserves F (chosenInputCofanIsColimit M))
  exact h.ofIsoColimit (Cofan.ext (parameterIso K M) (fun i ↦ by
    change ((tensorPointIso K).inv ≫ K ◁ chosenInputLeg M i) ≫
      (parameterIso K M).hom = parameterLeg K M i
    simp [parameterLeg]))

private noncomputable def parameterMap {K L : SSet.{u}} (M : FinitePointed.{u}) (g : K ⟶ L) :
    Over.mk (constantBase K M) ⟶ Over.mk (constantBase L M) :=
  Over.homMk g (by
    change g ≫ stdSimplex.isTerminalObj₀.from L ≫ inputPoint M =
      stdSimplex.isTerminalObj₀.from K ≫ inputPoint M
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (g ≫ stdSimplex.isTerminalObj₀.from L) (stdSimplex.isTerminalObj₀.from K)])

private theorem parameterLeg_restrict {K L : SSet.{u}} (M : FinitePointed.{u})
    (g : K ⟶ L) (i : Input M) :
    parameterLeg K M i ≫ restrict (parameterMap M g) = g ≫ parameterLeg L M i := by
  apply pullback.hom_ext
  · simp [restrict, parameterMap, Category.assoc]
  · simp only [Category.assoc, restrict, pullback.lift_snd, parameterLeg_snd]
    rw [← Category.assoc g, stdSimplex.isTerminalObj₀.hom_ext
      (g ≫ stdSimplex.isTerminalObj₀.from L) (stdSimplex.isTerminalObj₀.from K)]

private noncomputable abbrev Fiber (C : SSet.{u}) (M : FinitePointed.{u}) :=
  nerveFiber (family C).hom M

private noncomputable def fiberOverEquiv (K C : SSet.{u}) (M : FinitePointed.{u}) :
    (K ⟶ Fiber C M) ≃ (Over.mk (constantBase K M) ⟶ family C) where
  toFun g := Over.homMk (g ≫ nerveFiberι (family C).hom M) (by
    change (g ≫ pullback.fst _ _) ≫ (family C).hom = constantBase K M
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ inputPoint M) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  invFun g := pullback.lift g.left (stdSimplex.isTerminalObj₀.from K) (Over.w g)
  left_inv g := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv g := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

private noncomputable def fiberDiagramEquiv (K C : SSet.{u}) (M : FinitePointed.{u}) :
    (K ⟶ Fiber C M) ≃ (parameter K M ⟶ C) :=
  (fiberOverEquiv K C M).trans (classify (constantBase K M) C)

private theorem fiberDiagramEquiv_precomp {K L C : SSet.{u}} (M : FinitePointed.{u})
    (g : K ⟶ L) (f : L ⟶ Fiber C M) :
    fiberDiagramEquiv K C M (g ≫ f) =
      restrict (parameterMap M g) ≫ fiberDiagramEquiv L C M f := by
  change classify _ _ (fiberOverEquiv K C M (g ≫ f)) =
    restrict (parameterMap M g) ≫ classify _ _ (fiberOverEquiv L C M f)
  have h : fiberOverEquiv K C M (g ≫ f) =
      parameterMap M g ≫ fiberOverEquiv L C M f := by
    apply Over.OverMorphism.ext
    exact Category.assoc _ _ _
  rw [h, classify_precomp]

/-- Evaluate the actual diagram in the strict fiber at the specified ordinary input. -/
noncomputable def fiberProjection (C : SSet.{u}) (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) : nerveFiber (family C).hom M ⟶ C :=
  parameterLeg (Fiber C M) M i ≫ fiberDiagramEquiv (Fiber C M) C M (𝟙 _)

/-- Insert the specified input into the pullback carrying the universal diagram. -/
noncomputable def fiberInput (C : SSet.{u}) (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) :
    nerveFiber (family C).hom M ⟶ pullback (family C).hom (nerveMap projection) :=
  parameterLeg (Fiber C M) M i ≫ restrict (fiberOverEquiv (Fiber C M) C M (𝟙 _))

@[reassoc (attr := simp)]
theorem fiberInput_fst (C : SSet.{u}) (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) :
    fiberInput C M i ≫ pullback.fst _ _ = nerveFiberι (family C).hom M := by
  simp [fiberInput, restrict, fiberOverEquiv, Category.assoc]

@[reassoc (attr := simp)]
theorem fiberInput_snd (C : SSet.{u}) (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) :
    fiberInput C M i ≫ pullback.snd _ _ = SSet.const (chosenInputVertex M i) := by
  simp only [fiberInput, Category.assoc, restrict, pullback.lift_snd, parameterLeg_snd,
    chosenInputLeg_ι, SSet.comp_const]

theorem fiberProjection_eq_evaluation (C : SSet.{u}) (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) :
    fiberProjection C M i = fiberInput C M i ≫ evaluation C := by
  let F := fiberOverEquiv (Fiber C M) C M (𝟙 (Fiber C M))
  change parameterLeg (Fiber C M) M i ≫ classify _ _ F =
    (parameterLeg (Fiber C M) M i ≫ restrict (l := (family C).hom) F) ≫ evaluation C
  exact (congrArg (parameterLeg (Fiber C M) M i ≫ ·) (classify_eq_restrict F)).trans
    (Category.assoc _ _ _).symm

private theorem fiberProjection_comp {K C : SSet.{u}} (M : FinitePointed.{u})
    (g : K ⟶ Fiber C M) (i : Input M) :
    parameterLeg K M i ≫ fiberDiagramEquiv K C M g = g ≫ fiberProjection C M i := by
  have h := fiberDiagramEquiv_precomp M g (𝟙 (Fiber C M))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc, parameterLeg_restrict]
  simp [fiberProjection, Category.assoc]

/-- The projections of the strict fiber form the product cone indexed by the ordinary inputs.
The empty set gives a terminal object. -/
noncomputable def fiberProductIsLimit (C : SSet.{u}) (M : FinitePointed.{u}) :
    IsLimit (Fan.mk (nerveFiber (family C).hom M) (fiberProjection C M)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ (fiberDiagramEquiv s.pt C M).symm
    (Cofan.IsColimit.desc (parameterCofanIsColimit s.pt M) s.proj)) ?_ ?_
  · intro s i
    change (fiberDiagramEquiv s.pt C M).symm _ ≫ fiberProjection C M i = s.proj i
    rw [← fiberProjection_comp, Equiv.apply_symm_apply]
    exact Cofan.IsColimit.fac (parameterCofanIsColimit s.pt M) s.proj i
  · intro s g hg
    apply (fiberDiagramEquiv s.pt C M).injective
    rw [Equiv.apply_symm_apply]
    apply (parameterCofanIsColimit s.pt M).hom_ext
    intro ⟨i⟩
    change parameterLeg s.pt M i ≫ fiberDiagramEquiv s.pt C M g =
      parameterLeg s.pt M i ≫ Cofan.IsColimit.desc (parameterCofanIsColimit s.pt M) s.proj
    rw [fiberProjection_comp]
    exact (hg i).trans (Cofan.IsColimit.fac (parameterCofanIsColimit s.pt M) s.proj i).symm

/-- HA Remark 2.4.3.2. The strict fiber of the constructed family is the indicated
finite product as a simplicial set, for every simplicial set of values. -/
noncomputable def fiberIsoProduct (C : SSet.{u}) (M : FinitePointed.{u}) :
    nerveFiber (family C).hom M ≅ ∏ᶜ (fun _ : ULift.{u} (Fin M.arity) ↦ C) :=
  (fiberProductIsLimit C M).conePointUniqueUpToIso (productIsProduct _)

@[reassoc (attr := simp)]
theorem fiberIsoProduct_hom_π (C : SSet.{u}) (M : FinitePointed.{u})
    (i : ULift.{u} (Fin M.arity)) :
    (fiberIsoProduct C M).hom ≫ Pi.π (fun _ : ULift.{u} (Fin M.arity) ↦ C) i =
      fiberProjection C M i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (fiberProductIsLimit C M) (productIsProduct _) ⟨i⟩

end HigherAlgebra.Operad.CoproductDiagrams
