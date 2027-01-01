module

public import HASpec.Ch04.S07.S03.I012
import HigherAlgebra.Module.OrderedInputs
import HigherAlgebra.Module.LeftModuleObjects
import HigherAlgebra.Nerve.Cones
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.Module.ForgetfulFibration
import HigherAlgebra.Operad.AlgebraLimits.Restriction
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Module.LeftModuleReflection
import all HABook.Ch07.S01.S01.I004
import HigherAlgebra.Operad.RelativeAlgebras
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Limits.SplitSimplicialColimits
import HigherAlgebra.Module.AbsoluteColimits
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Split simplicial colimits of left modules

The proof of HA 4.7.3.12 uses the absolute realization of the underlying split
simplicial object. We compute the lift pointwise on sections in the fixed-algebra
model. This implements the argument on pp. 687–688 directly, without passing
through a separate A∞ presentation.

Two generic comparison lemmas from the proof file for 7.1.1.4 transport relative
algebra objects and their evaluation along isomorphisms. They use no stability
hypotheses or conclusion. All comparisons here concern the original action and
its original algebra.
-/

section

/-!
## Two presentations of the associative and left module operads

The list presentations used in HA 4.7.3 and the fiber orders used in HA 4.2.3 have
isomorphic nerves over finite pointed sets. The isomorphisms commute with the
inclusion of the algebra color and send the module vertex to the module vertex.
-/

open CategoryTheory Limits HigherAlgebra HASpec.BarrBeck Opposite SSet
open FiberOrderedOperators.Hom
open scoped Simplicial

universe u

namespace OperatorModels

noncomputable section

def arity (X : AssocObj.{u}) : FiberOrderedOperators.{u} := ⟨X.base.arity⟩

section Assoc

variable {X Y Z : AssocObj.{u}}

def toLists (f : arity X ⟶ arity Y) : X ⟶ Y :=
  ⟨(f.1, f.orderedFiberList), f.nodup_orderedFiberList, fun _ _ ↦ mem_orderedFiberList⟩

theorem lists_unique (g : X ⟶ Y) : ∃! f : arity X ⟶ arity Y, toLists f = g := by
  have h := existsUnique_of_lists (S := arity X) (T := arity Y) g.1.1 g.1.2 g.2.1 g.2.2
  obtain ⟨f, ⟨hf, hl⟩, hu⟩ := h
  refine ⟨f, Subtype.ext (Prod.ext hf (funext hl)), fun f' h' ↦ hu f' ?_⟩
  exact ⟨congrArg (fun t : X ⟶ Y ↦ t.1.1) h', fun j ↦
    congrArg (fun t : X ⟶ Y ↦ t.1.2 j) h'⟩

theorem toLists_injective : Function.Injective (toLists (X := X) (Y := Y)) :=
  fun _ g h ↦ (lists_unique (toLists g)).unique h rfl

def toOrders (g : X ⟶ Y) : arity X ⟶ arity Y :=
  (lists_unique g).exists.choose

theorem toLists_toOrders (g : X ⟶ Y) : toLists (toOrders g) = g :=
  (lists_unique g).exists.choose_spec

theorem toOrders_toLists (f : arity X ⟶ arity Y) : toOrders (toLists f) = f :=
  toLists_injective (toLists_toOrders _)

theorem toLists_id (X : AssocObj.{u}) : toLists (𝟙 (arity X)) = 𝟙 X :=
  Subtype.ext (Prod.ext rfl (funext fun j ↦ orderedFiberList_id (S := arity X) j))

theorem toLists_comp (f : arity X ⟶ arity Y) (g : arity Y ⟶ arity Z) :
    toLists (f ≫ g) = toLists f ≫ toLists g :=
  Subtype.ext (Prod.ext rfl (funext fun k ↦ orderedFiberList_comp f g k))

def compareAssoc : AssocObj.{u} ⥤ FiberOrderedOperators.{u} where
  obj := arity
  map := toOrders
  map_id X := toLists_injective ((toLists_toOrders _).trans (toLists_id X).symm)
  map_comp f g := by
    apply toLists_injective
    rw [toLists_comp, toLists_toOrders, toLists_toOrders, toLists_toOrders]

instance : compareAssoc.{u}.Faithful where
  map_injective {_ _} {f g} h :=
    (toLists_toOrders f).symm.trans ((congrArg toLists h).trans (toLists_toOrders g))

instance : compareAssoc.{u}.Full where
  map_surjective f := ⟨toLists f, toOrders_toLists f⟩

theorem compareAssoc_bijective : Function.Bijective compareAssoc.{u}.obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun n ↦ ⟨FinitePointed.obj n.down⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem compareAssoc_projection : compareAssoc.{u} ⋙ FiberOrderedOperators.projection = assocForget := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro X Y f
  exact congrArg (fun t : X ⟶ Y ↦ t.1.1) (toLists_toOrders f)

end Assoc

section LM

/-- The two constant colors give the empty and universal subsets definitionally. -/
def color (b : Bool) : Prop := if b then True else False

theorem color_iff (b : Bool) : color b ↔ b = true := by cases b <;> simp [color]

abbrev orderedObj (X : LMObj.{u}) : LeftModuleOperators.{u} :=
  ⟨arity (lmToAssoc.obj X), {i | color (X.isModule i)}⟩

def valid (X Y : LMObj.{u}) (g : lmToAssoc.obj X ⟶ lmToAssoc.obj Y) : Prop :=
  (∀ i j, X.isModule i = true → g.1.1.toFun (some i) = some j → Y.isModule j = true) ∧
  ∀ j, Y.isModule j = true →
    ∃ es m, g.1.2 j = es ++ [m] ∧ (∀ i ∈ es, X.isModule i = false) ∧ X.isModule m = true

variable {X Y : LMObj.{u}}

theorem operation_iff (f : arity (lmToAssoc.obj X) ⟶ arity (lmToAssoc.obj Y)) :
    LeftModuleOperators.IsOperation (orderedObj X) (orderedObj Y) f ↔ valid X Y (toLists f) := by
  rw [LeftModuleOperators.isOperation_iff_orderedFiberList]
  simp only [orderedObj, Set.mem_ofPred_eq, color_iff, Bool.not_eq_true, toLists, valid]
  exact and_congr_left' ⟨fun h i j hi ↦ h i hi j, fun h i hi j ↦ h i j hi⟩

def compareLM : LMObj.{u} ⥤ LeftModuleOperators.{u} where
  obj := orderedObj
  map {X Y} g := ⟨compareAssoc.map (lmToAssoc.map g), by
    apply (operation_iff (X := X) (Y := Y) (toOrders (lmToAssoc.map g))).2
    rw [toLists_toOrders]
    exact g.2⟩
  map_id X := Subtype.ext ((lmToAssoc ⋙ compareAssoc).map_id X)
  map_comp f g := Subtype.ext ((lmToAssoc ⋙ compareAssoc).map_comp f g)

instance : compareLM.{u}.Faithful where
  map_injective {X Y} {f g} h := by
    have e : compareAssoc.map (lmToAssoc.map f) = compareAssoc.map (lmToAssoc.map g) :=
      congrArg Subtype.val h
    exact Subtype.ext (compareAssoc.map_injective e)

instance : compareLM.{u}.Full where
  map_surjective {X Y} f :=
    ⟨⟨toLists f.1, (operation_iff (X := X) (Y := Y) f.1).1 f.2⟩,
      Subtype.ext (toOrders_toLists (X := lmToAssoc.obj X) (Y := lmToAssoc.obj Y) f.1)⟩

theorem compareLM_bijective : Function.Bijective compareLM.{u}.obj := by
  classical
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ ⟨FinitePointed.obj x.1.down, fun i ↦ decide (i ∈ x.2)⟩, ?_, ?_⟩
  · intro X
    change (⟨X.base, fun i ↦ decide (color (X.isModule i))⟩ : LMObj) = X
    congr 1
    funext i
    simp [color_iff]
  · intro X
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i
    exact (color_iff _).trans decide_eq_true_iff

theorem compareLM_forget : compareLM.{u} ⋙ LeftModuleOperators.toFiberOrderedOperators =
    lmToAssoc ⋙ compareAssoc := rfl

theorem compareLM_projection : compareLM.{u} ⋙ LeftModuleOperators.projection = lmForget := by
  change lmToAssoc ⋙ compareAssoc ⋙ FiberOrderedOperators.projection = _
  rw [compareAssoc_projection]
  rfl

theorem compareLM_inclusion : assocToLM.{u} ⋙ compareLM =
    compareAssoc ⋙ LeftModuleOperators.ofAssociative := rfl

theorem compareLM_module : compareLM.obj objM.{u} = LeftModuleOperators.moduleColor := rfl

end LM

instance : IsIso (nerveMap compareAssoc.{u}) :=
  HigherAlgebra.Nerve.isIso_nerveMap _ compareAssoc_bijective

instance : IsIso (nerveMap compareLM.{u}) :=
  HigherAlgebra.Nerve.isIso_nerveMap _ compareLM_bijective

def assocIso : Assoc.{u} ≅ nerve FiberOrderedOperators.{u} := asIso (nerveMap compareAssoc)
def lmIso : LM.{u} ≅ nerve LeftModuleOperators.{u} := asIso (nerveMap compareLM)

theorem assocIso_projection :
    assocIso.{u}.hom ≫ nerveMap FiberOrderedOperators.projection = assocMap := by
  change nerveMap (compareAssoc ⋙ FiberOrderedOperators.projection) = _
  rw [compareAssoc_projection]
  rfl

theorem lmIso_projection : lmIso.{u}.hom ≫ leftModuleOperad = lmMap := by
  change nerveMap (compareLM ⋙ LeftModuleOperators.projection) = _
  rw [compareLM_projection]
  rfl

theorem lmIso_inclusion :
    assocIncl.{u} ≫ lmIso.hom = assocIso.hom ≫ associativeInclusion := rfl

theorem lmIso_module : lmIso.{u}.hom.app (op ⦋0⦌) (nerveEquiv.symm objM) = moduleVertex :=
  ComposableArrows.ext₀ compareLM_module

section Fibers

open HigherToposTheory (IsCocartesianFibration isCocartesianFibration_of_isPullback)

variable {O : SSet.{u}} (q : O ⟶ LM.{u})

theorem isCocartesianFibration_iff :
    IsCocartesianFibration (q ≫ lmIso.hom) ↔ IsCocartesianFibration q := by
  constructor
  · exact isCocartesianFibration_of_isPullback (q := 𝟙 _) (g := lmIso.hom)
      (IsPullback.of_horiz_isIso ⟨by simp⟩)
  · exact isCocartesianFibration_of_isPullback (q := 𝟙 _) (g := lmIso.inv)
      (IsPullback.of_horiz_isIso ⟨by simp⟩)

/-- The fiber over the module color appearing in the statement of HA 4.7.3.12. -/
abbrev listFiber := pullback q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM)

def moduleFiberIso : listFiber q ≅ ModuleFiber (q ≫ lmIso.hom) :=
  asIso (pullback.map q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM)
    (q ≫ lmIso.hom) (SSet.const moduleVertex) (𝟙 _) (𝟙 _) lmIso.hom
    (Category.id_comp _).symm (by
      rw [Category.id_comp]
      exact (SSet.const_comp _ lmIso.hom).trans
        (congrArg (fun x ↦ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ nerve LeftModuleOperators))
          lmIso_module)))

theorem moduleFiberIso_fst :
    (moduleFiberIso q).hom ≫ pullback.fst (q ≫ lmIso.hom) (SSet.const moduleVertex) =
      pullback.fst q (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM) := by
  simp [moduleFiberIso]

end Fibers

end

end OperatorModels

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.LeftModuleOperators HASpec.BarrBeck
open HABook.LeftModulesProof
open HigherToposTheory (evalAtVertex)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace FixedAlgebraComparison

theorem pullbackChange {X X' A A' K Z : SSet.{u}} (e : X ≅ X')
    {r : X ⟶ A} {s : X' ⟶ A'} {a : K ⟶ A} {b : K ⟶ A'}
    (i : A ⟶ Z) (j : A' ⟶ Z) [Mono i] [Mono j]
    (hr : r ≫ i = e.hom ≫ s ≫ j) (ha : a ≫ i = b ≫ j) :
    ∃ k : pullback r a ≅ pullback s b,
      k.hom ≫ pullback.fst s b = pullback.fst r a ≫ e.hom := by
  let x := pullback.fst r a
  let y := pullback.snd r a
  have w : (x ≫ e.hom) ≫ s = y ≫ b := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, ← hr, Category.assoc, ← ha,
      ← Category.assoc]
    exact congrArg (· ≫ i) pullback.condition
  have h : IsPullback (x ≫ e.hom) y s b := by
    refine IsPullback.mk' w ?_ ?_
    · intro T f g hf hg
      apply pullback.hom_ext _ hg
      exact (cancel_mono e.hom).mp (by rw [Category.assoc, Category.assoc]; exact hf)
    · intro T f g h
      have h' : (f ≫ e.inv) ≫ r = g ≫ a := by
        rw [← cancel_mono i, Category.assoc, Category.assoc, hr, Iso.inv_hom_id_assoc,
          Category.assoc, ha, ← Category.assoc, h, Category.assoc]
      refine ⟨pullback.lift _ _ h', ?_, pullback.lift_snd _ _ _⟩
      unfold x
      rw [pullback.lift_fst_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨h.isoPullback, h.isoPullback_hom_fst⟩

end FixedAlgebraComparison

end

section

-- The formulas for the underlying maps of families need the defining equation
-- of overMappingSpaceHomEquiv, which is hidden behind the public interface.

/-!
# The two algebra subcomplexes for HA 4.7.3.12

The list presentation is kept fixed throughout. The two predicates select the
same vertices over LM. Restriction to the algebra and evaluation at the module
color are given by the usual maps of internal homs in every simplicial degree.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift isTerminalTensorUnit)
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (fullSubcategory overMappingSpaceVertexEquiv overMappingSpaceHomEquiv
  evalAtVertex comp_evalAtVertex)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open HASpec.BarrBeck
open scoped Simplicial

universe u

namespace LeftActionAlgebras

variable {P X : SSet.{u}} (α : P ⟶ LM.{u}) (q : X ⟶ LM.{u})

theorem overMap_eq (F : (FunOver α q) _⦋0⦌) :
    overMap F = (overMappingSpaceVertexEquiv (Over.mk α) (Over.mk q) F).left := by
  unfold overMap
  rfl

theorem algOver_eq : AlgOver lmMap α q = relativeAlgebraSubcomplex lmMap α q := by
  unfold AlgOver relativeAlgebraSubcomplex mapsOverSubcomplex
  apply congrArg (fullSubcategory (FunOver α q))
  funext F
  rw [overMap_eq]
  rfl

noncomputable def algIso :
    (AlgOver lmMap α q : SSet.{u}) ≅ (relativeAlgebraSubcomplex lmMap α q : SSet.{u}) :=
  Subcomplex.eqToIso (algOver_eq α q)

theorem algIso_ι :
    (algIso α q).hom ≫ (relativeAlgebraSubcomplex lmMap α q).ι = (AlgOver lmMap α q).ι := by
  rw [algIso, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]

theorem restrictToAlg_fst :
    restrictToAlg q ≫ pullback.fst ((ihom Assoc).map q) (functionSpaceDiagramPoint assocIncl) =
      (AlgOver lmMap (𝟙 LM) q).ι ≫
        pullback.fst ((ihom LM).map q) (functionSpaceDiagramPoint (𝟙 LM)) ≫
          (pre assocIncl).app X := by
  rw [← Category.assoc]
  apply uncurry_injective
  rw [uncurry_pre_app]
  change (overMappingSpaceHomEquiv (Over.mk assocIncl) (Over.mk q) _ (restrictToAlg q)).val = _
  unfold restrictToAlg
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

private theorem atVertex {K : SSet.{u}} (k : K _⦋0⦌) (T : SSet.{u}) :
    let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
      stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
    (λ_ T).inv ≫ (e.inv ▷ T) ≫ ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ▷ T) =
      lift (SSet.const k) (𝟙 T) := by
  intro e
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

theorem forgetToFiber_fst :
    forgetToFiber q ≫ pullback.fst q
      (SSet.const (nerveEquiv.symm objM) : (Δ[0] : SSet.{u}) ⟶ LM.{u}) =
      (AlgOver lmMap (𝟙 LM) q).ι ≫
        pullback.fst ((ihom LM).map q) (functionSpaceDiagramPoint (𝟙 LM)) ≫
          evalAtVertex (K := LM) (nerveEquiv.symm objM) X := by
  erw [← Category.assoc, comp_evalAtVertex]
  unfold forgetToFiber
  dsimp only
  erw [pullback.lift_fst, ← Category.assoc, ← Category.assoc, Category.assoc _ (_ ▷ _), atVertex]

end LeftActionAlgebras

end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.LeftModuleOperators HASpec.BarrBeck
open HABook.LeftModulesProof OperatorModels LeftActionAlgebras
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace FixedAlgebraComparison

theorem algIncl {X P : SSet.{u}} (α : P ⟶ LM.{u}) (q : X ⟶ LM.{u}) :
    (algIso α q).hom ≫ relativeAlgebraInclusion lmMap α q =
      (AlgOver lmMap α q).ι ≫ pullback.fst ((ihom P).map q) (functionSpaceDiagramPoint α) := by
  unfold relativeAlgebraInclusion mapsOverInclusion
  erw [← Category.assoc, algIso_ι]

theorem fixedComparison {X : SSet.{u}} (q : X ⟶ LM.{u})
    (A : (AlgOver lmMap assocIncl q : SSet.{u}) _⦋0⦌) :
    let pointA : (Δ[0] : SSet.{u}) ⟶ FunOver assocIncl q :=
      SSet.const ((AlgOver lmMap assocIncl q).ι.app (op ⦋0⦌) A)
    let q' := q ≫ lmIso.hom
    ∃ (A' : (LeftModuleAlgebras q') _⦋0⦌)
      (k : pullback (restrictToAlg q) pointA ≅ LeftModulesOver q' A'),
      (pullback.fst (restrictToAlg q) pointA ≫ forgetToFiber q) ≫ (moduleFiberIso q).hom =
        k.hom ≫ underlyingModuleOver q' A' := by
  intro pointA q'
  obtain ⟨E, hE⟩ := exists_relativeIso (i := 𝟙 LM) (i' := 𝟙 _) (p := q) (p' := q')
    lmIso lmIso lmIso_projection (by simp) rfl
  obtain ⟨B, hB⟩ := exists_relativeIso (i := assocIncl) (i' := associativeInclusion)
    (p := q) (p' := q') lmIso assocIso lmIso_projection lmIso_inclusion.symm rfl
  let e := algIso (𝟙 LM) q ≪≫ E
  let R := (algIso assocIncl q ≪≫ B).hom.app (op ⦋0⦌) A
  let b : (Δ[0] : SSet.{u}) ⟶ LeftModuleAlgebras q' := SSet.const R
  let i : FunOver assocIncl q ⟶ (ihom Assoc).obj X :=
    pullback.fst ((ihom Assoc).map q) (functionSpaceDiagramPoint assocIncl)
  let j := B.inv ≫ relativeAlgebraInclusion lmMap assocIncl q
  have : Mono i := ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have : Mono j := by unfold j; infer_instance
  have hj : j = relativeAlgebraInclusion leftModuleOperad associativeInclusion q' ≫
      (pre assocIso.hom).app X := by
    unfold j
    rw [Iso.inv_comp_eq, reassoc_of% hB, ← NatTrans.comp_app, ← pre_map,
      Iso.hom_inv_id, pre_id, NatTrans.id_app, Category.comp_id]
  have hi : assocIso.hom ≫ associativeInclusion ≫ lmIso.inv = assocIncl := by
    rw [← Category.assoc, ← lmIso_inclusion, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr : restrictToAlg q ≫ i = e.hom ≫ forgetModule q' ≫ j := by
    unfold i e
    rw [restrictToAlg_fst, hj, ← Category.assoc (forgetModule q'), forgetModule_comp_inclusion,
      Iso.trans_hom, Category.assoc, Category.assoc, reassoc_of% hE,
      ← Category.assoc ((pre lmIso.inv).app X),
      ← NatTrans.comp_app, ← pre_map, ← NatTrans.comp_app, ← pre_map, hi,
      ← Category.assoc (algIso (𝟙 LM) q).hom, algIncl, Category.assoc]
  have ha : pointA ≫ i = b ≫ j := by
    have hA : (algIso assocIncl q ≪≫ B).hom ≫ j = (AlgOver lmMap assocIncl q).ι ≫ i := by
      unfold j
      rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
      exact algIncl assocIncl q
    unfold pointA b R
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg (fun t ↦ (SSet.const (t.app (op ⦋0⦌) A) :
      (Δ[0] : SSet.{u}) ⟶ (ihom Assoc).obj X)) hA.symm
  obtain ⟨k, hk⟩ := pullbackChange e (r := restrictToAlg q) (s := forgetModule q')
    (a := pointA) (b := b) i j hr ha
  refine ⟨R, k, ?_⟩
  have hm : forgetToFiber q ≫ (moduleFiberIso q).hom = e.hom ≫ underlyingModule q' := by
    apply pullback.hom_ext
    · unfold e
      erw [Category.assoc, moduleFiberIso_fst, forgetToFiber_fst, Category.assoc,
        underlyingModule_fst, Iso.trans_hom, Category.assoc, relativeIso_eval lmIso hE lmIso_module,
        ← Category.assoc, algIncl, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  erw [Category.assoc, hm, underlyingModuleOver, ← Category.assoc k.hom, hk, Category.assoc _ e.hom]

end FixedAlgebraComparison

end

section

/-!
# Split colimits of left modules in the fiber-ordered presentation

The splitting index in the statement marks the first point. Order reversal
identifies its ordinary simplices with those of the library construction.
-/

open CategoryTheory Opposite SSet HigherToposTheory HASpec.BarrBeck
open scoped Simplicial

universe u

namespace SplitRealization

/-- Change from the marked last point to the marked first point. -/
noncomputable def changeEndpoint : EndpointSimplexCategory ⥤ NegInfSimplexCategory where
  obj a := ⟨a.size⟩
  map {a b} f := ⟨⟨fun i ↦ (f.val i.rev).rev, fun i j hij ↦ by
    rw [Fin.rev_le_rev]
    exact f.val.monotone (by rwa [Fin.rev_le_rev])⟩, by
      change (f.val (0 : Fin (a.size + 1)).rev).rev = 0
      rw [Fin.rev_zero, f.property, Fin.rev_last]⟩
  map_id a := by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    exact Fin.rev_rev i
  map_comp {a b c} f g := by
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    change (g.val (f.val i.rev)).rev = (g.val (f.val i.rev).rev.rev).rev
    rw [Fin.rev_rev]

theorem ordinary :
    SimplexCategory.rev ⋙ EndpointSimplexCategory.ordinaryInclusion ⋙ changeEndpoint =
      NegInfSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro a b f
  change changeEndpoint.map (EndpointSimplexCategory.ordinaryInclusion.map
    (SimplexCategory.rev.map f)) = NegInfSimplexCategory.inclusion.map f
  apply Subtype.ext
  apply OrderHom.ext
  funext i
  change Fin (a.len + 1 + 1) at i
  induction i using Fin.cases with
  | zero => exact ((changeEndpoint.map
      (EndpointSimplexCategory.ordinaryInclusion.map (SimplexCategory.rev.map f))).property)
  | succ j =>
    change ((EndpointSimplexCategory.extendLast
      (Fin.castSuccOrderEmb.toOrderHom.comp (SimplexCategory.rev.map f).toOrderHom)).val
        j.succ.rev).rev = (f.toOrderHom j).succ
    rw [Fin.rev_succ, EndpointSimplexCategory.extendLast_castSucc]
    change ((SimplexCategory.rev.map f).toOrderHom j.rev).castSucc.rev = _
    rw [Fin.rev_castSucc, SimplexCategory.rev_map_apply, Fin.rev_rev, Fin.rev_rev]

end SplitRealization

end

section

open CategoryTheory Opposite SSet HigherToposTheory HASpec.BarrBeck
open scoped Simplicial

universe u

namespace SplitTransport

/-- Both colimits and preservation for diagrams whose image under `θ` is split. -/
def HasSplit {X M : SSet.{u}} (θ : X ⟶ M) : Prop :=
  let K := (simplexCategoryNerve.{u}).op
  let incl := simplicialJoinInl K (Δ[0] : SSet.{u})
  ∀ V : K ⟶ X,
    (∃ W : negInfIndex.{u} ⟶ M, negInfOrdinaryIncl ≫ W = V ≫ θ) →
    (∃ c : simplicialRightCone K ⟶ X, incl ≫ c = V ∧ IsColimitDiagram c) ∧
    (∃ d : simplicialRightCone K ⟶ M, incl ≫ d = V ≫ θ ∧ IsColimitDiagram d) ∧
    (∀ c : simplicialRightCone K ⟶ X, incl ≫ c = V →
      IsColimitDiagram c → IsColimitDiagram (c ≫ θ))

/-- Transport the splitting and the two colimit conclusions across a commuting
square whose horizontal functors are isomorphisms. -/
theorem transfer {X Y M N : SSet.{u}} (θ : X ⟶ M) (θ' : Y ⟶ N)
    (e : X ≅ Y) (d : M ≅ N) (w : θ ≫ d.hom = e.hom ≫ θ')
    (h : HasSplit θ') : HasSplit θ := by
  intro V hV
  obtain ⟨W, hW⟩ := hV
  have hw : (V ≫ θ) ≫ d.hom = (V ≫ e.hom) ≫ θ' := by
    rw [Category.assoc, w, Category.assoc]
  obtain ⟨⟨c, hc, hc'⟩, ⟨b, hb, hb'⟩, hp⟩ :=
    h (V ≫ e.hom) ⟨W ≫ d.hom, by rw [← Category.assoc, hW, hw]⟩
  refine ⟨⟨c ≫ e.inv, ?_, (isColimitDiagram_iff_of_iso_right e.symm c).2 hc'⟩,
    ⟨b ≫ d.inv, ?_, (isColimitDiagram_iff_of_iso_right d.symm b).2 hb'⟩, ?_⟩
  · erw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
  · erw [← Category.assoc, hb, ← hw, Category.assoc, d.hom_inv_id, Category.comp_id]
  · intro a ha ha'
    apply (isColimitDiagram_iff_of_iso_right d (a ≫ θ)).1
    erw [Category.assoc, w, ← Category.assoc]
    exact hp (a ≫ e.hom) (by erw [← Category.assoc, ha])
      ((isColimitDiagram_iff_of_iso_right e a).2 ha')

end SplitTransport

end

section
open CategoryTheory HigherAlgebra HigherAlgebra.Operad OperatorModels
open HASpec.BarrBeck HigherToposTheory SplitRealization FixedAlgebraComparison

universe u

namespace HABook

/-- The split colimit assertion in the original presentation of the left action. -/
public theorem leftModuleSplitColimits : HASpec.leftModuleSplitColimits.{u} := by
  unfold HASpec.leftModuleSplitColimits
  intro X _ q hq A pointA LModA M θ
  let q' := q ≫ lmIso.hom
  have h₁ := (isCocartesianFibration_iff q).mpr hq.1
  have h₂ : IsInfinityOperad (q' ≫ leftModuleOperad) := by
    unfold q'
    rw [Category.assoc, lmIso_projection]
    exact hq.2.1
  obtain ⟨a, e, he⟩ := fixedComparison q A
  refine SplitTransport.transfer θ (underlyingModuleOver q' a) e (moduleFiberIso q) he ?_
  intro V h
  obtain ⟨W, hW⟩ := h
  have := quasicategory_moduleFiber h₁
  obtain ⟨d, hd, hcol, hpres⟩ :=
    HigherAlgebra.Limits.exists_absoluteColimit_of_reversedEndpointExtension
      NegInfSimplexCategory.inclusion changeEndpoint ordinary W
  have hdV : simplicialRightConeDiagram.app _ ≫ d = V ≫ underlyingModuleOver q' a := hd.trans hW
  obtain ⟨c, hc, hc', _⟩ := exists_isColimitDiagram_leftModulesOver_of_absolute
    h₁ h₂ V hdV hcol (hpres (ModuleFiber q'))
  refine ⟨⟨c, hc, hc'⟩, ⟨d, hdV, hcol⟩, ?_⟩
  rintro b rfl hb
  exact (isColimitDiagram_leftModulesOver_iff_of_absolute h₁ h₂ b
    (hdV.trans (Category.assoc _ _ _)) hcol (hpres (ModuleFiber q'))).1 hb

end HABook

end
