module

public import HASpec.Ch04.S02.S02.I020
import HigherAlgebra.Fibrations.ArrowTargetTransport
import HigherAlgebra.FinitePointed.AdjoinLast
import HigherAlgebra.Module.LeftModuleOperad
import HigherAlgebra.Nerve.Cones
import HigherAlgebra.Operad.AlgebraFiberRestriction
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Generalized.Families
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.ProductColimits
import all HigherAlgebra.Module.LeftModuleDecomposition

/-!
# The locally coCartesian module family

Use the projection description of HA 4.2.2.18 for the vertical edge θ at each ordinal.
The Segal equivalences identify transport with projection away from the last input.
The coCartesian version of HTT 2.4.2.11 then applies to the family of coCartesian arrows.
The universal property identifies this family with the given inert part.
-/

universe u

noncomputable section

open CategoryTheory HigherAlgebra HASpec.Ch04S05S01

namespace HABook.ModuleFamilyProof

/- The specification uses strict orders, while the category of left module operators
orders each fiber non-strictly. Add the diagonal only over ordinary points. -/
private def weakOrder {M N : AssocOperad.{u}} (f : AssocHom M N)
    (x y : ULift.{u} (Fin M.obj.arity)) : Prop :=
  f.lt x y ∨ (x = y ∧ ∃ j, f.toFinStar.toFun (some x) = some j)

private theorem fiberOrder {M N : AssocOperad.{u}} (f : AssocHom M N) :
    FinitePointed.IsFiberwiseOrder f.toFinStar (weakOrder f) := by
  refine ⟨?_, fun _ j h ↦ .inr ⟨rfl, j, h⟩, ?_, ?_, ?_⟩
  · rintro x y (h | ⟨rfl, j, hj⟩)
    · exact f.same_fiber h
    · exact ⟨j, hj, hj⟩
  · rintro x y z (h | ⟨rfl, -⟩) h'
    · rcases h' with h' | ⟨rfl, -⟩
      · exact .inl (f.trans h h')
      · exact .inl h
    · exact h'
  · rintro x y (h | ⟨he, -⟩) (h' | ⟨he', -⟩)
    · exact (f.irrefl x (f.trans h h')).elim
    all_goals first | exact he | exact he'.symm
  · intro x y j hx hy
    by_cases he : x = y
    · exact .inl (.inr ⟨he, j, hx⟩)
    exact (f.total hx hy he).imp Or.inl Or.inl

private theorem weakOrder_comp {M N P : AssocOperad.{u}} (f : AssocHom M N)
    (g : AssocHom N P) (x y) :
    weakOrder (f.comp g) x y ↔ ∃ i j, f.toFinStar.toFun (some x) = some i ∧
      f.toFinStar.toFun (some y) = some j ∧ weakOrder g i j ∧ (i = j → weakOrder f x y) := by
  constructor
  · rintro (⟨i, j, hx, hy, h⟩ | ⟨rfl, k, hk⟩)
    · refine ⟨i, j, hx, hy, ?_⟩
      rcases h with h | ⟨rfl, hg, hf⟩
      · exact ⟨.inl h, fun hij ↦ (g.irrefl j (hij ▸ h)).elim⟩
      · exact ⟨.inr ⟨rfl, hg⟩, fun _ ↦ .inl hf⟩
    · obtain ⟨i, hi, hi'⟩ := finStar_comp_some_fst f.toFinStar g.toFinStar hk
      exact ⟨i, i, hi, hi, .inr ⟨rfl, k, hi'⟩, fun _ ↦ .inr ⟨rfl, i, hi⟩⟩
  · rintro ⟨i, j, hx, hy, hg, hf⟩
    rcases hg with h | ⟨rfl, k, hk⟩
    · exact .inl ⟨i, j, hx, hy, .inl h⟩
    rcases hf rfl with h | ⟨rfl, -⟩
    · exact .inl ⟨i, i, hx, hy, .inr ⟨rfl, ⟨k, hk⟩, h⟩⟩
    · exact .inr ⟨rfl, k, (congrArg g.toFinStar.toFun hx).trans hk⟩

private abbrev colored (X : LMOperad.{u}) : LeftModuleOperators.{u} :=
  LeftModuleOperators.withColors X.obj X.marked

private def coloredMap {X Y : LMOperad.{u}} (f : LMHom X Y) : colored X ⟶ colored Y := by
  refine ⟨FiberOrderedOperators.Hom.ofRel f.toAssoc.toFinStar _ (fiberOrder f.toAssoc),
    (LeftModuleOperators.isOperation_iff _).2 ?_⟩
  refine ⟨fun _ hs _ h ↦ f.maps_marked hs h, fun t ht ↦ ?_⟩
  obtain ⟨s, ⟨hs, hst⟩, hu⟩ := f.unique_marked ht
  refine ⟨s, hs, hst, fun s' hs' h ↦ hu s' ⟨hs', h⟩, fun x hx ↦ ?_⟩
  apply (FiberOrderedOperators.Hom.rel_ofRel _ x s).2
  by_cases he : x = s
  · exact .inr ⟨he, t, hx⟩
  exact .inl (f.marked_is_max hs ht hst hx he)

private theorem coloredAssoc {X Y : LMOperad.{u}} (f : LMHom X Y) :
    FiberOrderedOperators.Hom.toAssociative (coloredMap f).1 =
      ⟨(f.toAssoc.toFinStar, weakOrder f.toAssoc), fiberOrder f.toAssoc⟩ :=
  Subtype.ext (Prod.ext rfl (funext fun x ↦ funext fun y ↦
    propext (FiberOrderedOperators.Hom.rel_ofRel (S := (colored X).1) (T := (colored Y).1)
      (fiberOrder f.toAssoc) x y)))

private def lmComparison : LMOperad.{u} ⥤ LeftModuleOperators.{u} where
  obj := colored
  map := coloredMap
  map_id X := by
    apply Subtype.ext
    apply FiberOrderedOperators.Hom.toAssociative_injective
    change FiberOrderedOperators.Hom.toAssociative (coloredMap (LMHom.id X)).1 =
      (FiberOrderedOperators.id (colored X).1).toAssociative
    rw [coloredAssoc, FiberOrderedOperators.toAssociative_id]
    refine Subtype.ext (Prod.ext rfl (funext fun x ↦ funext fun y ↦ propext ?_))
    exact ⟨fun h ↦ h.elim False.elim And.left, fun h ↦ .inr ⟨h, x, rfl⟩⟩
  map_comp f g := by
    apply Subtype.ext
    apply FiberOrderedOperators.Hom.toAssociative_injective
    change FiberOrderedOperators.Hom.toAssociative (coloredMap (LMHom.comp f g)).1 =
      (FiberOrderedOperators.comp (coloredMap f).1 (coloredMap g).1).toAssociative
    rw [FiberOrderedOperators.toAssociative_comp, coloredAssoc, coloredAssoc, coloredAssoc]
    exact Subtype.ext (Prod.ext rfl (funext fun x ↦ funext fun y ↦
      propext (weakOrder_comp (LMHom.toAssoc f) (LMHom.toAssoc g) x y)))

private def strictMap {X Y : LMOperad.{u}} (g : colored X ⟶ colored Y) : LMHom X Y := by
  let f : FiberOrderedOperators.Hom (colored X).1 (colored Y).1 := g.1
  have h := f.isFiberwiseOrder_rel
  have hg := (LeftModuleOperators.isOperation_iff (X := colored X) (Y := colored Y) f).1 g.2
  refine ⟨⟨f.1, fun x y ↦ f.rel x y ∧ x ≠ y, fun hxy ↦ h.1 _ _ hxy.1,
    fun _ hxy ↦ hxy.2 rfl, ?_, ?_⟩, fun hs hst ↦ hg.1 _ hs _ hst, ?_, ?_⟩
  · rintro x y z ⟨hxy, hne⟩ ⟨hyz, -⟩
    refine ⟨h.2.2.1 _ _ _ hxy hyz, ?_⟩
    rintro rfl
    exact hne (h.2.2.2.1 x y hxy hyz)
  · intro x y i hx hy hne
    exact (h.2.2.2.2 x y i hx hy).imp (fun hxy ↦ ⟨hxy, hne⟩) (fun hyx ↦ ⟨hyx, hne.symm⟩)
  · intro t ht
    obtain ⟨s, hs, hs', hu, -⟩ := hg.2 t ht
    exact ⟨s, ⟨hs, hs'⟩, fun i hi ↦ hu i hi.1 hi.2⟩
  · intro s t x hs ht hst hx hne
    obtain ⟨i, -, -, hu, hmax⟩ := hg.2 t ht
    obtain rfl := hu s hs hst
    exact ⟨hmax x hx, hne⟩

private theorem strict_colored {X Y : LMOperad.{u}} (f : LMHom X Y) :
    strictMap (coloredMap f) = f := by
  refine LMHom.ext (AssocHom.ext rfl fun x y ↦ ?_)
  change (FiberOrderedOperators.Hom.rel (coloredMap f).1 x y ∧ x ≠ y) ↔ f.toAssoc.lt x y
  have h : FiberOrderedOperators.Hom.rel (coloredMap f).1 x y ↔ weakOrder f.toAssoc x y :=
    FiberOrderedOperators.Hom.rel_ofRel (S := (colored X).1) (T := (colored Y).1)
      (fiberOrder f.toAssoc) x y
  rw [h]
  refine ⟨fun hxy ↦ hxy.1.resolve_right (fun he ↦ hxy.2 he.1), fun hxy ↦ ⟨.inl hxy, ?_⟩⟩
  rintro rfl
  exact f.toAssoc.irrefl x hxy

private theorem colored_strict {X Y : LMOperad.{u}} (g : colored X ⟶ colored Y) :
    coloredMap (strictMap g) = g := by
  refine Subtype.ext (FiberOrderedOperators.Hom.ext_rel rfl fun x y ↦ ?_)
  refine (FiberOrderedOperators.Hom.rel_ofRel (S := (colored X).1) (T := (colored Y).1)
    (fiberOrder (strictMap g).toAssoc) x y).trans ?_
  let f : FiberOrderedOperators.Hom (colored X).1 (colored Y).1 := g.1
  change ((f.rel x y ∧ x ≠ y) ∨ (x = y ∧ ∃ j, f.1.toFun (some x) = some j)) ↔ f.rel x y
  constructor
  · rintro (⟨h, -⟩ | ⟨rfl, j, hj⟩)
    · exact h
    · exact f.isFiberwiseOrder_rel.2.1 x j hj
  · intro h
    by_cases he : x = y
    · obtain ⟨j, hj, -⟩ := f.isFiberwiseOrder_rel.1 x y h
      exact .inr ⟨he, j, hj⟩
    exact .inl ⟨h, he⟩

private theorem lmComparisonIso : IsIso (nerveMap lmComparison.{u}) := by
  have : lmComparison.{u}.Full := ⟨fun g ↦ ⟨strictMap g, colored_strict g⟩⟩
  have : lmComparison.{u}.Faithful :=
    ⟨fun {X Y} ↦ Function.LeftInverse.injective (f := @coloredMap X Y) (g := strictMap)
      strict_colored⟩
  let G : LeftModuleOperators.{u} → LMOperad.{u} := fun A ↦ ⟨FinitePointed.obj A.1.down, A.2⟩
  exact Nerve.isIso_nerveMap lmComparison
    ⟨Function.LeftInverse.injective (g := G) (fun _ ↦ rfl),
      Function.RightInverse.surjective (g := G) (fun _ ↦ rfl)⟩

private theorem lmComparison_over :
    nerveMap lmComparison.{u} ≫ nerveMap LeftModuleOperators.projection = lmProj := by
  ext n x
  rfl

private theorem lmOperad : Operad.IsInfinityOperad lmProj.{u} := by
  have := lmComparisonIso.{u}
  exact (Operad.isInfinityOperad_leftModule.of_isIso _ lmComparison_over).choose_spec

private theorem inertOperator {x y : LMOperad.{u}} (g : x ⟶ y)
    (hg : FinitePointed.IsInert (LMHom.toAssoc g).toFinStar) :
    Operad.IsInertEdge lmProj (HigherToposTheory.nerveEdge g) := by
  have := lmComparisonIso.{u}
  have he := HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    (nerveMap lmComparison.{u}) (SSet.categoricalEquivalences.of_isIso _)
  apply (Operad.isInertEdge_comp_iff_of_isCategoricalEquivalence lmOperad
    Operad.isInfinityOperad_leftModule lmComparison_over he _).1
  rw [Quasicategory.nerveEdge_comp_nerveMap]
  have := LeftModuleOperators.isStronglyCocartesian_of_isInert (lmComparison.map g) hg
  exact ⟨⟨_, _, _, Quasicategory.nerveEdge_comp_nerveMap _ _, hg⟩,
    Quasicategory.isCocartesianEdge_nerveMap _ _⟩

end HABook.ModuleFamilyProof

end

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsLocallyCocartesianFibration IsCocartesianFibration
  IsCocartesianEdge nerveEdge)
open HASpec.Ch04S05S01 HASpec.WeaklyEnriched
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

namespace HABook.ModuleFamilyProof

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}
variable (F : ModuleFamily q) {K L : SSet.{u}}

private theorem intervalNaturality (l : L ⟶ K) (g : K ⟶ F.obj) :
    F.toMap (l ≫ g) = l ▷ _ ≫ F.toMap g :=
  F.natural l (g ≫ F.proj) ⟨g, rfl⟩

private theorem intervalEdge (g : K ⟶ F.obj) (v : K _⦋0⦌) :
    F.edge (g.app (op ⦋0⦌) v) = lift (SSet.const v) (𝟙 _) ≫ F.toMap g := by
  change lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫
    F.toMap (SSet.const (g.app (op ⦋0⦌) v)) = _
  rw [← SSet.const_comp, intervalNaturality, CartesianMonoidalCategory.lift_whiskerRight_assoc,
    SSet.comp_const]

private theorem inertIff [O.Quasicategory] (hr : IsInfinityOperad lmProj.{u})
    (hq : IsCocartesianFibration q)
    (hγ : ∀ s : deltaOpNerve.{u} _⦋0⦌,
      IsInertEdge lmProj (lift (SSet.const s) (𝟙 _) ≫ γMap))
    (g : K ⟶ F.obj) (v : K _⦋0⦌) :
    isInertEdge (q ≫ lmProj) (F.edge (g.app (op ⦋0⦌) v)) ↔
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ F.toMap g) := by
  rw [intervalEdge]
  change IsInertEdge _ _ ↔ _
  rw [hr.1.isInertEdge_comp_iff hq]
  have hqg : F.toMap g ≫ q = (g ≫ F.proj) ▷ _ ≫ γMap :=
    (F.equiv _ ⟨g, rfl⟩).property
  rw [Category.assoc, hqg, CartesianMonoidalCategory.lift_whiskerRight_assoc,
    SSet.const_comp, and_iff_right (hγ _)]

private theorem representingIso [O.Quasicategory] (hr : IsInfinityOperad lmProj.{u})
    (hq : IsCocartesianFibration q)
    (hγ : ∀ s : deltaOpNerve.{u} _⦋0⦌,
      IsInertEdge lmProj (lift (SSet.const s) (𝟙 _) ≫ γMap)) :
    ∃ e : (F.inertPart : SSet.{u}) ≅ cocartesianArrows q γMap,
      e.hom ≫ cocartesianArrows.base q γMap = F.inertPart.ι ≫ F.proj ∧
      e.hom ▷ _ ≫ cocartesianArrows.arrow q γMap = F.toMap F.inertPart.ι := by
  let k := cocartesianArrows.base q γMap
  let a := cocartesianArrows.arrow q γMap
  let f := F.inertPart.ι
  have hf : F.toMap f ≫ q = (f ≫ F.proj) ▷ _ ≫ γMap :=
    (F.equiv _ ⟨f, rfl⟩).property
  obtain ⟨i, hi, hi'⟩ := cocartesianArrows.exists_lift _ _ hf fun v ↦
    (inertIff F hr hq hγ f v).1 ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 v.2)
  let g := (F.equiv k).symm ⟨a, cocartesianArrows.arrow_comp q γMap⟩
  have aux {T : SSet.{u}} (l : T ⟶ deltaOpNerve)
      (t : { t : T ⟶ F.obj // t ≫ F.proj = l }) :
      F.toMap t.1 = (F.equiv l t).1 := by
    obtain ⟨t, rfl⟩ := t
    rfl
  have hg : F.toMap g.1 = a :=
    (aux k g).trans (congrArg Subtype.val (Equiv.apply_symm_apply (F.equiv k) _))
  have hmem : Subcomplex.range g.1 ≤ F.inertPart := by
    refine HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    apply (inertIff F hr hq hγ g.1 v).2
    rw [hg]
    exact cocartesianArrows.isCocartesianEdge_arrow _ _ v
  let j := Subcomplex.lift g.1 hmem
  have hj : j ≫ f = g.1 := Subcomplex.lift_ι _ _
  have hj' : j ≫ f ≫ F.proj = k := by rw [← Category.assoc, hj, g.2]
  have hj'' : j ▷ _ ≫ F.toMap f = a := by rw [← intervalNaturality, hj, hg]
  have hji : j ≫ i = 𝟙 _ := by
    refine cocartesianArrows.hom_ext ?_ ?_
    · rw [Category.assoc, hi, hj', Category.id_comp]
    · rw [comp_whiskerRight, Category.assoc, hi', hj'', id_whiskerRight, Category.id_comp]
  have hij : i ≫ j = 𝟙 _ := by
    apply (cancel_mono f).1
    rw [Category.assoc, hj, Category.id_comp]
    have e : (i ≫ g.1) ≫ F.proj = f ≫ F.proj := by rw [Category.assoc, g.2]; exact hi
    refine congrArg Subtype.val ((F.equiv (f ≫ F.proj)).injective
      (a₁ := ⟨i ≫ g.1, e⟩) (a₂ := ⟨f, rfl⟩) (Subtype.ext ?_))
    rw [← aux _ ⟨i ≫ g.1, e⟩]
    change F.toMap (i ≫ g.1) = F.toMap f
    rw [intervalNaturality, hg]
    exact hi'
  exact ⟨⟨i, j, hij, hji⟩, hi, hi'⟩
/-- Pulling back a locally coCartesian fibration preserves the condition over every edge. -/
private theorem localOfPullback {X Y S T : SSet.{u}} {a : X ⟶ Y} {p : X ⟶ S}
    {r : Y ⟶ T} {b : S ⟶ T} (sq : IsPullback a p r b)
    (hr : IsLocallyCocartesianFibration r) : IsLocallyCocartesianFibration p := by
  refine ⟨(innerFibration_iff _).2 (innerFibrations.of_isPullback sq
    ((innerFibration_iff _).1 hr.1)), fun e ↦ ?_⟩
  have t := (IsPullback.of_hasPullback p e).paste_horiz sq
  exact HigherToposTheory.isCocartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso (fst := t.isoPullback.hom) (g := 𝟙 _)
      ⟨by rw [t.isoPullback_hom_snd, Category.comp_id]⟩) (hr.2 (e ≫ b))

/-- The ordinary algebra family is the pullback at the right endpoint of γ. -/
private theorem rightSquare (q : O ⟶ lmNerve.{u}) :
    IsPullback (pullback.fst (pullback.snd q assocToLMMap.{u}) cutMap.{u} ≫ pullback.fst _ _)
      (pullback.snd _ _) q (ι₁ ≫ γMap.{u}) := by
  rw [show (ι₁ : deltaOpNerve.{u} ⟶ _) ≫ γMap.{u} = cutMap.{u} ≫ assocToLMMap.{u} from
    deltaOpInclOne_comp_γMap]
  exact (IsPullback.of_hasPullback (pullback.snd q assocToLMMap.{u}) cutMap.{u}).paste_horiz
    (IsPullback.of_hasPullback q assocToLMMap.{u})

private theorem assembleFamily (F : ModuleFamily q)
    (h : IsLocallyCocartesianFibration (cocartesianArrows.target q γMap))
    (e : (F.inertPart : SSet.{u}) ≅ cocartesianArrows q γMap)
    (hb : e.hom ≫ cocartesianArrows.base q γMap = F.inertPart.ι ≫ F.proj)
    (ha : e.hom ▷ _ ≫ cocartesianArrows.arrow q γMap = F.toMap F.inertPart.ι) :
    ∃ r : (F.inertPart : SSet.{u}) ⟶ algebraFamily q,
      r ≫ pullback.snd _ _ = F.inertPart.ι ≫ F.proj ∧
      r ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (ι₁ ≫ F.toMap F.inertPart.ι) ∧
      IsLocallyCocartesianFibration r := by
  let j := (rightSquare q).isoPullback
  let t := cocartesianArrows.target q γMap
  refine ⟨e.hom ≫ t ≫ j.inv, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, (rightSquare q).isoPullback_inv_snd,
      cocartesianArrows.target_snd, hb]
  · rw [Category.assoc, Category.assoc, (rightSquare q).isoPullback_inv_fst,
      cocartesianArrows.target_fst, ← ha, ι₁_comp_assoc]
  · exact localOfPullback (IsPullback.of_horiz_isIso (fst := e.hom) (g := j.hom)
      ⟨by simp [t]⟩) h

/-- The vertical edges of the specified cylinder are exactly the projections
used in the product calculation. -/
private theorem verticalProjection (s : deltaOpNerve.{u} _⦋0⦌) :
    ∃ n : ℕ, lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ γMap.{u} =
      nerveEdge (thetaLMHom.{u} n) := by
  let n := (AsSmall.down.obj (s.obj 0)).unop.len
  have hs : s = ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)) :=
    ComposableArrows.ext₀ rfl
  refine ⟨n, ?_⟩
  rw [hs]
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  change _ = ComposableArrows.mk₁ (thetaLMHom.{u} n)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change lcutHom.{u} (𝟙 ⦋n⦌) ≫ thetaLMHom.{u} n = 𝟙 _ ≫ thetaLMHom.{u} n ≫ 𝟙 _
  rw [lcutHom_id, Category.comp_id]


open FinitePointed (adjoinLastToId adjoinLastToIdFun ρ)

private theorem thetaUnderlying (n : ℕ) :
    (LMHom.toAssoc (thetaLMHom.{u} n)).toFinStar = adjoinLastToId.app (FinitePointed.obj n) := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  rcases x with - | ⟨⟨x⟩⟩
  · rfl
  · change (thetaFin x).map ULift.up = adjoinLastToIdFun (FinitePointed.obj n) x
    induction x using Fin.lastCases with
    | last => rw [thetaFin_last, FinitePointed.adjoinLastToIdFun_last]; rfl
    | cast j => rw [thetaFin_castSucc, FinitePointed.adjoinLastToIdFun_castSucc]; rfl

-- Take the forgotten factor from the last inert leg. The other legs are the
-- target's Segal projections precomposed with θ, also when the target has arity zero.
private theorem thetaTransport {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ lmNerve.{u}}
    (hq : IsCocartesianFibration q) (hO : Operad.IsInfinityOperad (q ≫ lmProj))
    (hr : Operad.IsInfinityOperad lmProj.{u})
    (hInert : ∀ {x y : LMOperad.{u}} (g : x ⟶ y),
      FinitePointed.IsInert (LMHom.toAssoc g).toFinStar →
        Operad.IsInertEdge lmProj (HigherToposTheory.nerveEdge g))
    (n : ℕ) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (π : strictFiber q (ComposableArrows.mk₀ (γObj.{u} n 0)) ⟶ D),
      ∀ {U HU}, IsEdgeTransport q (nerve.edgeMk (thetaLMHom.{u} n)) U HU →
        categoricalEquivalences (lift π U) := by
  let M := FinitePointed.obj.{u} (n + 1)
  let N := FinitePointed.obj.{u} n
  let x : lmNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (γObj.{u} n 0)
  let y : lmNerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (γObj.{u} n 1)
  let θ : Edge x y := nerve.edgeMk (thetaLMHom.{u} n)
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : InnerFibration lmProj.{u} :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory.{u,u} lmProj.{u}).2 inferInstance
  have hθ : IsCocartesianLift lmProj θ (adjoinLastToId.app N) := by
    refine ⟨?_, (hInert (thetaLMHom n) ?_).2⟩
    · rw [← thetaUnderlying n]
      exact nerveMap_app_mk₁ (lmToAssoc ⋙ assocForget) (thetaLMHom.{u} n)
    · rw [thetaUnderlying]
      exact FinitePointed.isInert_adjoinLastToId N
  choose z g hg using fun j ↦ hr.1 N _ (ρ N j) (FinitePointed.isInert_ρ N j) y hθ.1.target
  obtain ⟨t, d, hd⟩ := hr.1 M _ (ρ M ⟨Fin.last n⟩) (FinitePointed.isInert_ρ _ _) x hθ.1.source
  choose c τ using fun j ↦ exists_compStruct θ (g j)
  have hc (j) : IsCocartesianLift lmProj (c j) (ρ M ⟨j.down.castSucc⟩) := by
    change IsCocartesianLift lmProj (c j) (ρ (FinitePointed.adjoinLast.obj N) ⟨j.down.castSucc⟩)
    rw [← FinitePointed.adjoinLastToId_app_comp_ρ N j.down]
    exact ⟨hθ.1.comp (τ j).some (hg j).1,
      (isCocartesianEdge_iff_of_compStruct (τ j).some hθ.2).1 (hg j).2⟩
  choose V HV hV using fun j ↦ exists_isEdgeTransport hq (g j)
  obtain ⟨L, HL, hL⟩ := exists_isEdgeTransport hq d
  let I := ULift.{u} (Fin n)
  let J := ULift.{u} (Fin 1)
  let e : ULift.{u} (Fin (n + 1)) ≃ I ⊕ J :=
    Equiv.ulift.trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))
  let T : I ⊕ J → lmNerve.{u} _⦋0⦌ := Sum.elim z (fun _ ↦ t)
  let E (b : I ⊕ J) : Edge x (T b) := match b with
    | .inl j => c j
    | .inr _ => d
  have hE (b) : IsCocartesianLift lmProj (E b) (ρ M (e.symm b)) := by
    cases b with
    | inl j => exact hc j
    | inr j =>
      obtain rfl : j = (⟨0⟩ : J) := Subsingleton.elim _ _
      exact hd
  refine ⟨∏ᶜ fun _ : J ↦ strictFiber q t,
    HigherToposTheory.quasicategory_pi_of_factors (fun _ ↦ quasicategory_strictFiber (p := q) t),
    Pi.lift (fun _ ↦ L), fun {U HU} hU ↦ ?_⟩
  let F (b : I ⊕ J) : strictFiber q x ⟶ strictFiber q (T b) := match b with
    | .inl j => U ≫ V j
    | .inr _ => L
  have hF (b) : ∃ H, IsEdgeTransport q (E b) (F b) H := match b with
    | .inl j => hU.exists_comp (τ j).some (hV j)
    | .inr _ => ⟨_, hL⟩
  refine categoricalEquivalences_lift_of_sum e (D := fun b ↦ strictFiber q (T b)) (F := F)
    (w := V) (fun _ ↦ rfl) ?_ ?_
  · exact hr.categoricalEquivalences_lift hq hO (N := N) (g := g)
      ⟨hθ.1.target, hg⟩ (fun j ↦ ⟨_, hV j⟩)
  · refine hr.categoricalEquivalences_lift hq hO (N := M) (g := fun k ↦ E (e k))
      ⟨hθ.1.source, fun k ↦ ?_⟩ (fun k ↦ hF (e k))
    exact (congrArg (fun j ↦ IsCocartesianLift lmProj (E (e k)) (ρ M j))
      (e.symm_apply_apply k)).mp (hE (e k))

end HABook.ModuleFamilyProof

open HABook.ModuleFamilyProof

/-- Higher Algebra, Lemma 4.2.2.20. The forgetful map to the algebra family
is locally coCartesian. Fiberwise, its transport forgets the final module factor. -/
public theorem HABook.moduleFamilyLocallyCocartesian :
    HASpec.moduleFamilyLocallyCocartesian.{u} := by
  intro O _ q hq hO F
  have inert (s : deltaOpNerve.{u} _⦋0⦌) :
      IsInertEdge lmProj (lift (SSet.const s) (𝟙 _) ≫ γMap) := by
    obtain ⟨n, hn⟩ := verticalProjection s
    rw [hn]
    apply inertOperator
    rw [thetaUnderlying]
    exact FinitePointed.isInert_adjoinLastToId _
  obtain ⟨e, hb, ha⟩ := representingIso F lmOperad hq inert
  refine assembleFamily F ?_ e hb ha
  apply cocartesianArrows.isLocallyCocartesianFibration_target_of_transport hq
  intro s
  obtain ⟨n, hn⟩ := verticalProjection s
  exact ⟨_, _, nerve.edgeMk (thetaLMHom.{u} n), hn, thetaTransport hq hO lmOperad inertOperator n⟩
