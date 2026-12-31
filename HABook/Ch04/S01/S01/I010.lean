module

public import HASpec.Ch04.S01.S01.I010
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CocartesianComposition

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits
  Opposite SSet HigherToposTheory HigherToposTheory.PresentableFibrations
open scoped Simplicial

universe u

namespace HABook

private abbrev PointFiber {M N : FinitePointed.{u}} (f : M ⟶ N) (j : ULift.{u} (Fin N.arity)) :=
  { a : ULift.{u} (Fin M.arity) // f.toFun (some a) = some j }

private abbrev FiberOrders {M N : FinitePointed.{u}} (f : M ⟶ N) :=
  ∀ j, {r : PointFiber f j → PointFiber f j → Prop //
    (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
      (∀ a b, r a b → r b a → a = b) ∧ (∀ a b, r a b ∨ r b a)}

/-- Regard the separate fiber orders as one relation on the source. -/
private def fiberOrderRel {M N : FinitePointed.{u}} {f : M ⟶ N} (r : FiberOrders f)
    (a b : ULift.{u} (Fin M.arity)) : Prop :=
  ∃ (j : ULift.{u} (Fin N.arity)) (ha : f.toFun (some a) = some j)
    (hb : f.toFun (some b) = some j), (r j).1 ⟨a, ha⟩ ⟨b, hb⟩

private theorem fiberOrderRel_iff {M N : FinitePointed.{u}} {f : M ⟶ N} (r : FiberOrders f)
    {j : ULift.{u} (Fin N.arity)} (a b : PointFiber f j) :
    fiberOrderRel r a.1 b.1 ↔ (r j).1 a b := by
  constructor
  · rintro ⟨k, ha, _, h⟩
    obtain rfl := Option.some.inj (a.2.symm.trans ha)
    exact h
  · exact fun h ↦ ⟨j, a.2, b.2, h⟩

private theorem isFiberwiseOrder_fiberOrderRel {M N : FinitePointed.{u}} {f : M ⟶ N}
    (r : FiberOrders f) : FinitePointed.IsFiberwiseOrder f (fiberOrderRel r) := by
  refine ⟨fun _ _ ⟨j, ha, hb, _⟩ ↦ ⟨j, ha, hb⟩, fun a j h ↦ ⟨j, h, h, (r j).2.1 _⟩,
    ?_, ?_, ?_⟩
  · rintro a b c ⟨j, ha, hb, hab⟩ ⟨k, hb', hc, hbc⟩
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact ⟨j, ha, hc, (r j).2.2.1 _ _ _ hab hbc⟩
  · rintro a b ⟨j, ha, hb, hab⟩ ⟨k, _, ha', hba⟩
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    exact congrArg Subtype.val ((r j).2.2.2.1 _ _ hab hba)
  · intro a b j ha hb
    exact ((r j).2.2.2.2 ⟨a, ha⟩ ⟨b, hb⟩).imp (⟨j, ha, hb, ·⟩) (⟨j, hb, ha, ·⟩)

private def fiberOrdersOfRel {M N : FinitePointed.{u}} {f : M ⟶ N}
    {r : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop}
    (hr : FinitePointed.IsFiberwiseOrder f r) : FiberOrders f :=
  fun j ↦ ⟨fun a b ↦ r a.1 b.1, fun a ↦ hr.2.1 a.1 j a.2,
    fun a b c ↦ hr.2.2.1 a.1 b.1 c.1,
    fun a b h h' ↦ Subtype.ext (hr.2.2.2.1 a.1 b.1 h h'),
    fun a b ↦ hr.2.2.2.2 a.1 b.1 j a.2 b.2⟩

private theorem fiberOrderRel_ofRel {M N : FinitePointed.{u}} {f : M ⟶ N}
    {r : ULift.{u} (Fin M.arity) → ULift.{u} (Fin M.arity) → Prop}
    (hr : FinitePointed.IsFiberwiseOrder f r) (a b : ULift.{u} (Fin M.arity)) :
    fiberOrderRel (fiberOrdersOfRel hr) a b ↔ r a b :=
  ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ by
    obtain ⟨j, ha, hb⟩ := hr.1 a b h
    exact ⟨j, ha, hb, h⟩⟩

private theorem fiberOrdersOfRel_fiberOrderRel {M N : FinitePointed.{u}} {f : M ⟶ N}
    (r : FiberOrders f) : fiberOrdersOfRel (isFiberwiseOrder_fiberOrderRel r) = r := by
  funext j
  apply Subtype.ext
  funext a b
  exact propext (fiberOrderRel_iff r a b)

private theorem cocartesianOfIso {X O : SSet.{u}} (p : X ⟶ O) [IsIso p] :
    IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso p)

/-- The fibers of an isomorphism are terminal, including their empty product. -/
private theorem infinityOperadOfIso {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    (j : X ⟶ O) [IsIso j] {r : O ⟶ FinitePointed.nerve.{u}} (hr : IsInfinityOperad r) :
    IsInfinityOperad (j ≫ r) := by
  apply ((isInfinityOperad_comp_tfae hr (cocartesianOfIso j)).out 1 2).2
  intro N T T' g _ F _
  have terminalFiber (s : O _⦋0⦌) : IsTerminal (strictFiber j s) := by
    have h := IsPullback.of_hasPullback j (SSet.const s : (Δ[0] : SSet.{u}) ⟶ O)
    letI := h.isIso_snd_of_isIso
    exact stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd j (SSet.const s))).symm
  let b : (∏ᶜ fun i ↦ strictFiber j (T' i)) ⟶ strictFiber j T := (terminalFiber T).from _
  have : IsIso (Pi.lift F) := ⟨⟨b, (terminalFiber T).hom_ext _ _,
    Pi.hom_ext _ _ fun i ↦ (terminalFiber (T' i)).hom_ext _ _⟩⟩
  exact MorphismProperty.of_isIso categoricalEquivalences _

/-- Higher Algebra, Definition 4.1.1.10. -/
theorem monoidalCategory : HASpec.monoidalCategory.{u} := by
  unfold HASpec.monoidalCategory
  intro IsLinOrd LinOrd fiber compRel hasLift compLinOrd AssocObj toFP assocCat
    assocProj AssocNerve assocMap inert ρ ρAssoc isInfinityOperad isOperadCocartesianFibration
  let : Category.{u} AssocObj := assocCat
  -- The reviewed model and the library model use the same lexicographic composition.
  let toAssoc : AssocObj ⥤ AssociativeOperators.{u} :=
    { obj := fun n ↦ AssociativeOperators.of (toFP n)
      map := fun f ↦ ⟨(f.1, fiberOrderRel f.2), isFiberwiseOrder_fiberOrderRel f.2⟩
      map_id := by
        intro n
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext a b
        apply propext
        constructor
        · rintro ⟨_, ha, hb, _⟩
          exact Option.some.inj (ha.trans hb.symm)
        · rintro rfl
          exact ⟨a, rfl, rfl, trivial⟩
      map_comp := by
        -- The intermediate ordinary images are uniquely determined by the input elements.
        intro A B C f g
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext a b
        apply propext
        constructor
        · rintro ⟨k, ha, hb, h⟩
          obtain ⟨i, hi⟩ := hasLift f.1 g.1 (⟨a, ha⟩ : fiber (f.1 ≫ g.1) k)
          obtain ⟨j, hj⟩ := hasLift f.1 g.1 (⟨b, hb⟩ : fiber (f.1 ≫ g.1) k)
          obtain ⟨hg, hf⟩ := h i j hi hj
          refine ⟨i.1, j.1, hi, hj, ⟨k, i.2, j.2, hg⟩, fun h' ↦ ?_⟩
          have e : i = j := Subtype.ext h'
          subst j
          exact ⟨i.1, hi, hj, hf rfl⟩
        · rintro ⟨i, j, hi, hj, ⟨k, hk, hk', hg⟩, hf⟩
          refine ⟨k, (congrArg g.1.toFun hi).trans hk, (congrArg g.1.toFun hj).trans hk',
            fun ia ib ha hb ↦ ?_⟩
          obtain rfl : ia = ⟨i, hk⟩ := Subtype.ext (Option.some.inj (ha.symm.trans hi))
          obtain rfl : ib = ⟨j, hk'⟩ := Subtype.ext (Option.some.inj (hb.symm.trans hj))
          refine ⟨hg, fun e ↦ ?_⟩
          exact (fiberOrderRel_iff f.2 ⟨a, e ▸ ha⟩ ⟨b, hb⟩).1
            (hf (congrArg Subtype.val e)) }
  let unpack {A B : AssociativeOperators.{u}} (f : A ⟶ B) :
      (⟨A.1.arity⟩ : AssocObj) ⟶ (⟨B.1.arity⟩ : AssocObj) := ⟨f.1.1, fiberOrdersOfRel f.2⟩
  have pack_unpack {A B : AssociativeOperators.{u}} (f : A ⟶ B) :
      toAssoc.map (unpack f) = f := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a b
    exact propext (fiberOrderRel_ofRel f.2 a b)
  have unpack_pack {A B : AssocObj} (f : A ⟶ B) : unpack (toAssoc.map f) = f :=
    Sigma.ext rfl (heq_of_eq (fiberOrdersOfRel_fiberOrderRel f.2))
  have pack_injective {A B : AssocObj} {f g : A ⟶ B} (h : toAssoc.map f = toAssoc.map g) :
      f = g := by
    simpa only [unpack_pack] using congrArg (fun k ↦ unpack k) h
  let fromAssoc : AssociativeOperators.{u} ⥤ AssocObj :=
    { obj := fun A ↦ ⟨A.1.arity⟩
      map := unpack
      map_id := by
        intro A
        apply pack_injective
        rw [pack_unpack, toAssoc.map_id]
        rfl
      map_comp := by
        intro A B C f g
        apply pack_injective
        rw [pack_unpack, toAssoc.map_comp, pack_unpack, pack_unpack]
        rfl }
  let comparison : Cat.of AssocObj ≅ Cat.of AssociativeOperators.{u} :=
    { hom := toAssoc.toCatHom
      inv := fromAssoc.toCatHom
      hom_inv_id := by
        apply Cat.Hom.ext
        refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) ?_
        intro A B f
        change unpack (toAssoc.map f) =
          eqToHom (rfl : A = A) ≫ f ≫ eqToHom (rfl : B = B)
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using unpack_pack f
      inv_hom_id := by
        apply Cat.Hom.ext
        refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) ?_
        intro A B f
        change toAssoc.map (unpack f) =
          eqToHom (rfl : A = A) ≫ f ≫ eqToHom (rfl : B = B)
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using pack_unpack f }
  let j : AssocNerve ≅ nerve AssociativeOperators.{u} := nerveFunctor.mapIso comparison
  have hj : j.hom ≫ nerveMap AssociativeOperators.projection = assocMap := by
    change nerveFunctor.map toAssoc.toCatHom ≫
      nerveFunctor.map (Cat.Hom.ofFunctor AssociativeOperators.projection) =
        nerveFunctor.map assocProj.toCatHom
    rw [← nerveFunctor.map_comp]
    congr 1
  have hr : IsInfinityOperad assocMap :=
    hj ▸ infinityOperadOfIso j.hom isInfinityOperad_associative
  have translate (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}) :
      isInfinityOperad X q ↔ IsInfinityOperad q := Iff.rfl
  refine ⟨(translate _ _).2 hr, ⟨cocartesianOfIso _, ?_⟩, ?_⟩
  · rw [Category.id_comp]
    exact (translate _ _).2 hr
  -- Pull the library direct sums back along the comparison isomorphism.
  let g (N : AssocObj) (i : ULift.{u} (Fin N.down)) :=
    nerve.edgeMk (ρAssoc N i)
  have hd (N : AssocObj) : IsDirectSum assocMap (N := toFP N)
      (fun _ : ULift.{u} (Fin N.down) ↦ ComposableArrows.mk₀ (⟨1⟩ : AssocObj))
      (ComposableArrows.mk₀ N) (g N) := by
    have h := isDirectSum_associative
      (fun i ↦ toAssoc.map (ρAssoc N i)) (fun _ ↦ rfl)
    have sq : IsPullback j.hom assocMap (nerveMap AssociativeOperators.projection) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨hj.trans (Category.comp_id _).symm⟩
    refine ⟨nerveMap_app_mk₀ assocProj N, fun i ↦
      ⟨nerveMap_app_mk₁ assocProj (ρAssoc N i), ?_⟩⟩
    apply isCocartesianEdge_of_isPullback sq
    rw [SSet.yonedaEquiv_symm_comp]
    change IsCocartesianEdge _ (SSet.yonedaEquiv.symm
      ((nerveMap toAssoc).app _ (ComposableArrows.mk₁ (ρAssoc N i))))
    rw [nerveMap_app_mk₁]
    exact (h.2 i).2
  intro X _ p fiberOf induced starForAllAssoc
  refine ⟨?_, fun h ↦ ?_⟩
  · constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, fun N F hF ↦ ?_⟩
      have key := (isInfinityOperad_comp_tfae hr hp).out 1 2
      refine key.1 ((translate _ _).1 h) (toFP N) _ _ (g N) (hd N) F ?_
      intro i
      obtain ⟨H, h₀, h₁, hb, hc⟩ := hF i
      exact ⟨H, h₀, h₁, hb, hc⟩
    · rintro ⟨hp, h⟩
      refine ⟨hp, (translate _ _).2 (((isInfinityOperad_comp_tfae hr hp).out 1 3).2 ?_)⟩
      intro N T hT
      obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective T
      obtain rfl : toFP M = N := congrArg (fun x ↦ x.obj 0)
        ((nerveMap_app_mk₀ assocProj M).symm.trans hT)
      choose F H hF using fun i ↦ exists_isEdgeTransport hp (g M i)
      exact ⟨_, g M, F, hd M, fun i ↦ ⟨H i, hF i⟩, h M F fun i ↦
        ⟨H i, (hF i).ι₀_comp, (hF i).ι₁_comp, (hF i).comp_eq, (hF i).isCocartesianEdge⟩⟩
  · have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 h.1).1
    exact quasicategory_strictFiber (p := p) (ComposableArrows.mk₀ (⟨1⟩ : AssocObj))

end HABook
