module

public import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
public import HigherAlgebra.MarkedSimplicialSet.FiberRestriction
public import HigherToposTheory.Chapter3.CatInfinity
import HigherAlgebra.MarkedSimplicialSet.MarkedEdgeRestriction
import HigherAlgebra.Monoidal.InternalHomComposition
import HigherAlgebra.SimplicialSet.InternalHomLift

/-!
# Simplicial functors from marked fibrations to ∞-categories

Let `W Z ⟶ Z` be a family of subobjects of the marked fibrations over `S`, where `W Z` is an
∞-category. Suppose that every map of marked fibrations maps `W Z` to `W Z'`. Then `Z ↦ W Z` is a
simplicial functor `SubobjectFamily.functor` to the simplicial category of ∞-categories. Two
examples are the fiber over a vertex of `S` (`fiber`) and, if `S` is an ∞-category, the total space
(`total`).

The functor `HigherAlgebra.Operad.SmallInfinityOperad.underlyingFunctor` from ∞-operads to
∞-categories has the same construction for the inert edges and the fiber over `⟨1⟩`. It is defined
there directly and is not derived from this file.
-/

public section

open CategoryTheory HigherAlgebra.InternalHom MonoidalCategory
open MonoidalClosed SSet
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  simplicialULiftExpComparison simplicialULiftExpComparison_pre)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.MarkedFibration

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- A family of subobjects of the marked fibrations over `S` that are ∞-categories, such that the
maps of marked fibrations restrict to maps between them. -/
structure SubobjectFamily (T : Set ((Δ[1] : SSet.{u}) ⟶ S)) where
  /-- The ∞-category that belongs to a marked fibration. -/
  obj (Z : MarkedFibration T) : SmallQuasicategory.{u}
  /-- The inclusion into the total space. -/
  ι (Z : MarkedFibration T) : (obj Z).1 ⟶ Z.1.obj.left.obj
  mono_ι (Z : MarkedFibration T) : Mono (ι Z)
  /-- Restriction of maps of marked fibrations. -/
  exists_restriction (Z Z' : MarkedFibration T) : ∃ κ : (Z.1 ⟶[SSet.{u}] Z'.1) ⟶
    (equivalenceCore ((ihom (obj Z).1).obj (obj Z').1) : SSet.{u}),
      κ ≫ (equivalenceCore _).ι ≫ (ihom (obj Z).1).map (ι Z') =
        homInclusion Z.1 Z'.1 ≫ (pre (ι Z)).app _

namespace SubobjectFamily

variable (W : SubobjectFamily T)

attribute [instance] mono_ι

private theorem homIso_inv_comp_homInclusion (C D : SmallQuasicategory.{u}) :
    (catInfinity.homIsoULiftEquivalenceCore C D).inv ≫ catInfinity.homInclusion C D =
      L.map (equivalenceCore ((ihom C.1).obj D.1)).ι ≫
        simplicialULiftExpComparison.{u, u + 1} C.1 D.1 := by
  rw [Iso.inv_comp_eq]
  exact (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D).symm

private theorem map_comp_homIso_inv_comp_homInclusion (C D : SmallQuasicategory.{u}) {Y : SSet.{u}}
    (i : D.1 ⟶ Y) {M : SSet.{u}} (κ : M ⟶ (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u})) :
    (L.map κ ≫ (catInfinity.homIsoULiftEquivalenceCore C D).inv) ≫
        catInfinity.homInclusion C D ≫ (ihom (L.obj C.1)).map (L.map i) =
      L.map (κ ≫ (equivalenceCore _).ι ≫ (ihom C.1).map i) ≫
        simplicialULiftExpComparison.{u, u + 1} C.1 Y := by
  have h₁ := simplicialULiftExpComparison_ihom_map.{u, u + 1} C.1 i
  have h₂ := homIso_inv_comp_homInclusion C D
  refine (Category.assoc _ _ _).trans ((congrArg (L.map κ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
      (congrArg (L.map _ ≫ ·) h₁.symm))))).trans ?_)
  simp only [Functor.map_comp, Category.assoc]

/-- The map from the mapping space of `Z` and `Z'` to the mapping space of the ∞-categories that
belong to them. -/
def map (Z Z' : simplicialCategory T) : (Z ⟶[SSet.{u + 1}] Z') ⟶
    ((W.obj Z : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] W.obj Z') :=
  SSet.uliftFunctor.{u + 1, u}.map (W.exists_restriction Z Z').choose ≫
    (catInfinity.homIsoULiftEquivalenceCore (W.obj Z) (W.obj Z')).inv

/-- The map `W.map Z Z'` comes from the restriction of functors to the subobjects. -/
theorem exists_map_eq (Z Z' : MarkedFibration T) : ∃ κ : (Z.1 ⟶[SSet.{u}] Z'.1) ⟶
    (equivalenceCore ((ihom (W.obj Z).1).obj (W.obj Z').1) : SSet.{u}),
      κ ≫ (equivalenceCore _).ι ≫ (ihom (W.obj Z).1).map (W.ι Z') =
        homInclusion Z.1 Z'.1 ≫ (pre (W.ι Z)).app _ ∧
      W.map Z Z' = SSet.uliftFunctor.{u + 1, u}.map κ ≫
        (catInfinity.homIsoULiftEquivalenceCore (W.obj Z) (W.obj Z')).inv :=
  ⟨_, (W.exists_restriction Z Z').choose_spec, rfl⟩

/-- The map `W.map Z Z'` is the restriction of maps to the subobjects. -/
theorem map_comp_homInclusion (Z Z' : MarkedFibration T) :
    W.map Z Z' ≫ catInfinity.homInclusion (W.obj Z) (W.obj Z') ≫
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj (W.obj Z).1)).map
          (SSet.uliftFunctor.{u + 1, u}.map (W.ι Z')) =
      SSet.uliftFunctor.{u + 1, u}.map (homInclusion Z.1 Z'.1) ≫
        simplicialULiftExpComparison.{u, u + 1} Z.1.obj.left.obj Z'.1.obj.left.obj ≫
          (pre (SSet.uliftFunctor.{u + 1, u}.map (W.ι Z))).app
            (SSet.uliftFunctor.{u + 1, u}.obj Z'.1.obj.left.obj) := by
  refine (map_comp_homIso_inv_comp_homInclusion (W.obj Z) (W.obj Z') (W.ι Z') _).trans ?_
  rw [(W.exists_restriction Z Z').choose_spec, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (simplicialULiftExpComparison_pre _ _)

/-- A functor to the subobject `W.obj Z` is determined by its composite with the inclusion. -/
instance mono_homInclusion_comp_map (C : SmallQuasicategory.{u}) (Z : MarkedFibration T) :
    Mono (catInfinity.homInclusion C (W.obj Z) ≫
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj C.1)).map
        (SSet.uliftFunctor.{u + 1, u}.map (W.ι Z))) := by
  have : Mono (L.map (W.ι Z)) := by
    have : ∀ d, Mono ((L.map (W.ι Z)).app d) := fun d ↦ by
      rw [CategoryTheory.mono_iff_injective]
      have h := (CategoryTheory.mono_iff_injective _).1
        (inferInstance : Mono ((W.ι Z).app d))
      exact fun x y hxy ↦ ULift.down_injective (h (congrArg ULift.down hxy))
    exact NatTrans.mono_of_mono_app _
  exact mono_comp _ _

/-- The maps `W.map` preserve identities. -/
theorem eId_comp_map (Z : simplicialCategory T) :
    eId SSet.{u + 1} Z ≫ W.map Z Z =
      eId SSet.{u + 1} (W.obj Z : catInfinitySimplicial.{u}) := by
  let Z' : MarkedFibration T := Z
  have := W.mono_homInclusion_comp_map (W.obj Z') Z'
  refine (cancel_mono (catInfinity.homInclusion (W.obj Z') (W.obj Z') ≫
    (ihom (L.obj (W.obj Z').1)).map (L.map (W.ι Z')))).1 ?_
  have h₁ := W.map_comp_homInclusion Z' Z'
  have h₂ := catInfinity.eId_homInclusion (W.obj Z')
  have h₃ := map_id_simplicialULiftExpComparison.{u, u + 1} _ _ (eId_comp_homInclusion Z'.1)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ (ihom _).map (L.map (W.ι Z')))
    h₂).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (id_comp_pre_app _)
  refine Eq.trans ?_ (congrArg (· ≫ (pre (L.map (W.ι Z'))).app _) h₃)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- The maps `W.map` preserve composition. -/
theorem eComp_comp_map (P Q R : simplicialCategory T) :
    eComp SSet.{u + 1} P Q R ≫ W.map P R = (W.map P Q ⊗ₘ W.map Q R) ≫
      eComp SSet.{u + 1} (W.obj P : catInfinitySimplicial.{u}) (W.obj Q) (W.obj R) := by
  let P' : MarkedFibration T := P
  let Q' : MarkedFibration T := Q
  let R' : MarkedFibration T := R
  have := W.mono_homInclusion_comp_map (W.obj P') R'
  refine (cancel_mono (catInfinity.homInclusion (W.obj P') (W.obj R') ≫
    (ihom (L.obj (W.obj P').1)).map (L.map (W.ι R')))).1 ?_
  -- the maps between the marked fibrations and between the subobjects, as families of maps
  let a := L.map (homInclusion P'.1 Q'.1) ≫ simplicialULiftExpComparison _ _
  let b := L.map (homInclusion Q'.1 R'.1) ≫ simplicialULiftExpComparison _ _
  let a' := W.map P Q ≫ catInfinity.homInclusion (W.obj P') (W.obj Q')
  let b' := W.map Q R ≫ catInfinity.homInclusion (W.obj Q') (W.obj R')
  have ha : a' ≫ (ihom _).map (L.map (W.ι Q')) = a ≫ (pre (L.map (W.ι P'))).app _ :=
    (Category.assoc _ _ _).trans
      ((W.map_comp_homInclusion P' Q').trans (Category.assoc _ _ _).symm)
  have hb : b' ≫ (ihom _).map (L.map (W.ι R')) = b ≫ (pre (L.map (W.ι Q'))).app _ :=
    (Category.assoc _ _ _).trans
      ((W.map_comp_homInclusion Q' R').trans (Category.assoc _ _ _).symm)
  have hl : (eComp SSet.{u + 1} P Q R ≫ W.map P R) ≫
      catInfinity.homInclusion (W.obj P') (W.obj R') ≫ (ihom _).map (L.map (W.ι R')) =
      ((a ⊗ₘ b) ≫ MonoidalClosed.comp _ _ _) ≫ (pre (L.map (W.ι P'))).app _ := by
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (W.map_comp_homInclusion P' R')).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ (pre (L.map (W.ι P'))).app _)
      (map_comp_simplicialULiftExpComparison.{u, u + 1} _ _ _ _
        (eComp_comp_homInclusion P'.1 Q'.1 R'.1)))
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  have hr : ((W.map P Q ⊗ₘ W.map Q R) ≫
      eComp SSet.{u + 1} (W.obj P' : catInfinitySimplicial.{u}) (W.obj Q') (W.obj R')) ≫
        catInfinity.homInclusion (W.obj P') (W.obj R') ≫ (ihom _).map (L.map (W.ι R')) =
      ((a' ⊗ₘ b') ≫ MonoidalClosed.comp _ _ _) ≫ (ihom _).map (L.map (W.ι R')) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom _).map _) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (catInfinity.eComp_homInclusion (W.obj P') (W.obj Q') (W.obj R'))).trans ?_)
    exact tensorHom_comp_tensorHom_assoc _ _ _ _ _
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine (tensorHom_comp_pre_app a b _).trans ?_
  refine (congrArg (fun t ↦ (t ⊗ₘ b) ≫ MonoidalClosed.comp _ _ _) ha.symm).trans ?_
  refine (ihom_map_tensorHom_comp a' b _).trans ?_
  refine (congrArg (fun t ↦ (a' ⊗ₘ t) ≫ MonoidalClosed.comp _ _ _) hb.symm).trans ?_
  exact (tensorHom_comp_ihom_map a' b' _).symm

/-- The simplicial functor that sends a marked fibration to the ∞-category that belongs to it. -/
@[expose]
def functor : simplicialCategory T ⟶ catInfinitySimplicial.{u} :=
  ⟨fun Z ↦ W.obj Z, W.map, W.eId_comp_map, W.eComp_comp_map⟩

end SubobjectFamily

/-! ### Total spaces and fibers -/

/-- The total space of a marked fibration is an ∞-category if the base is an ∞-category. -/
theorem quasicategory_total [S.Quasicategory] (Z : MarkedFibration T) :
    Z.1.obj.left.obj.Quasicategory :=
  have : InnerFibration Z.1.obj.hom.hom := Z.2.1
  quasicategory_of_innerFibration Z.1.obj.hom.hom

/-- The total spaces of the marked fibrations. -/
@[expose]
def total [S.Quasicategory] (T : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) : SubobjectFamily T where
  obj Z := ⟨Z.1.obj.left.obj, Z.quasicategory_total⟩
  ι _ := 𝟙 _
  mono_ι _ := inferInstance
  exists_restriction Z Z' := by
    have := kanComplex_hom_markedOver hT Z.1 Z'
    refine ⟨(SSet.equivalenceCoreLiftEquiv _ _).symm (homInclusion Z.1 Z'.1), ?_⟩
    have h := (SSet.equivalenceCoreLiftEquiv _ _).apply_symm_apply (homInclusion Z.1 Z'.1)
    refine (congrArg (fun t ↦ _ ≫ _ ≫ t) (CategoryTheory.Functor.map_id _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans (h.trans ?_)
    exact ((congrArg (_ ≫ ·) (pre_id_app _ _)).trans (Category.comp_id _)).symm

/-- The fibers of a marked fibration are ∞-categories. -/
theorem quasicategory_fiber (s : S _⦋0⦌) (Z : MarkedFibration T) :
    (fiberObj s Z.1).obj.Quasicategory := by
  have : InnerFibration Z.1.obj.hom.hom := Z.2.1
  exact quasicategory_of_innerFibration
    (Limits.pullback.snd Z.1.obj.hom.hom (SSet.const s : Δ[0] ⟶ S))

/-- The fibers of the marked fibrations over a vertex of `S`. -/
@[expose]
def fiber (T : Set ((Δ[1] : SSet.{u}) ⟶ S)) (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)
    (s : S _⦋0⦌) : SubobjectFamily T where
  obj Z := ⟨(fiberObj s Z.1).obj, Z.quasicategory_fiber s⟩
  ι Z := fiberι s Z.1
  mono_ι _ := inferInstance
  exists_restriction Z Z' :=
    have := kanComplex_hom_markedOver hT Z.1 Z'
    exists_fiberRestriction (fiberι s Z.1) (fiberι_comp s Z.1) Z'.1

end

end HigherAlgebra.MarkedOver.MarkedFibration
