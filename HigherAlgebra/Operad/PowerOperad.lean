module

public import HigherAlgebra.Operad.TrivialOperad
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Quasicategory.RelativeNerveCylinder
import HigherToposTheory.Chapter3.RelativeNerveFibrations
import HigherToposTheory.Chapter5.AccessibleProducts

/-!
# The ∞-operad of finite powers of a quasicategory

Every quasicategory `C` is the underlying ∞-category of an ∞-operad over the trivial ∞-operad
(`exists_isInfinityOperad_comp_trivialOperad`).

An inert morphism `f : M ⟶ N` of finite pointed sets gives an injective map from the ordinary
elements of `N` to the ordinary elements of `M`, so it gives a map `C ^ M ⟶ C ^ N` of powers of `C`.
This is a functor from the category of finite pointed sets and inert morphisms to quasicategories.
The ∞-operad is its relative nerve. The fiber over `N` is `C ^ N`, and the transports along the
morphisms `N ⟶ ⟨1⟩` are the projections of the product.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherToposTheory Limits Opposite SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert inert ρ)

/-- The unique element that an inert morphism sends to the ordinary element `j`. -/
private theorem exists_preimage {M N : WideSubcategory inert.{u}} (f : M ⟶ N)
    (j : ULift.{u} (Fin N.obj.arity)) :
    ∃ i : ULift.{u} (Fin M.obj.arity), f.hom.toFun (some i) = some j := by
  obtain ⟨_ | i, hx, -⟩ := f.property j
  · exact absurd (f.hom.map_point.symm.trans hx) (Option.some_ne_none j).symm
  · exact ⟨i, hx⟩

/-- The ordinary element that an inert morphism sends to the ordinary element `j`. -/
private noncomputable def preimage {M N : WideSubcategory inert.{u}} (f : M ⟶ N)
    (j : ULift.{u} (Fin N.obj.arity)) : ULift.{u} (Fin M.obj.arity) :=
  (exists_preimage f j).choose

private theorem toFun_preimage {M N : WideSubcategory inert.{u}} (f : M ⟶ N)
    (j : ULift.{u} (Fin N.obj.arity)) : f.hom.toFun (some (preimage f j)) = some j :=
  (exists_preimage f j).choose_spec

private theorem preimage_eq {M N : WideSubcategory inert.{u}} (f : M ⟶ N)
    {i : ULift.{u} (Fin M.obj.arity)} {j : ULift.{u} (Fin N.obj.arity)}
    (h : f.hom.toFun (some i) = some j) : preimage f j = i :=
  Option.some.inj ((f.property j).unique (toFun_preimage f j) h)

variable (C : SSet.{u})

/-- The powers of `C`, as a functor on finite pointed sets and inert morphisms. -/
private noncomputable def powers : WideSubcategory inert.{u} ⥤ SSet.{u} where
  obj N := ∏ᶜ fun _ : ULift.{u} (Fin N.obj.arity) ↦ C
  map f := Pi.lift fun j ↦ Pi.π _ (preimage f j)
  map_id N := Pi.hom_ext _ _ fun j ↦ by
    rw [Pi.lift_comp_π, Category.id_comp, preimage_eq (𝟙 N) (i := j) rfl]
  map_comp f g := Pi.hom_ext _ _ fun j ↦ by
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π,
      preimage_eq (f ≫ g) (i := preimage f (preimage g j))
        ((congrArg g.hom.toFun (toFun_preimage f _)).trans (toFun_preimage g j))]

/-- The projections of the powers of `C`. -/
private noncomputable def proj (N : WideSubcategory inert.{u}) (j : ULift.{u} (Fin N.obj.arity)) :
    (powers C).obj N ⟶ C :=
  Pi.π (fun _ ↦ C) j

variable {C} in
/-- The map to a power of `C` with given components. -/
private noncomputable def powersLift (N : WideSubcategory inert.{u}) {A : SSet.{u}}
    (f : ULift.{u} (Fin N.obj.arity) → (A ⟶ C)) : A ⟶ (powers C).obj N :=
  Pi.lift f

private theorem powersLift_proj {N : WideSubcategory inert.{u}} {A : SSet.{u}}
    (f : ULift.{u} (Fin N.obj.arity) → (A ⟶ C)) (j) : powersLift N f ≫ proj C N j = f j :=
  Pi.lift_comp_π _ _

private theorem powers_hom_ext {N : WideSubcategory inert.{u}} {A : SSet.{u}}
    {f g : A ⟶ (powers C).obj N} (h : ∀ j, f ≫ proj C N j = g ≫ proj C N j) : f = g :=
  Pi.hom_ext _ _ h

private theorem powers_map_proj {M N : WideSubcategory inert.{u}} (f : M ⟶ N) (j) :
    (powers C).map f ≫ proj C N j = proj C M (preimage f j) :=
  Pi.lift_comp_π _ _

/-- The object `⟨1⟩` of the trivial ∞-operad. -/
private abbrev one : WideSubcategory inert.{u} := ⟨FinitePointed.obj 1⟩

private theorem eq_zero (j : ULift.{u} (Fin one.{u}.obj.arity)) : j = ⟨(0 : Fin 1)⟩ :=
  ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)

/-- The first power of `C` is `C`. -/
private noncomputable def powersOneIso : (powers C).obj one ≅ C where
  hom := proj C one ⟨(0 : Fin 1)⟩
  inv := powersLift one fun _ ↦ 𝟙 C
  hom_inv_id := powers_hom_ext C fun j ↦ by
    rw [Category.assoc, powersLift_proj, Category.id_comp, Category.comp_id, eq_zero j]
  inv_hom_id := powersLift_proj _ _ _

/-- The morphism `ρ N i` in the category of inert morphisms. -/
private abbrev leg (N : WideSubcategory inert.{u}) (i : ULift.{u} (Fin N.obj.arity)) : N ⟶ one :=
  ⟨ρ N.obj i, FinitePointed.isInert_ρ N.obj i⟩

private theorem powers_map_leg_proj (N : WideSubcategory inert.{u}) (i j) :
    (powers C).map (leg N i) ≫ proj C one j = proj C N i := by
  rw [powers_map_proj, preimage_eq (leg N i) (i := i)
    ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N.obj) i _ _).2 rfl)]

/-- The morphisms `ρ N i` give an isomorphism from `C ^ N` to the product of copies of `C ^ 1`. -/
private theorem isIso_lift_powers_map (N : WideSubcategory inert.{u}) :
    IsIso (Pi.lift fun i ↦ (powers C).map (leg N i)) := by
  refine ⟨powersLift N fun i ↦ Pi.π (fun _ ↦ (powers C).obj one) i ≫ proj C one ⟨(0 : Fin 1)⟩,
    powers_hom_ext C fun i ↦ ?_, Pi.hom_ext _ _ fun i ↦ powers_hom_ext C fun j ↦ ?_⟩
  · rw [Category.assoc, powersLift_proj, Pi.lift_comp_π_assoc, Category.id_comp,
      powers_map_leg_proj]
  · rw [Category.id_comp, Category.assoc, Category.assoc, Pi.lift_comp_π_assoc,
      powers_map_leg_proj, powersLift_proj, eq_zero j]

/-- **The ∞-operad of finite powers.** For every quasicategory `C` there is an ∞-operad over the
trivial ∞-operad whose fiber over `⟨1⟩` is isomorphic to `C`. -/
theorem exists_isInfinityOperad_comp_trivialOperad [C.Quasicategory] :
    ∃ (O : SSet.{u}) (_ : O.Quasicategory) (p : O ⟶ nerve (WideSubcategory inert.{u})),
      IsInfinityOperad (p ≫ trivialOperad) ∧
        Nonempty (C ≅ nerveFiber (p ≫ trivialOperad) (FinitePointed.obj 1)) := by
  have hq (N) : ((powers C).obj N).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ ‹_›
  have := RelativeNerve.quasicategory_relativeNerve hq
  let p := relativeNerveProjection (powers C)
  refine ⟨relativeNerve (powers C), this, p, ?_, ?_⟩
  · refine isInfinityOperad_inert.comp_of_categoricalEquivalences
      (RelativeNerve.isCocartesianFibration_relativeNerveProjection hq) fun N T hT ↦ ?_
    obtain ⟨N', rfl⟩ := nerveEquiv.symm.surjective T
    obtain rfl : N'.obj = N := by
      have h : ComposableArrows.mk₀ N'.obj = ComposableArrows.mk₀ N :=
        (ComposableArrows.ext₀ rfl).symm.trans hT
      exact congrArg (fun F : ComposableArrows FinitePointed.{u} 0 ↦ F.obj 0) h
    refine ⟨fun _ ↦ nerveEquiv.symm one, fun i ↦ nerve.edgeMk (leg N' i),
      fun i ↦ (relativeNerveFiberIso (powers C) N').hom ≫ (powers C).map (leg N' i) ≫
        (relativeNerveFiberIso (powers C) one).inv,
      ⟨hT, fun i ↦ ⟨ComposableArrows.ext₁ rfl rfl ?_, isCocartesianEdge_trivialOperad _⟩⟩,
      fun i ↦ ⟨_, isEdgeTransport_relativeNerveProjection (powers C) (leg N' i) hq⟩, ?_⟩
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · have := isIso_lift_powers_map C N'
      let E := Pi.mapIso fun _ : ULift.{u} (Fin N'.obj.arity) ↦
        (relativeNerveFiberIso (powers C) one).symm
      have h : Pi.lift (fun i ↦ (relativeNerveFiberIso (powers C) N').hom ≫
          (powers C).map (leg N' i) ≫ (relativeNerveFiberIso (powers C) one).inv) =
            (relativeNerveFiberIso (powers C) N').hom ≫
              Pi.lift (fun i ↦ (powers C).map (leg N' i)) ≫ E.hom :=
        Pi.hom_ext _ _ fun i ↦ by simp [E]
      rw [h]
      exact MorphismProperty.of_isIso _ _
  · let c : (Δ[0] : SSet.{u}) ⟶ nerve (WideSubcategory inert.{u}) :=
      SSet.const (ComposableArrows.mk₀ one)
    have h : c ≫ trivialOperad = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :=
      (SSet.const_comp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl))
    have h' : IsPullback (relativeNerveFiberInclusion (powers C) one)
        (stdSimplex.isTerminalObj₀.from _) (p ≫ trivialOperad) (c ≫ trivialOperad) :=
      IsPullback.of_isLimit (PullbackCone.isLimitOfCompMono p c trivialOperad _
        (isPullback_relativeNerveFiber (powers C) one).isLimit)
    rw [h] at h'
    exact ⟨(powersOneIso C).symm ≪≫ h'.isoPullback⟩

end HigherAlgebra.Operad
