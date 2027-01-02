module

public import HigherAlgebra.FinitePointed.ActiveConcatenation
-- The private theorem `actSub_eq_preimage` describes the active part as a preimage.
import all HigherAlgebra.Operad.ActiveFiberComparison
-- The private theorem `mono_nerveMap` says that faithful inclusions give monomorphisms of nerves.
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits

/-!
# The nerve of the category of active maps

The active part of a simplicial set `X` over the nerve of the category of finite pointed sets is the
base change of `X` to the nerve of the category of active maps.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.FinitePointed (activeMaps activeConcat)
open HigherAlgebra.Operad.StrictConcatenation
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

/-- The nerve of the category of finite pointed sets and active maps. -/
abbrev activeNerve : SSet.{u} := nerve (WideSubcategory activeMaps.{u})

/-- The inclusion of the active maps into all maps of finite pointed sets. -/
abbrev activeNerveInclusion : activeNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (wideSubcategoryInclusion activeMaps.{u})

/-- The inclusion of the nerve of active maps is a monomorphism. -/
instance : Mono activeNerveInclusion.{u} :=
  HigherToposTheory.mono_nerveMap _ fun _ _ h ↦ WideSubcategory.ext h

variable {X Y T : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})

private theorem exists_activeProjection :
    ∃ f : (actSub p : SSet.{u}) ⟶ activeNerve.{u}, IsPullback (actSub p).ι f p
      activeNerveInclusion := by
  let R : FinitePointed.nerve.{u}.Subcomplex := .range activeNerveInclusion
  have hp : actSub p = R.preimage p := ActiveFiberComparison.actSub_eq_preimage p
  have key (A : X.Subcomplex) (hA : A = R.preimage p) :
      ∃ f : (A : SSet.{u}) ⟶ activeNerve.{u}, IsPullback A.ι f p activeNerveInclusion := by
    subst hA
    have h := (R.isPullback_fromPreimage p).flip
    refine ⟨R.fromPreimage p ≫ inv (Subcomplex.toRange activeNerveInclusion), ?_⟩
    exact h.of_iso (Iso.refl _) (Iso.refl _) (asIso (Subcomplex.toRange activeNerveInclusion)).symm
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp; rfl)
  exact key _ hp

/-- The map from the active part of `X` to the nerve of the category of active maps. -/
def activeProjection : (actSub p : SSet.{u}) ⟶ activeNerve.{u} :=
  (exists_activeProjection p).choose

/-- The active part is the base change to the category of active maps. -/
theorem isPullback_activeProjection :
    IsPullback (actSub p).ι (activeProjection p) p activeNerveInclusion :=
  (exists_activeProjection p).choose_spec

/-- The nerve of the category of families of `n` finite pointed sets and active maps. -/
abbrev activeFamilyNerve (n : ℕ) : SSet.{u} := nerve (Fin n → WideSubcategory activeMaps.{u})

/-- A map to the nerve of a category of families is given by its members. -/
def familyLift {n : ℕ} (a : Fin n → (T ⟶ activeNerve.{u})) : T ⟶ activeFamilyNerve n where
  app m := TypeCat.ofHom fun x ↦ Functor.pi' fun i ↦ (a i).app m x
  naturality {m m'} g := by
    ext x
    have h : (fun i ↦ (a i).app m' (T.map g x)) =
        fun i ↦ activeNerve.{u}.map g ((a i).app m x) :=
      funext fun i ↦ ConcreteCategory.congr_hom ((a i).naturality g) x
    change Functor.pi' (fun i ↦ (a i).app m' (T.map g x)) = _
    rw [h]
    rfl

/-- The members of the map to the nerve of a category of families. -/
@[reassoc]
theorem familyLift_eval {n : ℕ} (a : Fin n → (T ⟶ activeNerve.{u})) (i : Fin n) :
    familyLift a ≫ nerveMap (Pi.eval (fun _ ↦ WideSubcategory activeMaps.{u}) i) = a i := by
  ext m x
  rfl

/-- Maps to the nerve of a category of families are equal if their members are equal. -/
theorem family_hom_ext {n : ℕ} {f g : T ⟶ activeFamilyNerve.{u} n}
    (h : ∀ i, f ≫ nerveMap (Pi.eval _ i) = g ≫ nerveMap (Pi.eval _ i)) : f = g := by
  have h' (k : T ⟶ activeFamilyNerve.{u} n) :
      k = familyLift fun i ↦ k ≫ nerveMap (Pi.eval _ i) := by
    ext m x
    rfl
  rw [h' f, h' g, funext h]

/-- The map from the nerve of the category of families of active maps to the product of the nerves
of the category of finite pointed sets. Its components are the members of a family. -/
def familyNerveMap (n : ℕ) : activeFamilyNerve.{u} n ⟶
    ∏ᶜ fun _ : Fin n ↦ FinitePointed.nerve.{u} :=
  Pi.lift fun i ↦ nerveMap (Pi.eval (fun _ ↦ WideSubcategory activeMaps.{u}) i) ≫
    activeNerveInclusion

/-- The members of a family of active maps. -/
@[reassoc]
theorem familyNerveMap_π (n : ℕ) (i : Fin n) :
    familyNerveMap.{u} n ≫ Pi.π _ i =
      nerveMap (Pi.eval (fun _ ↦ WideSubcategory activeMaps.{u}) i) ≫ activeNerveInclusion :=
  Pi.lift_comp_π _ i

/-- The ordered sum of active maps agrees with the ordered sum of all maps. -/
theorem nerveMap_activeConcat (n : ℕ) :
    nerveMap (activeConcat.{u} n) ≫ activeNerveInclusion =
      familyNerveMap n ≫ finConcatNerve n := by
  ext m x
  have h : (fun j : Fin n ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m
      ((familyNerveMap n).app m x)) = fun j ↦ x ⋙ Pi.eval (fun _ ↦ WideSubcategory activeMaps.{u})
        j ⋙ wideSubcategoryInclusion activeMaps.{u} :=
    funext fun j ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (familyNerveMap_π n j) m) x
  change _ = Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m
      ((familyNerveMap n).app m x)) ⋙ finConcatFunctor n
  rw [h]
  rfl

end

end HigherAlgebra.Operad
