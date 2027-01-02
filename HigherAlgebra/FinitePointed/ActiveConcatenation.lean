module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Operad.StrictConcatenation
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HigherAlgebra.FinitePointed.Active

/-!
# Active maps to an ordered sum

The ordered sum of finite pointed sets is a functor on families of active maps. An active map to the
ordered sum of `n` copies of `⟨1⟩` is the same as a family of `n` finite pointed sets. We express
this by an equivalence of slice categories.
-/

public section

open CategoryTheory
open HigherAlgebra.Operad.StrictConcatenation

universe u

namespace HigherAlgebra.FinitePointed

/-- The property of maps which send only the basepoint to the basepoint. -/
@[expose] def activeMaps : MorphismProperty FinitePointed.{u} := fun _ _ f ↦ IsActive f

/-- Identities are active and composites of active maps are active. -/
instance : activeMaps.{u}.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := FinitePointed.active_comp _ _ _ f g hf hg

section Functions

variable {L M N : WideSubcategory activeMaps.{u}}

/-- The function on elements which is given by an active map. -/
private noncomputable def onElements (f : M ⟶ N) (x : Fin M.obj.arity) : Fin N.obj.arity :=
  (((active_iff_exists _ _ _).1 f.2).choose ⟨x⟩).down

private theorem toFun_some (f : M ⟶ N) (x : ULift.{u} (Fin M.obj.arity)) :
    f.1.toFun (some x) = some ⟨onElements f x.down⟩ :=
  ((active_iff_exists _ _ _).1 f.2).choose_spec x

private theorem onElements_eq {f : M ⟶ N} {x : Fin M.obj.arity} {y : Fin N.obj.arity}
    (h : f.1.toFun (some ⟨x⟩) = some ⟨y⟩) : onElements f x = y :=
  congrArg ULift.down (Option.some.inj ((toFun_some f ⟨x⟩).symm.trans h))

private theorem hom_ext_onElements {f g : M ⟶ N} (h : ∀ x, onElements f x = onElements g x) :
    f = g := by
  refine WideSubcategory.hom_ext _ (Pointed.Hom.ext (funext fun x ↦ ?_))
  cases x with
  | none => exact f.1.map_point.trans g.1.map_point.symm
  | some x => rw [toFun_some, toFun_some, h]

private theorem onElements_comp (f : L ⟶ M) (g : M ⟶ N) (x : Fin L.obj.arity) :
    onElements (f ≫ g) x = onElements g (onElements f x) :=
  onElements_eq ((congrArg g.1.toFun (toFun_some f ⟨x⟩)).trans (toFun_some g _))

/-- The active map which is given by a function on elements. -/
private def ofFunction (k : Fin M.obj.arity → Fin N.obj.arity) : M ⟶ N :=
  ⟨typeToPointed.map (TypeCat.ofHom fun x ↦ ⟨k x.down⟩),
    (active_iff_exists _ _ _).2 ⟨fun x ↦ ⟨k x.down⟩, fun _ ↦ rfl⟩⟩

private theorem onElements_ofFunction (k : Fin M.obj.arity → Fin N.obj.arity)
    (x : Fin M.obj.arity) : onElements (ofFunction k) x = k x := onElements_eq rfl

/-- A bijection of elements gives an isomorphism in the category of active maps. -/
private def isoOfEquiv (e : Fin M.obj.arity ≃ Fin N.obj.arity) : M ≅ N where
  hom := ofFunction e
  inv := ofFunction e.symm
  hom_inv_id := hom_ext_onElements fun x ↦ by
    rw [onElements_comp, onElements_ofFunction, onElements_ofFunction, e.symm_apply_apply]
    exact (onElements_eq rfl).symm
  inv_hom_id := hom_ext_onElements fun x ↦ by
    rw [onElements_comp, onElements_ofFunction, onElements_ofFunction, e.apply_symm_apply]
    exact (onElements_eq rfl).symm

end Functions

variable {n : ℕ}

private theorem finConcatMap_some {M N : Fin n → WideSubcategory activeMaps.{u}} (f : M ⟶ N)
    (x : ULift.{u} (Fin (finConcatObj fun j ↦ (M j).obj).arity)) :
    (finConcatMap fun j ↦ (f j).1).toFun (some x) =
      some ⟨finSigmaFinEquiv (Sigma.map id (fun j ↦ onElements (f j))
        (finSigmaFinEquiv.symm x.down))⟩ := by
  dsimp only [finConcatMap]
  rw [toFun_some]
  rfl

/-- The ordered sum of finite pointed sets, as a functor on families of active maps. -/
@[expose] def activeConcat (n : ℕ) :
    (Fin n → WideSubcategory activeMaps.{u}) ⥤ WideSubcategory activeMaps.{u} where
  obj M := ⟨finConcatObj fun j ↦ (M j).obj⟩
  map f := ⟨finConcatMap fun j ↦ (f j).1, by
    exact (active_iff_exists _ _ _).2 ⟨_, finConcatMap_some f⟩⟩
  map_id M := WideSubcategory.hom_ext _ ((finConcatFunctor n).map_id fun j ↦ (M j).obj)
  map_comp f g := WideSubcategory.hom_ext _
    ((finConcatFunctor n).map_comp (fun j ↦ (f j).1) fun j ↦ (g j).1)

/-- The family which consists of `n` copies of `⟨1⟩`. -/
@[expose] def unitFamily (n : ℕ) : Fin n → WideSubcategory activeMaps.{u} := fun _ ↦ ⟨.obj 1⟩

private theorem onElements_activeConcat {M N : Fin n → WideSubcategory activeMaps.{u}} (f : M ⟶ N)
    (j : Fin n) (x : Fin (M j).obj.arity) :
    onElements ((activeConcat n).map f) (finSigmaFinEquiv ⟨j, x⟩) =
      finSigmaFinEquiv ⟨j, onElements (f j) x⟩ :=
  onElements_eq ((finConcatMap_some f _).trans (by rw [Equiv.symm_apply_apply]; rfl))

/-- Maps to `⟨1⟩` are equal. -/
private theorem hom_ext_unit {M : WideSubcategory activeMaps.{u}} (f g : M ⟶ ⟨.obj 1⟩) : f = g :=
  hom_ext_onElements fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- Concatenation of families of active maps to the one-point set is faithful. -/
instance : (Over.post (X := unitFamily.{u} n) (activeConcat n)).Faithful where
  map_injective {Y Y'} g g' h := by
    refine Over.OverMorphism.ext (funext fun j ↦ hom_ext_onElements fun x ↦ ?_)
    have h' := congrArg (fun k ↦ onElements k.left (finSigmaFinEquiv ⟨j, x⟩)) h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective
      ((onElements_activeConcat g.left j x).symm.trans
        (h'.trans (onElements_activeConcat g'.left j x))))).2

/-- Concatenation of families of active maps to the one-point set is full. -/
instance : (Over.post (X := unitFamily.{u} n) (activeConcat n)).Full where
  map_surjective {Y Y'} m := by
    have hm (j : Fin n) (x : Fin (Y.left j).obj.arity) : ∃ y : Fin (Y'.left j).obj.arity,
        onElements m.left (finSigmaFinEquiv ⟨j, x⟩) = finSigmaFinEquiv ⟨j, y⟩ := by
      obtain ⟨⟨j', y⟩, hy⟩ := finSigmaFinEquiv.surjective
        (onElements m.left (finSigmaFinEquiv ⟨j, x⟩))
      have h := (onElements_comp m.left _ _).symm.trans
        (congrArg (onElements · (finSigmaFinEquiv ⟨j, x⟩)) (Over.w m))
      rw [← hy] at h
      obtain rfl : j' = j := congrArg Sigma.fst (finSigmaFinEquiv.injective
        ((onElements_activeConcat Y'.hom j' y).symm.trans
          (h.trans (onElements_activeConcat Y.hom j x))))
      exact ⟨y, hy.symm⟩
    choose g hg using hm
    refine ⟨Over.homMk (fun j ↦ ofFunction (g j)) (funext fun j ↦ hom_ext_unit _ _),
      Over.OverMorphism.ext (hom_ext_onElements fun z ↦ ?_)⟩
    obtain ⟨⟨j, x⟩, rfl⟩ := finSigmaFinEquiv.surjective z
    refine (onElements_activeConcat _ j x).trans (.trans ?_ (hg j x).symm)
    exact congrArg (fun y ↦ finSigmaFinEquiv ⟨j, y⟩) (onElements_ofFunction (g j) x)

/-- Each active map to the set with `n` points is isomorphic to a concatenation. -/
instance : (Over.post (X := unitFamily.{u} n) (activeConcat n)).EssSurj where
  mem_essImage Z := by
    let c (x : Fin Z.left.obj.arity) : Fin n := (finSigmaFinEquiv.symm (onElements Z.hom x)).1
    let F (j : Fin n) := {x // c x = j}
    let M : Fin n → WideSubcategory activeMaps.{u} := fun j ↦ ⟨.obj (Nat.card (F j))⟩
    let e₀ : (Σ j, Fin (Nat.card (F j))) ≃ Fin Z.left.obj.arity :=
      (Equiv.sigmaCongrRight fun j ↦ (Finite.equivFin (F j)).symm).trans (Equiv.sigmaFiberEquiv c)
    let g : M ⟶ unitFamily n := fun j ↦ ofFunction fun _ ↦ (0 : Fin 1)
    refine ⟨Over.mk g, ⟨Over.isoMk (isoOfEquiv (finSigmaFinEquiv.symm.trans e₀))
      (hom_ext_onElements fun z ↦ ?_)⟩⟩
    obtain ⟨⟨j, x⟩, rfl⟩ := finSigmaFinEquiv.surjective z
    refine (onElements_comp _ _ _).trans (.trans ?_ (onElements_activeConcat g j x).symm)
    refine (congrArg (onElements Z.hom) ((onElements_ofFunction _ _).trans
      (congrArg e₀ (Equiv.symm_apply_apply _ _)))).trans (finSigmaFinEquiv.symm.injective ?_)
    rw [Equiv.symm_apply_apply]
    exact Sigma.ext ((Finite.equivFin (F j)).symm x).2
      (Subsingleton.helim (α := Fin 1) (β := Fin 1) rfl _ _)

/-- An active map to the ordered sum of `n` copies of `⟨1⟩` is the same as a family of `n` finite
pointed sets. -/
instance isEquivalence_overPost_activeConcat (n : ℕ) :
    (Over.post (X := unitFamily.{u} n) (activeConcat n)).IsEquivalence where

end HigherAlgebra.FinitePointed
