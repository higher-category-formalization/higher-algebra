module

public import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherToposTheory.Chapter3.MarkedInternalHom
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Right adjoints for functors over marked bases

A functor between marked slices that lifts a left adjoint of marked simplicial sets
has a right adjoint. To recover the map between bases, apply the lift to the identity
of the source base. The lift is then naturally isomorphic to applying the original
left adjoint in the slice and composing with that map.

In particular, if forgetting the base is strong monoidal, tensoring with any fixed
object has a right adjoint in each variable. This supplies the closedness conditions
of HTT A.3.1.2 for the marked product in HA 2.2.5.7.
-/

open CategoryTheory MonoidalCategory
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u v

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- A lift of a left adjoint along the forgetful functors of two marked slices
is a left adjoint. The two markings only have to contain the constant edges. -/
public theorem isLeftAdjoint_of_forgetBase_iso
    {S' : SSet.{v}} {T' : Set ((Δ[1] : SSet.{v}) ⟶ S')}
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)
    (hT' : ∀ s : S' _⦋0⦌, SSet.const s ∈ T')
    (F : MarkedOver T ⥤ MarkedOver T') (L : MarkedSSet.{u} ⥤ MarkedSSet.{v})
    [L.IsLeftAdjoint] (e : forgetBase T ⋙ L ≅ F ⋙ forgetBase T') :
    F.IsLeftAdjoint := by
  let A : MarkedSSet.{u} := ⟨S, T, hT⟩
  let B : MarkedSSet.{v} := ⟨S', T', hT'⟩
  let I : MarkedOver T := ⟨MarkedSSetOver.mk A (𝟙 S), fun g hg ↦ by
    exact (congrArg (· ∈ T) (Category.comp_id (show (Δ[1] : SSet.{u}) ⟶ S from g))).mpr hg⟩
  let p : L.obj A ⟶ B := (e.app I).hom ≫ ((toOver B).obj (F.obj I)).hom
  have := toOver_isEquivalence A
  have := toOver_isEquivalence B
  have eq (X : MarkedOver T) :
      (e.app X).hom ≫ ((toOver B).obj (F.obj X)).hom =
        L.map ((toOver A).obj X).hom ≫ p := by
    let f : X ⟶ I := ObjectProperty.homMk (Over.homMk ((toOver A).obj X).hom
      (MarkedSSet.hom_ext (Category.comp_id X.obj.hom.hom)))
    have nat : L.map ((toOver A).obj X).hom ≫ (e.app I).hom =
        (e.app X).hom ≫ ((toOver B).map (F.map f)).left := e.hom.naturality f
    let q := ((toOver B).obj (F.obj I)).hom
    symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ q) nat).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg ((e.app X).hom ≫ ·) (Over.w ((toOver B).map (F.map f))))
  apply (Functor.isLeftAdjoint_comp_iff_left F (toOver B)).mp
  let G := toOver A ⋙ Over.post L ⋙ Over.map p
  let i : G ≅ F ⋙ toOver B := NatIso.ofComponents
    (fun X ↦ Over.isoMk (e.app X) (eq X)) (by
      intro X Y f
      exact Over.OverMorphism.ext (e.hom.naturality f))
  exact Functor.isLeftAdjoint_of_iso i

variable [MonoidalCategory (MarkedOver T)]

/-- Tensoring on the left in a marked slice has a right adjoint if forgetting the base
is strong monoidal. -/
public theorem isLeftAdjoint_tensorLeft_of_coreMonoidal
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) (c : (forgetBase T).CoreMonoidal)
    (X : MarkedOver T) : (tensorLeft X).IsLeftAdjoint :=
  isLeftAdjoint_of_forgetBase_iso hT hT _ (tensorLeft X.obj.left)
    (NatIso.ofComponents (c.μIso X) fun f ↦ c.μIso_hom_natural_right X f)

/-- Tensoring on the right in a marked slice has a right adjoint under the same hypothesis.
No symmetry on the slice is needed. -/
public theorem isLeftAdjoint_tensorRight_of_coreMonoidal
    (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T) (c : (forgetBase T).CoreMonoidal)
    (X : MarkedOver T) : (tensorRight X).IsLeftAdjoint :=
  isLeftAdjoint_of_forgetBase_iso hT hT _ (tensorRight X.obj.left)
    (NatIso.ofComponents (fun Y ↦ c.μIso Y X) fun f ↦ c.μIso_hom_natural_left f X)

end HigherAlgebra.MarkedOver
