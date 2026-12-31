module

public import HigherAlgebra.MarkedSimplicialSet.Tensor

/-!
# Simplicial tensor comparisons for marked products

Write `X ⊗ K` for the tensor of `X : MarkedOver T` with a simplicial set `K`. Its underlying
marked simplicial set is the product of `X` and the fully marked `K`. A `TensorStrength L`
identifies `L X ⊗ K` with `L (X ⊗ K)` naturally in both arguments. We require compatibility
with the projection and the diagonal because these define constant families and composition
of families of maps, respectively.

Suppose forgetting the base identifies `L` naturally with taking the product on the right
by a fixed marked simplicial set `E`. To construct `rightStrength`, interchange `E` and the
parameter. Naturality of the given identification for the projection `X ⊗ K ⟶ X` makes
this interchange a map over the base. A transformation given by a fixed point of `E`
respects the resulting comparison (`rightStrength_unit`).
-/

open CategoryTheory MonoidalCategory
open HigherToposTheory (MarkedSSet)
open HigherToposTheory.MarkedSSet (sharp)
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- A natural isomorphism preserving the projection and diagonal of the simplicial tensor. -/
public structure TensorStrength (L : MarkedOver T ⥤ MarkedOver T) where
  /-- Moving the simplicial parameter through the functor. -/
  e (X : MarkedOver T) (K : SSet.{u}) :
    ((tensor T).obj (L.obj X)).obj K ≅ L.obj (((tensor T).obj X).obj K)
  /-- Naturality in the simplicial parameter. -/
  param (X : MarkedOver T) {K K' : SSet.{u}} (i : K ⟶ K') :
    ((tensor T).obj (L.obj X)).map i ≫ (e X K').hom =
      (e X K).hom ≫ L.map (((tensor T).obj X).map i)
  /-- Naturality in the marked object. -/
  natural {X Y : MarkedOver T} (f : X ⟶ Y) (K : SSet.{u}) :
    ((tensor T).map (L.map f)).app K ≫ (e Y K).hom =
      (e X K).hom ≫ L.map (((tensor T).map f).app K)
  /-- Discarding the parameter commutes with the comparison. -/
  proj (X : MarkedOver T) (K : SSet.{u}) :
    (e X K).hom ≫ L.map (tensorFst X K) = tensorFst (L.obj X) K
  /-- Duplicating the parameter commutes with the comparison. -/
  diag (X : MarkedOver T) (K : SSet.{u}) :
    tensorDiag (L.obj X) K ≫ ((tensor T).map (e X K).hom).app K ≫
      (e (((tensor T).obj X).obj K) K).hom = (e X K).hom ≫ L.map (tensorDiag X K)

variable
  (L : MarkedOver T ⥤ MarkedOver T) (E : MarkedSSet.{u})
  (e : ∀ X : MarkedOver T, X.obj.left ⊗ E ≅ (L.obj X).obj.left)
  (he : ∀ {X Y : MarkedOver T} (f : X ⟶ Y),
    (e X).hom ≫ (L.map f).hom.left = (f.hom.left ▷ E) ≫ (e Y).hom)

private abbrev param (X : MarkedOver T) (K : SSet.{u}) := ((tensor T).obj X).obj K

-- Exchange the right factor with the parameter before applying the given isomorphism.
private abbrev flipLast (X D K : MarkedSSet.{u}) : (X ⊗ D) ⊗ K ≅ (X ⊗ K) ⊗ D :=
  (α_ X D K) ≪≫ (Iso.refl X ⊗ᵢ (β_ D K)) ≪≫ (α_ X K D).symm

private def comparison (X : MarkedOver T) (K : SSet.{u}) :
    (L.obj X).obj.left ⊗ sharp.obj K ≅ (L.obj (param X K)).obj.left :=
  ((e X).symm ⊗ᵢ Iso.refl (sharp.obj K)) ≪≫
    flipLast X.obj.left E (sharp.obj K) ≪≫ e (param X K)

private theorem comparison_eq (X : MarkedOver T) (K : SSet.{u}) :
    ((e X).hom ▷ sharp.obj K) ≫ (comparison L E e X K).hom =
    (flipLast X.obj.left E (sharp.obj K)).hom ≫ (e (param X K)).hom := by
  change _ ≫ ((e X).inv ⊗ₘ 𝟙 (sharp.obj K)) ≫ (flipLast _ _ _).hom ≫ (e (param X K)).hom = _
  rw [tensorHom_id, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

include he in
private theorem comparison_proj (X : MarkedOver T) (K : SSet.{u}) :
    (comparison L E e X K).hom ≫ (L.map (tensorFst X K)).hom.left =
      fst (L.obj X).obj.left (sharp.obj K) := by
  apply (cancel_epi ((e X).hom ▷ sharp.obj K)).mp
  rw [CartesianMonoidalCategory.whiskerRight_fst (e X).hom, ← Category.assoc, comparison_eq]
  erw [Category.assoc, he (tensorFst X K)]
  change (flipLast _ _ _).hom ≫ (fst X.obj.left (sharp.obj K) ▷ E) ≫ (e X).hom = _
  rw [← Category.assoc]
  rfl

private def comparisonOver (X : MarkedOver T) (K : SSet.{u})
    (h : (comparison L E e X K).hom ≫ (L.map (tensorFst X K)).hom.left =
      fst (L.obj X).obj.left (sharp.obj K)) :
    param (L.obj X) K ≅ L.obj (param X K) :=
  ObjectProperty.isoMk _ (Over.isoMk (comparison L E e X K) (by
    erw [← Over.w (L.map (tensorFst X K)).hom, ← Category.assoc, h]
    rfl))

include he in
private theorem comparison_map (X : MarkedOver T) (K : SSet.{u}) {Y : MarkedOver T}
    (f : param X K ⟶ Y) :
    ((e X).hom ▷ sharp.obj K) ≫ (comparison L E e X K).hom ≫ (L.map f).hom.left =
    (flipLast X.obj.left E (sharp.obj K)).hom ≫ (f.hom.left ▷ E) ≫ (e Y).hom := by
  rw [← Category.assoc, comparison_eq]
  exact (Category.assoc _ _ _).trans
    (congrArg ((flipLast X.obj.left E (sharp.obj K)).hom ≫ ·) (he f))

include he in
private theorem comparison_param (X : MarkedOver T) {K K' : SSet.{u}} (i : K ⟶ K') :
    ((L.obj X).obj.left ◁ sharp.map i) ≫ (comparison L E e X K').hom =
      (comparison L E e X K).hom ≫ (L.map (((tensor T).obj X).map i)).hom.left := by
  apply (cancel_epi ((e X).hom ▷ sharp.obj K)).mp
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, comparison_eq,
    comparison_map L E e he X K (((tensor T).obj X).map i)]
  rfl

include he in
private theorem comparison_natural {X Y : MarkedOver T} (f : X ⟶ Y) (K : SSet.{u}) :
    ((L.map f).hom.left ▷ sharp.obj K) ≫ (comparison L E e Y K).hom =
      (comparison L E e X K).hom ≫ (L.map (((tensor T).map f).app K)).hom.left := by
  apply (cancel_epi ((e X).hom ▷ sharp.obj K)).mp
  rw [← Category.assoc, ← comp_whiskerRight, he f, comp_whiskerRight, Category.assoc, comparison_eq,
    comparison_map L E e he X K (((tensor T).map f).app K)]
  rfl

include he in
private theorem comparison_diag (X : MarkedOver T) (K : SSet.{u}) :
    lift (𝟙 _) (snd (L.obj X).obj.left (sharp.obj K)) ≫
      ((comparison L E e X K).hom ▷ sharp.obj K) ≫ (comparison L E e (param X K) K).hom =
      (comparison L E e X K).hom ≫ (L.map (tensorDiag X K)).hom.left := by
  apply (cancel_epi ((e X).hom ▷ sharp.obj K)).mp
  rw [comparison_map L E e he X K (tensorDiag X K)]
  have h : ((e X).hom ▷ sharp.obj K) ≫
      lift (𝟙 _) (snd (L.obj X).obj.left (sharp.obj K)) ≫
      ((comparison L E e X K).hom ▷ sharp.obj K) =
      lift ((flipLast X.obj.left E (sharp.obj K)).hom ≫ (e (param X K)).hom)
        (snd (X.obj.left ⊗ E) (sharp.obj K)) := by
    rw [← comparison_eq]
    rfl
  rw [← Category.assoc _ _ (comparison L E e (param X K) K).hom, ← Category.assoc, ← Category.assoc,
    Category.assoc _ (lift _ _) (_ ▷ _), h]
  let p : (X.obj.left ⊗ E) ⊗ sharp.obj K ⟶
      ((param X K).obj.left ⊗ E) ⊗ sharp.obj K :=
    lift (flipLast X.obj.left E (sharp.obj K)).hom (snd _ _)
  exact congrArg (p ≫ ·) (comparison_eq L E e (param X K) K)

/-- Any endofunctor acting on the underlying marked simplicial set as product
with a fixed factor carries the canonical simplicial tensor comparison. -/
public def rightStrength : TensorStrength L where
  e X K := comparisonOver L E e X K (comparison_proj L E e he X K)
  param X {_ _} i :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (comparison_param L E e he X i))
  natural f K :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (comparison_natural L E e he f K))
  proj X K := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (comparison_proj L E e he X K))
  diag X K := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (comparison_diag L E e he X K))

include he in
/-- A transformation given by a fixed point of the right factor respects the tensor comparison. -/
public theorem rightStrength_unit (η : 𝟭 _ ⟶ L) (p : 𝟙_ MarkedSSet.{u} ⟶ E)
    (hp : ∀ X, (η.app X).hom.left ≫ (e X).inv =
      (ρ_ X.obj.left).inv ≫ X.obj.left ◁ p) (X : MarkedOver T) (K : SSet.{u}) :
    ((tensor T).map (η.app X)).app K ≫ ((rightStrength L E e he).e X K).hom =
      η.app (((tensor T).obj X).obj K) := by
  have eq (Y : MarkedOver T) : (η.app Y).hom.left =
      ((ρ_ Y.obj.left).inv ≫ Y.obj.left ◁ p) ≫ (e Y).hom :=
    (Iso.comp_inv_eq _).mp (hp Y)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change ((η.app X).hom.left ▷ sharp.obj K) ≫ (comparison L E e X K).hom =
    (η.app (param X K)).hom.left
  rw [eq X, eq (param X K), comp_whiskerRight, Category.assoc, comparison_eq]
  rfl

end
end HigherAlgebra.MarkedOver
