module

public import HigherAlgebra.Localization.SimplexFibers
public import HigherAlgebra.SimplicialSet.PresheafElements
import HigherAlgebra.Localization.EquivalenceCylinders

/-!
# Equivalences between elements of simplicial presheaves

A map of simplicial presheaves `η : P ⟶ Q` on a small category `C` gives a map between the
simplicial objects `elementsOver P` and `elementsOver Q` over the nerve of `C`. The simplices of
`elementsOver P` over a chain of `C` are the simplices of the value of `P` at the last object of the
chain. So the map of the diagonals is an equivalence after inverting any set of morphisms of `C`, if
`η` is a weak homotopy equivalence at every object.

We also show that the inclusions of two elements of a presheaf of sets are equivalences after
inverting `W` at the same time, if there is a morphism in `W` between the two elements.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory MonoidalCategory
open CartesianMonoidalCategory
open HigherAlgebra.Localization
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {C : Type u} [SmallCategory C]

/-- The map between the elements that belongs to a map of simplicial presheaves. -/
@[expose] def elementsOverMap {P Q : Cᵒᵖ ⥤ SSet.{u}} (η : P ⟶ Q) :
    elementsOver P ⟶ elementsOver Q where
  app q := Over.homMk
    (nerveMap (NatTrans.mapElements (Functor.whiskerRight η ((evaluation _ _).obj q))).op) rfl
  naturality p q α := by
    ext1
    refine congrArg (fun β ↦ nerveMap (NatTrans.mapElements β).op)
      (?_ : Functor.whiskerLeft P ((evaluation _ _).map α) ≫
        Functor.whiskerRight η ((evaluation _ _).obj q) =
          Functor.whiskerRight η ((evaluation _ _).obj p) ≫
            Functor.whiskerLeft Q ((evaluation _ _).map α))
    ext X x
    exact (η.app X).naturality_apply α x

namespace PresheafElements

section Chains

variable {F : Cᵒᵖ ⥤ Type u} {n : ℕ} (τ : ComposableArrows C n)

/-- A chain of elements is determined by the chain of objects and the element at the last
object. -/
theorem chain_injective : Function.Injective (chain (F := F) τ) := by
  intro x x' h
  have h₁ : F.elementsMk (op (τ.obj (Fin.last n))) _ = F.elementsMk (op (τ.obj (Fin.last n))) _ :=
    congrArg (fun c : ComposableArrows F.Elementsᵒᵖ n ↦ (c.obj (Fin.last n)).unop) h
  have h₂ := eq_of_heq (Functor.Elements.mk.inj h₁).2
  exact (chain_last τ x).symm.trans (h₂.trans (chain_last τ x'))

/-- Every chain of elements over `τ` comes from an element at the last object of `τ`. -/
theorem exists_chain_eq {c : ComposableArrows F.Elementsᵒᵖ n}
    (hc : c ⋙ (Functor.Elements.π F).leftOp = τ) : ∃ x, chain τ x = c := by
  subst hc
  exact ⟨_, chain_eq c⟩

/-- A map of presheaves sends the chain of an element to the chain of its image. -/
theorem chain_mapElements {G : Cᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (x : F.obj (op (τ.obj (Fin.last n)))) :
    chain τ x ⋙ (NatTrans.mapElements η).op = chain τ (η.app _ x) :=
  (chain_eq (chain τ x ⋙ (NatTrans.mapElements η).op)).symm.trans
    (congrArg (fun y ↦ chain τ (η.app _ y)) (chain_last τ x))

end Chains

end PresheafElements

/-- The simplices of the elements of `P` over a chain `τ` are the simplices of the value of `P` at
the last object of `τ`. -/
private noncomputable def simplexFiberIso (P : Cᵒᵖ ⥤ SSet.{u}) {n : ℕ} (τ : ComposableArrows C n) :
    P.obj (op (τ.obj (Fin.last n))) ≅
      simplexFiber (n := op ⦋n⦌) (elementsOver P) (τ : (nerve C) _⦋n⦌) :=
  NatIso.ofComponents (fun m ↦ (Equiv.ofBijective
    (fun x ↦ (⟨PresheafElements.chain (F := P ⋙ (evaluation _ _).obj m) τ x, rfl⟩ :
      (simplexFiber (n := op ⦋n⦌) (elementsOver P) (τ : (nerve C) _⦋n⦌)).obj m))
    ⟨fun x y h ↦ PresheafElements.chain_injective τ (congrArg Subtype.val h), fun c ↦ by
      obtain ⟨x, hx⟩ := PresheafElements.exists_chain_eq τ c.2
      exact ⟨x, Subtype.ext hx⟩⟩).toIso) fun {m l} β ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (PresheafElements.chain_mapElements τ
          (Functor.whiskerLeft P ((evaluation _ _).map β)) x).symm

/-- If a map of simplicial presheaves is a weak homotopy equivalence at every object, then the map
of the diagonals of the elements is an equivalence after inverting any set of morphisms. -/
theorem isEquivalenceAfterInverting_diagonalOverMap_elementsOverMap {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (η : P ⟶ Q) (hη : ∀ X, simplicialGeometricWeakEquivalences (η.app X))
    (W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)) :
    IsEquivalenceAfterInverting W (diagonalOverMap (elementsOverMap η)) := by
  refine isEquivalenceAfterInverting_diagonalOverMap_of_simplexFibers _ fun n τ ↦ ?_
  induction n using Opposite.rec with | op n =>
  induction n using SimplexCategory.rec with | _ n =>
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (simplexFiberIso P τ) (simplexFiberIso Q τ) ?_)).1 (hη _)
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  exact PresheafElements.chain_mapElements τ (Functor.whiskerRight η ((evaluation _ _).obj m)) x

private theorem isEquivalenceAfterInverting_homMk_iff {K : SSet.{u}}
    {W : Set ((Δ[1] : SSet.{u}) ⟶ K)} {S : SSet.{u}} {T : Over K} (f : S ⟶ T.left) {g : S ⟶ K}
    (hg : f ≫ T.hom = g) :
    IsEquivalenceAfterInverting W (Over.homMk f : Over.mk (f ≫ T.hom) ⟶ T) ↔
      IsEquivalenceAfterInverting W (Over.homMk f hg : Over.mk g ⟶ T) := by
  subst hg
  rfl

/-- If there is a morphism between two elements of a presheaf whose image in `C` belongs to `W`,
then the inclusion of the first element is an equivalence after inverting `W` if the inclusion of
the second one is. -/
theorem PresheafElements.isEquivalenceAfterInverting_vertexOver_of_hom {F : Cᵒᵖ ⥤ Type u}
    {s t : F.Elementsᵒᵖ} (f : s ⟶ t) {W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)}
    (hf : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f.unop.hom.unop) ∈ W)
    (ht : IsEquivalenceAfterInverting W (vertexOver t)) :
    IsEquivalenceAfterInverting W (vertexOver s) := by
  let T : Over (nerve C) := Over.mk (nerveMap (Functor.Elements.π F).leftOp)
  let e : (Δ[1] : SSet.{u}) ⟶ T.left := SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  have he : e ≫ T.hom = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f.unop.hom.unop) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have h := isEquivalenceAfterInverting_ends_iff (W := W) (T := T) (S := Δ[0])
    (f₀ := SSet.const (nerveEquiv.symm s)) (f₁ := SSet.const (nerveEquiv.symm t))
    (snd _ _ ≫ e) (fun v ↦ ?_) ?_ ?_
  · exact (isEquivalenceAfterInverting_homMk_iff _ _).1
      (h.2 ((isEquivalenceAfterInverting_homMk_iff _ _).2 ht))
  · rw [Category.assoc, lift_snd_assoc, Category.id_comp, he]
    exact hf
  · rw [SSet.ι₀, lift_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · rw [SSet.ι₁, lift_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const (ComposableArrows.ext₀ rfl)

end HigherAlgebra
