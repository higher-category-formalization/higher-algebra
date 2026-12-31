module

public import HigherAlgebra.BrownRepresentability.Differences
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherAlgebra.BrownRepresentability.Diagonals
import HigherAlgebra.BrownRepresentability.Presentable
import HigherAlgebra.BrownRepresentability.SliceProducts
import HigherAlgebra.BrownRepresentability.Suspensions
import HigherAlgebra.BrownRepresentability.Telescopes
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.CoproductSubobjects
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.TopologicalStronglySaturated

/-!
# Brown representability

Let `C` be a presentable quasicategory and let `S a` be a small family of compact objects that
generate `C` under small colimits. Suppose that the sets of morphisms from `S a` in the homotopy
category are groups, and that composition is multiplicative. Then a contravariant functor from the
homotopy category to sets is representable if and only if it sends coproducts of `C` to products,
and pushout squares of `C` to weak pullback squares (`exists_bijective_iff`).

The proof has three steps.

* The family `S a` is enlarged by its repeated suspensions (`exists_suspension_family`). The new
  family is small and compact, and its objects detect isomorphisms (`isIso_of_hasDifferences`).
* The homotopy category has coproducts, weak pushouts, and telescopes that are compatible with
  morphisms from compact objects.
* The object that represents the functor is a telescope (`exists_bijective`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherAlgebra.BrownRepresentability

/-- Let `T i` be a family with morphisms `e i` to an initial object that have differences, and that
contains a pushout of `O ⟵ T i ⟶ O` for each `i`. If the family contains a set that generates `C`
under small colimits, then a morphism `f` is an isomorphism as soon as composition with `f` is
bijective on the morphisms from each `T i`. -/
theorem isIso_of_hasDifferences {C : SSet.{w}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C)
    (hC' : AdmitsFiniteColimits C.op) {O : C _⦋0⦌} (hO : IsInitial C O) {ι : Type*}
    {T : ι → C _⦋0⦌} (e : ∀ i, Edge (T i) O) (he : ∀ i, HasDifferences (homMk (e i)))
    (hT : ∀ i, ∃ (j : ι) (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C) (a b : Edge O (T j)),
      IsPushoutSquare s ∧ IsSquareWithSides s (e i) (e i) a b)
    {B : Set (C _⦋0⦌)} (hB : GeneratesUnderSmallColimits.{u} B) (hBT : B ⊆ Set.range T)
    {X Y : C.HomotopyCategory} (f : X ⟶ Y)
    (hf : ∀ i, Function.Bijective fun g : mk (T i) ⟶ X ↦ g ≫ f) : IsIso f := by
  let Q : MorphismProperty C.HomotopyCategory :=
    fun X _ f ↦ ∀ i, Function.Bijective fun g : mk (T i) ⟶ X ↦ g ≫ f
  refine isIso_of_isStableUnderDiagonals (Q := Q) (X := HomotopyCategory.objEquiv X)
    (Y := HomotopyCategory.objEquiv Y) hC (isStableUnderDiagonals_of_hasDifferences hC hO e he hT)
    (hasSliceSquares_of_admitsFiniteColimits_op hC') hB ?_ hf
  intro V hV X Y s hs g
  obtain ⟨i, rfl⟩ := hBT hV
  exact (hs i).2 g

private theorem small_nerve_discrete (I : Type u) :
    FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{v} I)) : SSet.{max v u}) := by
  rintro ⟨n⟩
  refine small_of_injective (β := Fin (n.len + 1) → I) (f := fun x i ↦ (x.obj i).as.down)
    fun x y h ↦ ?_
  exact CategoryTheory.Functor.ext
    (fun i ↦ Discrete.ext (ULift.down_injective (congrFun h i))) fun _ _ _ ↦
      Subsingleton.elim _ _

variable {C : SSet.{max v u}} [C.Quasicategory]

/-- **Brown representability.** Let `C` be a presentable quasicategory that is generated under small
colimits by a small family of compact objects `S a`. Suppose that the sets of morphisms from `S a`
in the homotopy category are groups and that composition is multiplicative. A functor `F` from the
opposite of the homotopy category to sets is representable if and only if it sends small coproducts
of `C` to products, and for each pushout square of `C`, two elements over the sides with the same
image come from an element over the last vertex. -/
theorem exists_bijective_iff (hC : IsPresentableQuasicategory.{u, max v u} C) {A : Type u}
    (S : A → C _⦋0⦌)
    (hS : ∀ a, ∃ _ : ∀ Z : C.HomotopyCategory, Group (mk (S a) ⟶ Z),
      ∀ ⦃Z Z' : C.HomotopyCategory⦄ (f g : mk (S a) ⟶ Z) (h : Z ⟶ Z'),
        (f * g) ≫ h = (f ≫ h) * (g ≫ h))
    (hS' : ∀ a, IsCompactObject.{max v u, u} (S a))
    (hS'' : GeneratesUnderSmallColimits.{u, max v u} (Set.range S))
    (F : C.HomotopyCategoryᵒᵖ ⥤ Type u) :
    (∃ (X : C.HomotopyCategory) (η : F.obj (op X)),
      ∀ Y, Function.Bijective fun f : Y ⟶ X ↦ F.map f.op η) ↔
    (∀ (I : Type u)
      (q : simplicialJoin (nerve (Discrete (ULift.{v} I))) (Δ[0] : SSet.{max v u}) ⟶ C),
      IsCoproductDiagram q → Function.Bijective fun (x : F.obj (op (mk (colimitConeApex q)))) i ↦
        F.map (homMk (colimitConeLeg q (discreteVertex (ULift.up.{v} i)))).op x) ∧
    ∀ {s : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
      {ac : Edge a c} {bc : Edge b c}, IsPushoutSquare s → IsSquareWithSides s xa xb ac bc →
      ∀ (α : F.obj (op (mk a))) (β : F.obj (op (mk b))),
        F.map (homMk xa).op α = F.map (homMk xb).op β →
        ∃ γ : F.obj (op (mk c)), F.map (homMk ac).op γ = α ∧ F.map (homMk bc).op γ = β := by
  constructor
  · rintro ⟨X, η, hη⟩
    have hF {Y Z : C.HomotopyCategory} (f : Y ⟶ Z) (g : Z ⟶ X) :
        F.map f.op (F.map g.op η) = F.map (f ≫ g).op η := (F.map_comp_apply g.op f.op η).symm
    refine ⟨fun I q hq ↦ ?_, fun {s x a b c xa xb ac bc} hs h α β hαβ ↦ ?_⟩
    · obtain ⟨hc⟩ := hq.nonempty_isColimit_cofan
      constructor
      · intro α β hαβ
        obtain ⟨f, rfl⟩ := (hη _).2 α
        obtain ⟨g, rfl⟩ := (hη _).2 β
        refine congrArg (fun f ↦ F.map f.op η) (Cofan.IsColimit.hom_ext hc f g fun i ↦ ?_)
        exact (hη _).1 (((hF _ _).symm.trans (congrFun hαβ i.down)).trans (hF _ _))
      · intro α
        choose f hf using fun i ↦ (hη _).2 (α i)
        refine ⟨F.map (Cofan.IsColimit.desc hc fun i ↦ f i.down).op η, funext fun i ↦ ?_⟩
        exact ((hF _ _).trans (congrArg (fun f ↦ F.map f.op η)
          (Cofan.IsColimit.fac hc _ (ULift.up i)))).trans (hf i)
    · obtain ⟨f, rfl⟩ := (hη _).2 α
      obtain ⟨g, rfl⟩ := (hη _).2 β
      obtain ⟨k, rfl, rfl⟩ := hs.exists_hom (z := HomotopyCategory.objEquiv X) h f g
        ((hη _).1 (((hF _ _).symm.trans hαβ).trans (hF _ _)))
      exact ⟨F.map k.op η, hF _ _, hF _ _⟩
  · rintro ⟨h₁, h₂⟩
    have hC' := admitsFiniteColimits_op_of_isPresentableQuasicategory.{u, v} hC
    have : LocallySmall.{u} C.HomotopyCategory := ⟨fun X Y ↦
      small_hom_of_isEssentiallySmallSpace
        (hC.1.1 (HomotopyCategory.objEquiv X) (HomotopyCategory.objEquiv Y))⟩
    obtain ⟨O, T, e, hO, hT₀, hT, he, hT'⟩ := exists_suspension_family hC.2 hC' S hS hS'
    refine exists_bijective ?_ ?_ (hasCompactTelescopes hC.2 T hT) fun f hf ↦
      isIso_of_hasDifferences hC.2 hC' hO e he (fun i ↦ ⟨(i.1, i.2 + 1), hT' i.1 i.2⟩) hS''
        (Set.range_subset_iff.2 fun a ↦ ⟨(a, 0), hT₀ a⟩) f hf
    · intro I X
      obtain ⟨q, hq, rfl⟩ : ∃ q : simplicialJoin (nerve (Discrete (ULift.{v} I)))
          (Δ[0] : SSet.{max v u}) ⟶ C, IsCoproductDiagram q ∧ (fun i ↦ mk
            ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (ULift.up.{v} i)))) = X := by
        have := small_nerve_discrete.{u, v} I
        obtain ⟨q, -, hq, h⟩ := exists_isCoproductDiagram
          (exists_isInfinityColimit_of_admitsSmallColimits.{u, max v u} hC.2 _)
          fun i : ULift.{v} I ↦ HomotopyCategory.objEquiv (X i.down)
        refine ⟨q, hq, funext fun i ↦ congrArg mk ((congrArg _ ?_).trans (h (ULift.up i)))⟩
        rfl
      obtain ⟨hc⟩ := hq.nonempty_isColimit_cofan
      exact ⟨Cofan.mk _ fun i ↦ homMk (colimitConeLeg q (discreteVertex (ULift.up i))),
        ⟨Cofan.IsColimit.mk _ (fun s ↦ Cofan.IsColimit.desc hc fun i ↦ s.inj i.down)
          (fun s i ↦ Cofan.IsColimit.fac hc _ (ULift.up i))
          fun s m hm ↦ Cofan.IsColimit.hom_ext hc _ _ fun i ↦
            (hm i.down).trans (Cofan.IsColimit.fac hc (fun i ↦ s.inj i.down) i).symm⟩,
        h₁ I q hq⟩
    · intro A B D f g
      obtain ⟨f, rfl⟩ : ∃ e : Edge (HomotopyCategory.objEquiv A) (HomotopyCategory.objEquiv B),
        homMk e = f := exists_edge_of_homotopyCategory_hom f
      obtain ⟨g, rfl⟩ : ∃ e : Edge (HomotopyCategory.objEquiv A) (HomotopyCategory.objEquiv D),
        homMk e = g := exists_edge_of_homotopyCategory_hom g
      obtain ⟨s, c, ac, bc, hs, h⟩ := exists_isPushoutSquare hC.2 f g
      exact ⟨mk c, homMk ac, homMk bc, h.homMk_comp_eq, h₂ hs h⟩

end HigherAlgebra.BrownRepresentability
