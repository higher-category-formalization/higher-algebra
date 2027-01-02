module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.ActiveComparison
public import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationColimits
import HigherAlgebra.Limits.FiniteProductCofinality
import HigherAlgebra.Operad.ConcatenationComparison
import HigherAlgebra.Operad.ConcatenationProjections
import HigherAlgebra.Operad.RelativeTensorCriterion.TensorConeProjections

/-!
# Colimits over the category of bar parameters of a tuple

The parameter category of the cone of a tuple is the product of the parameter categories of its
entries. Suppose that the cones of the unary objects are operadic colimit cones. Then the cone of a
tuple is equivalent to the concatenation of operadic colimit cones with weakly contractible index.
Hence it is a relative colimit diagram.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.Operad (IsInfinityOperad)
open HigherAlgebra.Operad.ConcatenationUniqueness
open HigherAlgebra.Operad.StrictConcatenation (IsConcat actSub)
open HigherToposTheory (IsCocartesianEdge IsCofinal IsRelativeColimitDiagram IsWeaklyContractible
  nerveEdge nerveVertex simplicialRightConeVertex)
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor
  simplicialJoinInr simplicialJoinInr_naturality)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

variable {Tens : Type u} [SmallCategory Tens]
  {eObj : Tens ≃ TensObj.{u}}
  {eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y)}
  {hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌)}
  {hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2)}

section Parameters

variable (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)

/-- The parameters of the cone of an entry of a tuple. -/
private abbrev entryParameters (i : Fin (eObj Y.obj).1.arity) : SSet.{u} :=
  nerve (MCoords (tensCoordinate Y hY ⟨i⟩) rfl → AsSmall.{u} SimplexCategoryᵒᵖ)

private def entryIndex (k : MCoords Y hY) : MCoords (tensCoordinate Y hY k.1) rfl :=
  ⟨⟨⟨0, by rw [tensCoordinate_arity]; exact Nat.zero_lt_one⟩⟩, by
    obtain ⟨h₁, h₂⟩ := tensCoordinate_coords Y hY k.1
      ⟨0, by rw [tensCoordinate_arity]; exact Nat.zero_lt_one⟩
    exact fun h ↦ k.2 (h₁.symm.trans (h.trans h₂))⟩

private theorem entryIndex_restrictQIndex (j) (k : MCoords (tensCoordinate Y hY j) rfl) :
    entryIndex Y hY (restrictQIndex Y hY j k) = k := by
  refine Subtype.ext (congrArg ULift.up (Fin.ext ?_))
  have h : k.1.down.val < 1 := k.1.down.isLt.trans_eq (tensCoordinate_arity Y hY j)
  exact (Nat.lt_one_iff.1 h).symm

private theorem isIso_restrictParameters :
    IsIso (Pi.lift fun i ↦ nerveMap (restrictQFunctor Y hY ⟨i⟩) :
      nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ ∏ᶜ entryParameters Y hY) := by
  let inv : ∏ᶜ entryParameters Y hY ⟶ nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :=
    { app m := TypeCat.ofHom fun y ↦ Functor.pi' fun k ↦
        (Pi.π (entryParameters Y hY) k.1.down).app m y ⋙ Pi.eval _ (entryIndex Y hY k)
      naturality m m' g := by
        ext y
        change Functor.pi' (fun k : MCoords Y hY ↦
          (Pi.π (entryParameters Y hY) k.1.down).app m' ((∏ᶜ entryParameters Y hY).map g y) ⋙ _) = _
        simp only [NatTrans.naturality_apply]
        rfl }
  have eval (y : ∀ i, nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶
      entryParameters Y hY i) (i m x) : (Pi.π (entryParameters Y hY) i).app m
        ((Pi.lift y).app m x) = (y i).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_comp_π y i) m) x
  refine ⟨inv, ?_, Pi.hom_ext _ _ fun i ↦ ?_⟩
  · ext m x
    refine Functor.pi_ext _ _ fun k ↦ ?_
    exact congrArg (· ⋙ Pi.eval _ (entryIndex Y hY k)) (eval _ k.1.down m x)
  · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    ext m y
    refine Functor.pi_ext _ _ fun k ↦ ?_
    exact congrArg (fun l ↦ (Pi.π (entryParameters Y hY) i).app m y ⋙ Pi.eval _ l)
      (entryIndex_restrictQIndex Y hY ⟨i⟩ k)

end Parameters

section Colimits

variable {O C : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- Every concatenation of finitely many operadic colimit cones with weakly contractible index and
with cone point over the one-point set is a relative colimit diagram. This holds for each fibration
of ∞-operads. -/
@[expose] def ConcatenatesContractibleColimits (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) :
    Prop :=
  ∀ (n : ℕ) (K : Fin n → SSet.{u})
    (c : ∀ i, simplicialJoin (K i) (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})),
    (∀ i, IsWeaklyContractible (K i)) →
    (∀ i, (c i ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r).app (op ⦋0⦌)
      (simplicialRightConeVertex (K i)) = ComposableArrows.mk₀ (FinitePointed.obj 1)) →
    (∀ i, isOperadicColimit r q (c i)) →
    ∀ G, IsConcat n (q ≫ r) G →
      IsRelativeColimitDiagram q (Pi.lift (fun i ↦
        simplicialJoinBifunctor.map (Pi.π K i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c i ≫
          (activeSubcomplexIso (q ≫ r)).hom) ≫ G ≫ (actSub (q ≫ r)).ι)

private theorem inr_comp_of_factor {K K' X Z : SSet.{u}} {a : K ⟶ K'}
    {c : simplicialJoin K' (Δ[0] : SSet.{u}) ⟶ X} {w : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X}
    (h : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c = w)
    (g : X ⟶ Z) : simplicialJoinInr K' Δ[0] ≫ c ≫ g = simplicialJoinInr K Δ[0] ≫ w ≫ g := by
  rw [← h, Category.assoc, reassoc_of% (simplicialJoinInr_naturality a (𝟙 Δ[0]))]

private theorem inr_relCostructuredCone_comp {F : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C}
    (hF : F ≫ q ≫ r = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp))
    (Z : TensSuccCat Tens eObj eHom hid hcomp) (hZ : Z.fiber = ⟨1⟩) {N : FinitePointed.{u}}
    (hN : (tensSuccCatToFin Tens eObj eHom hid hcomp).obj Z = N) :
    simplicialJoinInr _ Δ[0] ≫ (relCostructuredCone (phiFunctor Z hZ) ≫ F) ≫ q ≫ r =
      SSet.const (nerveVertex N) := by
  rw [Category.assoc, hF, ← Category.assoc, inr_relCostructuredCone, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ hN)

/-- Suppose that the cones of the unary objects factor through operadic colimit cones with weakly
contractible index. Then the cone of every tuple is a relative colimit diagram. -/
theorem isRelativeColimitDiagram_relCostructuredCone [O.Quasicategory] [C.Quasicategory]
    [InnerFibration q] (hp : IsInfinityOperad (q ≫ r)) (hq : ConcatenatesContractibleColimits r q)
    {F : nerve (TensSuccCat Tens eObj eHom hid hcomp) ⟶ C}
    (hF : F ≫ q ≫ r = nerveMap (tensSuccCatToFin Tens eObj eHom hid hcomp))
    (hu : ∀ (c₀ c₁ : Fin 2) (hc : c₀ ≤ c₁),
      let B : TensSuccCat Tens eObj eHom hid hcomp := tensOneCatObj c₀ c₁ hc
      ∃ (K : SSet.{u}) (a : nerve (MCoords B rfl → AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ K)
        (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})),
        IsCofinal a ∧ IsWeaklyContractible K ∧ isOperadicColimit r q c ∧
          simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            c ≫ (activeSubcomplex (q ≫ r)).ι = relCostructuredCone (phiFunctor B rfl) ≫ F)
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (hη : ∀ j x, IsCocartesianEdge (q ≫ r) (nerveEdge (etaJ Y hY j x) ≫ F))
    (hρ : ∀ j, IsCocartesianEdge (q ≫ r) (nerveEdge (rhoTensSucc Y hY j) ≫ F)) :
    IsRelativeColimitDiagram q (relCostructuredCone (phiFunctor Y hY) ≫ F) := by
  choose K a c ha hK hc hac using fun i : Fin (eObj Y.obj).1.arity ↦
    hu (yC₁ Y hY ⟨i⟩) (yC₂ Y hY ⟨i⟩) (yC_le Y hY ⟨i⟩)
  have apex (i) : (c i ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r).app (op ⦋0⦌)
      (simplicialRightConeVertex (K i)) = ComposableArrows.mk₀ (FinitePointed.obj 1) := by
    have h : simplicialJoinInr (K i) Δ[0] ≫ c i ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r =
        SSet.const (nerveVertex (FinitePointed.obj 1)) := by
      have h := (inr_comp_of_factor (hac i) (q ≫ r)).trans
        (inr_relCostructuredCone_comp (N := FinitePointed.obj 1) hF (tensCoordinate Y hY ⟨i⟩) rfl
          (congrArg (fun t : TensObj.{u} ↦ t.1) (eObj.apply_symm_apply _)))
      simpa only [Category.assoc] using h
    have hv := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hv
    exact hv
  obtain ⟨G, hG⟩ := Operad.StrictConcatenation.exists_isConcat hp (eObj Y.obj).1.arity
  let ψ := Pi.lift (fun i ↦ nerveMap (restrictQFunctor Y hY ⟨i⟩)) ≫ Limits.Pi.map a
  have hψ : IsCofinal ψ := by
    have := isIso_restrictParameters Y hY
    exact (HigherToposTheory.isCofinal_of_isIso _).comp (Limits.isCofinal_piMap ha)
  have hψi (i) : ψ ≫ Pi.π K i = nerveMap (restrictQFunctor Y hY ⟨i⟩) ≫ a i := by
    rw [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc]
  let d := simplicialJoinBifunctor.map (ψ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Pi.lift fun i ↦
    simplicialJoinBifunctor.map (Pi.π K i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c i ≫
      (activeSubcomplexIso (q ≫ r)).hom
  have join {A B B' : SSet.{u}} (f : A ⟶ B) (g : B ⟶ B') :
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id]
  have hd (i) : (d ≫ Pi.π _ i) ≫ (actSub (q ≫ r)).ι =
      simplicialJoinBifunctor.map (nerveMap (restrictQFunctor Y hY ⟨i⟩) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        relCostructuredCone (phiFunctor (tensCoordinate Y hY ⟨i⟩) rfl) ≫ F := by
    refine Eq.trans ?_ (congrArg (simplicialJoinBifunctor.map
      (nerveMap (restrictQFunctor Y hY ⟨i⟩) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) (hac i))
    rw [reassoc_of% (join (nerveMap (restrictQFunctor Y hY ⟨i⟩)) (a i)), ← hψi i,
      ← reassoc_of% (join ψ (Pi.π K i))]
    simp only [d, Category.assoc, Pi.lift_comp_π_assoc, activeSubcomplexIso_hom_ι]
  obtain ⟨b, β, h⟩ := exists_hasProjectionData_relCostructuredCone Y hY hF hη hρ _ hd
  have he := areHomotopic_of_projectionData hp h ((hasProjectionData_of_isConcat hG).precomp d)
  refine (HigherToposTheory.isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq q
    ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 he)).2 ?_
  have hc' := (relativeColimit_restrict q hψ _).1 (hq _ K c hK apex hc G hG)
  rw [Category.assoc]
  exact hc'

end Colimits

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
