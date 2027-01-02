module

public import HigherAlgebra.ColoredOperad.Simplicial.ClosedTensor
public import HigherAlgebra.Presentable.ColimitCategoryTensor.ColimitOperad
import HigherAlgebra.SimplicialSet.FunctionSpaceSimplices
import HigherAlgebra.SimplicialSet.ProductSimplices

/-!
# The tensor product of ∞-categories with colimits preserves colimits

Let `𝒦` be the collection of simplicial sets of a small family `K`. The functors `Y → Z` that
preserve `𝒦`-indexed colimits form an ∞-category with `𝒦`-indexed colimits (`internalHom`). By
currying it has an evaluation in the simplicial colored operad `colimitOperad 𝒦`
(`exists_isEvaluation_colimitOperad`). So the tensor product of ∞-categories with `𝒦`-indexed
colimits preserves small colimits separately in each variable
(`preservesSmallColimitsSeparately_colimitOperadTensor`).
-/

public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.CoherentNerve (constSimplex)
open HigherAlgebra.ColoredOperad.Operators (fiberIdEquiv vertical)
open HigherAlgebra.FinitePointed (Fiber allToOne sigmaFiberComp)
open HigherAlgebra.SimplicialColoredOperad
open HigherToposTheory.CocompletionInclusionAdjoint (ColimitQuasicategory)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Presentable.ColimitCategoryTensor

noncomputable section

variable {𝒦 : ObjectProperty SSet.{u}} {n m : SimplexCategoryᵒᵖ}

private theorem tensorIso_inv_app {A B Z : SSet.{u}} (ψ : ((ihom B).obj ((ihom A).obj Z)).obj n)
    (f : n ⟶ m) (a : A.obj m) (b : B.obj m) :
    (((selfEnrichmentTensorIso A B).inv.app Z).app n ψ).app m f (a, b) =
      (show ((ihom A).obj Z).obj m from ψ.app m f b).app m (𝟙 m) a := by
  have h := selfEnrichmentTensorIso_uncurry ((selfEnrichmentTensorIso A B).inv.app Z)
  rw [← NatTrans.comp_app, Iso.inv_hom_id] at h
  have h' := app_congr h (m := m) (a, b, ((ihom B).obj ((ihom A).obj Z)).map f ψ)
  have h₁ : (show ((ihom A).obj Z).obj m from ψ.app m (f ≫ 𝟙 m) b).app m (𝟙 m) a =
      (((ihom (A ⊗ B)).obj Z).map f (((selfEnrichmentTensorIso A B).inv.app Z).app n ψ)).app m
        (𝟙 m) (a, b) :=
    h'.trans (congrArg (fun z : ((ihom (A ⊗ B)).obj Z).obj m ↦ z.app m (𝟙 m) (a, b))
      (NatTrans.naturality_apply ((selfEnrichmentTensorIso A B).inv.app Z) f ψ))
  have h₂ : (((selfEnrichmentTensorIso A B).inv.app Z).app n ψ).app m (f ≫ 𝟙 m) (a, b) =
    (show ((ihom A).obj Z).obj m from ψ.app m (f ≫ 𝟙 m) b).app m (𝟙 m) a := h₁.symm
  rwa [Category.comp_id] at h₂

variable {I₁ I₂ : Type u}

private theorem exists_curryIso {V : I₁ ⊕ I₂ → SSet.{u}} {Z : SSet.{u}} [Z.Quasicategory]
    (hZ : AdmitsColimitsIndexedBy 𝒦 Z) :
    ∃ Θ : (multifunctorsPreservingColimits 𝒦 (fun i ↦ V (.inl i))
        (multifunctorsPreservingColimits 𝒦 (fun i ↦ V (.inr i)) Z : SSet.{u}) : SSet.{u}) ≅
      (multifunctorsPreservingColimits 𝒦 V Z : SSet.{u}),
      ∀ n m (ψ) (f : n ⟶ m) (y : (∏ᶜ V).obj m), (Θ.hom.app n ψ).1.app m f y =
        (ψ.1.app m f ((Limits.Pi.lift fun i ↦ Limits.Pi.π V (.inl i)).app m y)).1.app m (𝟙 m)
          ((Limits.Pi.lift fun i ↦ Limits.Pi.π V (.inr i)).app m y) := by
  obtain ⟨X₁, X₂, rfl⟩ : ∃ X₁ X₂, V = sumFamily X₁ X₂ :=
    ⟨fun i ↦ V (.inl i), fun i ↦ V (.inr i), funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)⟩
  obtain ⟨Θ, hΘ⟩ := exists_curryingIso X₁ X₂ hZ
  refine ⟨Θ, fun n m ψ f y ↦ ?_⟩
  refine (congrArg (fun z : ((ihom (∏ᶜ sumFamily X₁ X₂)).obj Z).obj n ↦ z.app m f y)
    (app_congr hΘ ψ)).trans ?_
  refine (pre_app_app ((piSumIso X₁ X₂).hom ≫ (β_ _ _).hom) _ f y).trans ?_
  exact tensorIso_inv_app _ f _ _

/-- The value of a degenerate unit. -/
theorem mulValue_degree_one (X : ColimitQuasicategory.{u} 𝒦) (f : n ⟶ m)
    (x : (prodMarked PUnit fun _ ↦ X.1).obj.obj m) :
    mulValue (((colimitOperad 𝒦).degree n).one X).1 f x =
      (prodMarkedProj PUnit (fun _ ↦ X.1) PUnit.unit).hom.app m x :=
  (mulValue_map _ _ f x).trans (mulValue_colimitOperad_one X _ x)

/-- The value of a relabelled operation. -/
theorem mulValue_relabel {I I' : Type (u + 1)} [Finite I] [Finite I'] (σ : I ≃ I')
    {X : I → ColimitQuasicategory.{u} 𝒦} {X' : I' → ColimitQuasicategory.{u} 𝒦}
    {Y : ColimitQuasicategory.{u} 𝒦} (h : ∀ i, X i = X' (σ i))
    (φ : (colimitMulSubcomplex 𝒦 I' X' Y : SSet.{u + 1}).obj n) (f : n ⟶ m)
    (x : (prodMarked I fun i ↦ (X i).1).obj.obj m) :
    mulValue (((colimitOperad 𝒦).degree n).relabel σ h φ).1 f x =
      mulValue φ.1 f (prodElement fun i ↦ castValue (congrArg Subtype.val ((h _).trans
          (congrArg X' (σ.apply_symm_apply i))))
        ((prodMarkedProj I (fun i ↦ (X i).1) (σ.symm i)).hom.app m x)) := by
  refine (mulValue_colimitOperad_comp _ _ _ φ f x).trans
    (congrArg (fun z ↦ mulValue φ.1 f (prodElement z)) (funext fun i ↦ ?_))
  exact (mulValue_degree_one (X' i) f _).trans (prodMarkedProj_prodElement _ _)

/-- The ∞-category of functors `Y → Z` that preserve colimits, as a color. -/
def internalHom (Y Z : ColimitQuasicategory.{u} 𝒦) : ColimitQuasicategory.{u} 𝒦 :=
  have := Z.1.2
  ⟨⟨(multifunctorsPreservingColimits 𝒦 (fun _ : PUnit.{u + 1} ↦ Y.1.1) Z.1.1 : SSet.{u}),
    quasicategory_multifunctorsPreservingColimits 𝒦 _ _⟩,
    admitsColimitsIndexedBy_multifunctorsPreservingColimits Z.2⟩

private theorem exists_iso_of_core {A B : SSet.{u + 1}} {P Q : SSet.{u}} (Θ : P ≅ Q)
    (α : A ≅ SSet.uliftFunctor.{u + 1, u}.obj (equivalenceCore P : SSet.{u}))
    (β : B ≅ SSet.uliftFunctor.{u + 1, u}.obj (equivalenceCore Q : SSet.{u})) :
    ∃ T : A ≅ B, ∀ n φ, (β.hom.app n (T.hom.app n φ)).down.1 =
      Θ.hom.app n (α.hom.app n φ).down.1 :=
  ⟨α ≪≫ (equivalenceCoreFunctor ⋙ SSet.uliftFunctor.{u + 1, u}).mapIso Θ ≪≫ β.symm, fun n φ ↦
    congrArg (fun z ↦ z.down.1) (app_congr β.inv_hom_id (ULift.up
      ((equivalenceCoreMap Θ.hom).app n (α.hom.app n φ).down)))⟩

private theorem exists_iso_internalHom {I : Type (u + 1)} (e : PUnit.{u + 1} ⊕ PUnit.{u + 1} ≃ I)
    (X : I → ColimitQuasicategory.{u} 𝒦) (Z : ColimitQuasicategory.{u} 𝒦) :
    ∃ T : (colimitMulSubcomplex 𝒦 PUnit.{u + 2} (fun _ ↦ X (e (.inl .unit)))
        (internalHom (X (e (.inr .unit))) Z) : SSet.{u + 1}) ≅
          (colimitMulSubcomplex 𝒦 I X Z : SSet.{u + 1}),
      ∀ n m (φ) (f : n ⟶ m) (y : (∏ᶜ fun i ↦ (X (e i)).1.1 : SSet.{u}).obj m),
        (smallMul e (T.hom.app n φ)).app m f y =
          (show (internalHom (X (e (.inr .unit))) Z).1.1.obj m from
            (smallMul Equiv.punitEquivPUnit φ).app m f ((Limits.Pi.lift fun _ ↦
              Limits.Pi.π (fun i ↦ (X (e i)).1.1) (.inl .unit)).app m y)).1.app m (𝟙 m)
          ((Limits.Pi.lift fun _ ↦ Limits.Pi.π (fun i ↦ (X (e i)).1.1) (.inr .unit)).app m y) := by
  have := Z.1.2
  obtain ⟨Θ, hΘ⟩ := exists_curryIso (V := fun i ↦ (X (e i)).1.1) Z.2
  obtain ⟨T, hT⟩ := exists_iso_of_core Θ
    (colimitMulIsoULiftEquivalenceCore 𝒦 Equiv.punitEquivPUnit
      (fun _ ↦ X (e (.inl .unit))) (internalHom (X (e (.inr .unit))) Z))
    (colimitMulIsoULiftEquivalenceCore 𝒦 e X Z)
  refine ⟨T, fun n m φ f y ↦ ?_⟩
  refine (congrArg (fun z ↦ z.1.app m f y) (hT n φ)).trans ?_
  exact hΘ n m _ f y

/-- The two elements of the fiber of `allToOne ⟨2⟩`. -/
private def pairEquiv (k : ULift.{u + 1} (Fin (FinitePointed.obj.{u + 1} 1).arity)) :
    PUnit.{u + 1} ⊕ PUnit.{u + 1} ≃ Fiber (allToOne (FinitePointed.obj.{u + 1} 2)) k where
  toFun := Sum.elim (fun _ ↦ ⟨⟨(0 : Fin 2)⟩, by rw [FinitePointed.eq_up_zero k]; rfl⟩)
    fun _ ↦ ⟨⟨(1 : Fin 2)⟩, by rw [FinitePointed.eq_up_zero k]; rfl⟩
  invFun i := Fin.cases (motive := fun _ : Fin 2 ↦ PUnit.{u + 1} ⊕ PUnit.{u + 1}) (.inl .unit)
    (fun _ ↦ .inr .unit) i.1.down
  left_inv i := by rcases i with i | i <;> rfl
  right_inv i := by
    obtain ⟨⟨i⟩, hi⟩ := i
    change Fin 2 at i
    fin_cases i <;> rfl

/-- An operation is determined by the corresponding multifunctor. -/
theorem smallMul_injective {I₀ : Type u} {I : Type (u + 1)} (e : I₀ ≃ I)
    (X : I → ColimitQuasicategory.{u} 𝒦) (Y : ColimitQuasicategory.{u} 𝒦) :
    Function.Injective (smallMul (n := n) (X := X) (Y := Y) e) := by
  intro φ ψ h
  have h' : (colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom.app n φ =
      (colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom.app n ψ :=
    ULift.ext (Subtype.ext (Subtype.ext h))
  exact (app_congr (colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom_inv_id φ).symm.trans
    ((congrArg _ h').trans (app_congr (colimitMulIsoULiftEquivalenceCore 𝒦 e X Y).hom_inv_id ψ))

private theorem proj_liftElement_pair (X Y : ColimitQuasicategory.{u} 𝒦)
    (k : ULift.{u + 1} (Fin (FinitePointed.obj.{u + 1} 1).arity)) (x : X.1.1.obj m)
    (y : Y.1.1.obj m) (j) :
    (prodMarkedProj _ (fun i ↦ (pair (O := ColimitQuasicategory.{u} 𝒦) X Y i.1).1)
      (pairEquiv k j)).hom.app m
        (liftElement (pairEquiv k) (piMk (Sum.rec (fun _ ↦ x) fun _ ↦ y))) =
      ULift.up (show (pair (O := ColimitQuasicategory.{u} 𝒦) X Y (pairEquiv k j).1).1.1.obj m from
        Sum.rec (fun _ ↦ x) (fun _ ↦ y) j) :=
  (prodMarkedProj_liftElement (pairEquiv k)
    (X := fun i : Fiber _ k ↦ pair (O := ColimitQuasicategory.{u} 𝒦) X Y i.1) _ j).trans
      (congrArg ULift.up.{u + 1} (π_app_piMk _ _))

private theorem exists_iso_pair (X Y Z : ColimitQuasicategory.{u} 𝒦)
    (k : ULift.{u + 1} (Fin (FinitePointed.obj.{u + 1} 1).arity)) :
    ∃ T : (colimitMulSubcomplex 𝒦 PUnit.{u + 2} (fun _ ↦ X) (internalHom Y Z) : SSet.{u + 1}) ≅
        (colimitMulSubcomplex 𝒦 (Fiber (allToOne (FinitePointed.obj.{u + 1} 2)) k)
          (fun i ↦ pair (O := ColimitQuasicategory.{u} 𝒦) X Y i.1) Z : SSet.{u + 1}),
      ∀ n m φ (f : n ⟶ m) (x : X.1.1.obj m) (y : Y.1.1.obj m),
        (smallMul (pairEquiv k) (T.hom.app n φ)).app m f
            (piMk (Sum.rec (fun _ ↦ x) fun _ ↦ y)) =
          (show (internalHom Y Z).1.1.obj m from (smallMul Equiv.punitEquivPUnit φ).app m f
            (piMk fun _ ↦ x)).1.app m (𝟙 m) (piMk fun _ ↦ y) := by
  obtain ⟨T, hT⟩ := exists_iso_internalHom (pairEquiv k)
    (fun i ↦ pair (O := ColimitQuasicategory.{u} 𝒦) X Y i.1) Z
  refine ⟨T, fun n m φ f x y ↦ (hT n m φ f _).trans ?_⟩
  rw [piLift_app, piLift_app]
  refine congrArg₂ (fun (ψ : (internalHom Y Z).1.1.obj m) z ↦ ψ.1.app m (𝟙 m) z)
    (congrArg (fun z ↦ (smallMul Equiv.punitEquivPUnit φ).app m f (piMk z))
      (funext fun _ ↦ π_app_piMk _ _)) (congrArg piMk (funext fun _ ↦ π_app_piMk _ _))

private theorem smallMul_degree_one (X : ColimitQuasicategory.{u} 𝒦) (f : n ⟶ m)
    (x : X.1.1.obj m) :
    (smallMul Equiv.punitEquivPUnit (((colimitOperad 𝒦).degree n).one X)).app m f
      (piMk fun _ ↦ x) = x :=
  congrArg ULift.down.{u + 1} ((mulValue_liftElement _ _ f _).symm.trans
    ((mulValue_degree_one X f _).trans ((prodMarkedProj_liftElement (X := fun _ ↦ X)
      Equiv.punitEquivPUnit _ .unit).trans (congrArg ULift.up (π_app_piMk _ _)))))

/-- The operations `(X, Y) → Z` have an evaluation, which is given by the ∞-category of functors
`Y → Z` that preserve colimits. -/
theorem exists_isEvaluation_colimitOperad (Y Z : ColimitQuasicategory.{u} 𝒦) :
    ∃ (X : ColimitQuasicategory.{u} 𝒦)
      (u : ((colimitOperad 𝒦).pairObj X Y ⟶[SSet.{u + 1}]
        Operators.single (colimitOperad 𝒦) Z) _⦋0⦌),
      IsEvaluation u := by
  let H := internalHom Y Z
  -- On each fiber of `⟨2⟩ → ⟨1⟩`, currying identifies `X' → H` with `(X', Y) → Z`.
  choose T hT using fun X' k ↦ exists_iso_pair X' Y Z k
  let u : ((colimitOperad 𝒦).pairObj H Y ⟶[SSet.{u + 1}]
      Operators.single (colimitOperad 𝒦) Z) _⦋0⦌ :=
    ⟨allToOne (FinitePointed.obj.{u + 1} 2), fun k ↦ (T H k).hom.app _ ((colimitOperad 𝒦).one H)⟩
  -- The composite with the image `u` of the identity of `H` is given by currying.
  have key (X' n) (φ : (colimitMulSubcomplex 𝒦 PUnit.{u + 2} (fun _ ↦ X') H : SSet.{u + 1}).obj n) :
      CoherentNerve.comp (vertical ((colimitOperad 𝒦).degree n)
        (pairOps (S := colimitOperad 𝒦) (Y := Y) φ)) (constSimplex u n) =
      ⟨allToOne (FinitePointed.obj.{u + 1} 2), fun k ↦ (T X' k).hom.app n φ⟩ := by
    refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ smallMul_injective (pairEquiv k) _ _
      (Functor.HomObj.ext (funext₂ fun m f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))))
    obtain ⟨p, rfl⟩ : ∃ p', piMk p' = p := ⟨_, piMk_π_app p⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y, p = Sum.rec (fun _ ↦ x) fun _ ↦ y :=
      ⟨p (.inl .unit), p (.inr .unit), funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)⟩
    refine Eq.trans ?_ (hT X' k n m φ f x y).symm
    let z := (smallMul Equiv.punitEquivPUnit φ).app m f (piMk fun _ ↦ x)
    have h₁ : constSimplex ((T H k).hom.app _ ((colimitOperad 𝒦).one H)) n =
        (T H k).hom.app n (((colimitOperad 𝒦).degree n).one H) :=
      (NatTrans.naturality_apply (T H k).hom _ _).symm
    have h₂ := hT H k n m (((colimitOperad 𝒦).degree n).one H) f z y
    rw [smallMul_degree_one] at h₂
    refine Eq.trans ?_ h₂
    refine congrArg ULift.down.{u + 1} ((mulValue_liftElement _ _ f _).symm.trans
      (Eq.trans ?_ (mulValue_liftElement _ _ f _)))
    refine (mulValue_colimitOperad_comp _ _ _ _ f _).trans ?_
    refine congrArg₂ (fun (ψ : (colimitMulSubcomplex 𝒦 _ _ Z : SSet.{u + 1}).obj n) a ↦
      mulValue ψ.1 f a) h₁ (prodElement_ext fun j ↦ ?_)
    obtain ⟨j, rfl⟩ := (pairEquiv k).surjective j
    refine (prodMarkedProj_prodElement _ _).trans
      (Eq.trans ?_ (proj_liftElement_pair H Y k z y j).symm)
    refine (mulValue_relabel (fiberIdEquiv _) (X := fun i ↦ pair (O := ColimitQuasicategory.{u} 𝒦)
      X' Y i.1) (X' := fun _ ↦ pair (O := ColimitQuasicategory.{u} 𝒦) X' Y (pairEquiv k j).1)
      (fun i ↦ congrArg (pair (O := ColimitQuasicategory.{u} 𝒦) X' Y)
        (congrArg Subtype.val (FinitePointed.fiber_id_eq _ i))) _ f _).trans ?_
    rcases j with j | j
    · refine Eq.trans ?_ (mulValue_liftElement Equiv.punitEquivPUnit φ f _)
      refine congrArg (mulValue φ.1 f) (prodElement_ext fun i ↦ ?_)
      refine (prodMarkedProj_prodElement _ _).trans ((prodMarkedProj_prodElement _ _).trans
        ((proj_liftElement_pair X' Y k x y (.inl .unit)).trans ?_))
      exact ((prodMarkedProj_liftElement (X := fun _ ↦ X') Equiv.punitEquivPUnit
        (piMk fun _ ↦ x) .unit).trans (congrArg ULift.up (π_app_piMk _ _))).symm
    · exact (mulValue_degree_one _ f _).trans ((prodMarkedProj_prodElement _ _).trans
        ((prodMarkedProj_prodElement _ _).trans (proj_liftElement_pair X' Y k x y (.inr .unit))))
  refine ⟨H, u, rfl, fun X' n f hf ↦ ?_⟩
  obtain ⟨α, f⟩ := f
  obtain rfl : α = _ := hf
  refine ⟨(T X' ⟨(0 : Fin 1)⟩).inv.app n (f ⟨(0 : Fin 1)⟩), ?_, fun φ hφ ↦ ?_⟩
  · refine (key X' n _).trans (congrArg (Sigma.mk _) (funext fun k ↦ ?_))
    obtain rfl := FinitePointed.eq_up_zero k
    exact app_congr (T X' ⟨(0 : Fin 1)⟩).inv_hom_id _
  · have h := congrFun (eq_of_heq (Sigma.mk.inj ((key X' n φ).symm.trans hφ)).2) ⟨(0 : Fin 1)⟩
    rw [← h]
    exact (app_congr (T X' ⟨(0 : Fin 1)⟩).hom_inv_id φ).symm

/-- Each pair of colors has a universal binary operation. -/
theorem exists_isUniversalBinary_colimitOperad {ι : Type u} (K : ι → SSet.{u})
    (X Y : ColimitQuasicategory.{u} fun S ↦ ∃ i, S = K i) :
    ∃ (Z : ColimitQuasicategory.{u} fun S ↦ ∃ i, S = K i)
      (u : ((colimitOperad fun S ↦ ∃ i, S = K i).pairObj X Y ⟶[SSet.{u + 1}]
        Operators.single (colimitOperad fun S ↦ ∃ i, S = K i) Z) _⦋0⦌),
      IsUniversalBinary u := by
  let 𝒦 : ObjectProperty SSet.{u} := fun S ↦ ∃ i, S = K i
  let F (k) := Fiber (allToOne (FinitePointed.obj.{u + 1} 2)) k
  let P (k) (i : F k) : ColimitQuasicategory.{u} 𝒦 := pair X Y i.1
  obtain ⟨Z, v, I₀, e, h⟩ := exists_isUniversalMultimorphism_smallFunctor K (P ⟨(0 : Fin 1)⟩)
  have h' (k) : ∃ (v : (colimitMulSubcomplex 𝒦 (F k) (P k) Z : SSet.{u + 1}) _⦋0⦌) (I₀ : Type u)
      (e : I₀ ≃ F k), IsUniversalMultimorphism 𝒦 (fun i ↦ (P k (e i)).1.1) Z.1.1
        (smallFunctor e v) := by
    obtain rfl := FinitePointed.eq_up_zero k
    exact ⟨v, I₀, e, h⟩
  choose v h' using h'
  exact ⟨Z, ⟨allToOne (FinitePointed.obj.{u + 1} 2), v⟩, rfl, fun D g ↦
    weakEquivalence_precompFiberMap (isFibrant_colimitOperad 𝒦)
      (A := (colimitOperad 𝒦).pairObj X Y) (B := Operators.single (colimitOperad 𝒦) Z) _ g fun k ↦
        weakEquivalence_precomp_colimitOperad _ _ (D.2 k) _ fun j ↦ h' j.1⟩

/-- Every binary tensor functor of the colored operad of ∞-categories with colimits preserves small
colimits separately in each variable. -/
theorem preservesSmallColimitsSeparately_colimitOperadTensor {ι : Type u} (K : ι → SSet.{u})
    {G : (∏ᶜ fun _ : ULift.{u + 1} (Fin 2) ↦ (colimitOperad fun S ↦ ∃ i, S = K i).underlyingNerve) ⟶
      (colimitOperad fun S ↦ ∃ i, S = K i).underlyingNerve}
    (hG : Operad.IsTensorFunctor (colimitOperad fun S ↦ ∃ i, S = K i).operadicNerveProjection
      (T := ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 2))
      (U := ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))
      (T' := fun _ : ULift.{u + 1} (Fin 2) ↦ ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))
      (fun i ↦ nerve.edgeMk (FinitePointed.ρ (FinitePointed.obj.{u + 1} 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj.{u + 1} 2))) G) :
    ColimitPreservingBifunctors.PreservesSmallColimitsSeparately.{u, u + 1}
      (pairToPi _ ≫ G) :=
  preservesSmallColimitsSeparately_of_isEvaluation (isFibrant_colimitOperad _)
    (isCocartesianFibration_colimitOperadProj K) (exists_isUniversalBinary_colimitOperad K)
    exists_isEvaluation_colimitOperad hG

end

end HigherAlgebra.Presentable.ColimitCategoryTensor
