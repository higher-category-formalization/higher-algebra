module

public import HigherAlgebra.ModelCategory.QuillenCofibrantNerve
public import HigherToposTheory.Chapter1.MonoidalModelCategories
import HigherToposTheory.Chapter1.SmallObjectPreservation
public import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange

/-!
# Comparing the four marked nerves of a model category

Higher Algebra, Remark 1.3.4.16 (September 18, 2017, p. 117). In particular,
Proposition 1.3.5.15 uses the fibrant inclusion to change presentations.
Both directions of functorial factorization occur. Factoring the initial maps
gives replacements which preserve fibrancy. Factoring the terminal maps gives
replacements which preserve cofibrancy. The comparisons are the actual full
inclusions in the marked Cartesian model over the point.

The last step tests the unique vertex fiber after marked replacement. It gives
categorical equivalences between quasicategories, even when the object and hom
universes of the original model category are different.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open MorphismProperty CategoryTheory.MonoidalCategory
open scoped Simplicial MonoidalCategory

universe u v w

namespace HigherAlgebra.ModelCategory

noncomputable section
variable (C : Type u) [Category.{v} C] [ModelCategory C]

open MarkedSSet

/-- The marked inclusion of the cofibrant objects in the original model category. -/
@[expose] public def cofibrantNerveInclusion : cofibrantMarkedNerve C ⟶ relativeNerve C :=
  relativeNerveMap CofibrantObject.ι
    (fun ⦃_ _⦄ f hf ↦ (weakEquivalence_iff_of_objectProperty C f).mp hf)

/-- The marked inclusion of the fibrant objects in the original model category. -/
@[expose] public def fibrantNerveInclusion : relativeNerve (FibrantObject C) ⟶ relativeNerve C :=
  relativeNerveMap FibrantObject.ι
    (fun ⦃_ _⦄ f hf ↦ (weakEquivalence_iff_of_objectProperty C f).mp hf)

/-- Forget fibrancy but keep cofibrancy and the same marked arrows. -/
@[expose] public def bifibrantToCofibrantNerve :
    relativeNerve (BifibrantObject C) ⟶ cofibrantMarkedNerve C :=
  relativeNerveMap BifibrantObject.ιCofibrantObject (by
    intro X Y f hf
    exact (weakEquivalence_iff_of_objectProperty C _).mpr
      ((weakEquivalence_iff_of_objectProperty C f).mp hf))

/-- Forget cofibrancy but keep fibrancy and the same marked arrows. -/
@[expose] public def bifibrantToFibrantNerve :
    relativeNerve (BifibrantObject C) ⟶ relativeNerve (FibrantObject C) :=
  relativeNerveMap BifibrantObject.ιFibrantObject (by
    intro X Y f hf
    exact (weakEquivalence_iff_of_objectProperty C _).mpr
      ((weakEquivalence_iff_of_objectProperty C f).mp hf))

-- For Q the two comparison arrows point from the replacement to the identity.
-- Consequently the two auxiliary endofunctors can be chosen as L ⋙ R and the identity.
private theorem compareCounit {A B : Type u} [Category.{v} A] [Category.{v} B]
    [CategoryWithWeakEquivalences A] [CategoryWithWeakEquivalences B]
    [(weakEquivalences A).ContainsIdentities] [(weakEquivalences B).ContainsIdentities]
    [(weakEquivalences A).IsStableUnderComposition]
    [(weakEquivalences B).HasTwoOutOfThreeProperty]
    (L : A ⥤ B)
    (hL : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (L.map f))
    (r : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), WeakEquivalence (L.map f) → WeakEquivalence f)
    (R : B ⥤ A) (ε : R ⋙ L ⟶ 𝟭 B) (η : L ⋙ R ⟶ 𝟭 A)
    (hε : ∀ Y, WeakEquivalence (ε.app Y)) (hη : ∀ X, WeakEquivalence (η.app X)) :
    absoluteCartesianEquivalences (relativeNerveMap L hL) := by
  have hR ⦃X Y : B⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (R.map f) := by
    have := hε X
    have := hε Y
    exact r _ (weakEquivalence_of_postcomp_of_fac (ε.naturality f)
      (hfg := inferInstanceAs (WeakEquivalence (ε.app X ≫ f))))
  exact absoluteCartesianEquivalences_relativeNerveMap_of_inverse L R hL hR (L ⋙ R) (𝟭 B)
    (fun ⦃_ _⦄ _ h ↦ hR _ (hL _ h)) (fun ⦃_ _⦄ _ h ↦ h) η (𝟙 _) ε (𝟙 _) hη
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 ((L ⋙ R).obj X)))) hε
    (fun Y ↦ inferInstanceAs (WeakEquivalence (𝟙 Y)))

-- The arrows for fibrant replacement have the opposite orientation.
private theorem compareUnit {A B : Type u} [Category.{v} A] [Category.{v} B]
    [CategoryWithWeakEquivalences A] [CategoryWithWeakEquivalences B]
    [(weakEquivalences A).ContainsIdentities] [(weakEquivalences B).ContainsIdentities]
    [(weakEquivalences A).IsStableUnderComposition]
    [(weakEquivalences B).HasTwoOutOfThreeProperty]
    (L : A ⥤ B)
    (hL : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (L.map f))
    (r : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), WeakEquivalence (L.map f) → WeakEquivalence f)
    (R : B ⥤ A) (η : 𝟭 B ⟶ R ⋙ L) (ε : 𝟭 A ⟶ L ⋙ R)
    (hη : ∀ Y, WeakEquivalence (η.app Y)) (hε : ∀ X, WeakEquivalence (ε.app X)) :
    absoluteCartesianEquivalences (relativeNerveMap L hL) := by
  have hR ⦃X Y : B⦄ (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (R.map f) := by
    have := hη X
    have := hη Y
    have : WeakEquivalence ((𝟭 B).map f ≫ η.app Y) :=
      inferInstanceAs (WeakEquivalence (f ≫ η.app Y))
    exact r _ (weakEquivalence_of_precomp_of_fac (η.naturality f).symm)
  exact absoluteCartesianEquivalences_relativeNerveMap_of_inverse L R hL hR (𝟭 A) (R ⋙ L)
    (fun ⦃_ _⦄ _ h ↦ h) (fun ⦃_ _⦄ _ h ↦ hL _ (hR _ h)) (𝟙 _) ε (𝟙 _) η
    (fun X ↦ inferInstanceAs (WeakEquivalence (𝟙 X))) hε
    (fun Y ↦ inferInstanceAs (WeakEquivalence (𝟙 ((R ⋙ L).obj Y)))) hη

private theorem cofibrantReplacementData
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)] :
    ∃ (Q : C ⥤ C) (π : Q ⟶ 𝟭 C), ∀ X, IsCofibrant (Q.obj X) ∧
      Fibration (π.app X) ∧ WeakEquivalence (π.app X) := by
  let e := functorialFactorizationData (cofibrations C) (trivialFibrations C)
  let s : C ⥤ Arrow C :=
    { obj X := Arrow.mk (initial.to X)
      map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _) }
  refine ⟨s ⋙ e.Z, ⟨fun X ↦ e.p.app (s.obj X), fun _ _ f ↦ e.p.naturality (s.map f)⟩, fun X ↦ ?_⟩
  have : IsCofibrant (Arrow.leftFunc.obj (s.obj X)) := by
    change IsCofibrant (⊥_ C)
    rw [isCofibrant_iff, initial.hom_ext (initial.to (⊥_ C)) (𝟙 _)]
    infer_instance
  have : Cofibration (e.i.app (s.obj X)) := (cofibration_iff _).mpr (e.hi _)
  exact ⟨isCofibrant_of_cofibration (e.i.app (s.obj X)), (mem_trivialFibrations_iff _).mp (e.hp _)⟩

private theorem fibrantReplacementData
    [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)] :
    ∃ (R : C ⥤ C) (η : 𝟭 C ⟶ R), ∀ X, IsFibrant (R.obj X) ∧
      Cofibration (η.app X) ∧ WeakEquivalence (η.app X) := by
  let e := functorialFactorizationData (trivialCofibrations C) (fibrations C)
  let t : C ⥤ Arrow C :=
    { obj X := Arrow.mk (terminal.from X)
      map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _) }
  refine ⟨t ⋙ e.Z, ⟨fun X ↦ e.i.app (t.obj X), fun _ _ f ↦ e.i.naturality (t.map f)⟩, fun X ↦ ?_⟩
  have : IsFibrant (Arrow.rightFunc.obj (t.obj X)) := by
    change IsFibrant (⊤_ C)
    rw [isFibrant_iff, terminal.hom_ext (terminal.from (⊤_ C)) (𝟙 _)]
    infer_instance
  have : Fibration (e.p.app (t.obj X)) := (fibration_iff _).mpr (e.hp _)
  exact ⟨isFibrant_of_fibration (e.p.app (t.obj X)), (mem_trivialCofibrations_iff _).mp (e.hi _)⟩

private lemma compareCofibrant (Q : C ⥤ C) (π : Q ⟶ 𝟭 C)
    (h : ∀ X, IsCofibrant (Q.obj X) ∧ Fibration (π.app X) ∧ WeakEquivalence (π.app X)) :
    absoluteCartesianEquivalences (cofibrantNerveInclusion C) ∧
      absoluteCartesianEquivalences (bifibrantToFibrantNerve C) := by
  constructor
  · let G := (cofibrantObjects C).lift Q (fun X ↦ (h X).1)
    let p : CofibrantObject.ι ⋙ G ⟶ 𝟭 (CofibrantObject C) :=
      { app X := ObjectProperty.homMk (π.app X.obj)
        naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (π.naturality f.hom) }
    exact compareCounit CofibrantObject.ι _
      (fun ⦃_ _⦄ f ↦ (weakEquivalence_iff_of_objectProperty C f).mpr) G π p
      (fun X ↦ (h X).2.2) (fun X ↦ (weakEquivalence_iff_of_objectProperty C (p.app X)).mpr
        (h X.obj).2.2)
  · let G := (bifibrantObjects C).lift (FibrantObject.ι ⋙ Q) fun X ↦ by
      have := (h X.obj).2.1
      have : IsFibrant ((𝟭 C).obj X.obj) := X.property
      exact ⟨(h X.obj).1, isFibrant_of_fibration (π.app X.obj)⟩
    let p : G ⋙ BifibrantObject.ιFibrantObject ⟶ 𝟭 (FibrantObject C) :=
      { app X := ObjectProperty.homMk (π.app X.obj)
        naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (π.naturality f.hom) }
    let q : BifibrantObject.ιFibrantObject ⋙ G ⟶ 𝟭 (BifibrantObject C) :=
      { app X := ObjectProperty.homMk (π.app X.obj)
        naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (π.naturality f.hom) }
    exact compareCounit BifibrantObject.ιFibrantObject _
      (fun ⦃_ _⦄ f hf ↦ (weakEquivalence_iff_of_objectProperty C f).mpr
        ((weakEquivalence_iff_of_objectProperty C
          (BifibrantObject.ιFibrantObject.map f)).mp hf)) G p q
      (fun X ↦ (weakEquivalence_iff_of_objectProperty C (p.app X)).mpr (h X.obj).2.2)
      (fun X ↦ (weakEquivalence_iff_of_objectProperty C (q.app X)).mpr (h X.obj).2.2)

private lemma compareFibrant (R : C ⥤ C) (η : 𝟭 C ⟶ R)
    (h : ∀ X, IsFibrant (R.obj X) ∧ Cofibration (η.app X) ∧ WeakEquivalence (η.app X)) :
    absoluteCartesianEquivalences (fibrantNerveInclusion C) ∧
      absoluteCartesianEquivalences (bifibrantToCofibrantNerve C) := by
  constructor
  · let G := (fibrantObjects C).lift R (fun X ↦ (h X).1)
    let p : 𝟭 (FibrantObject C) ⟶ FibrantObject.ι ⋙ G :=
      { app X := ObjectProperty.homMk (η.app X.obj)
        naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (η.naturality f.hom) }
    exact compareUnit FibrantObject.ι _
      (fun ⦃_ _⦄ f ↦ (weakEquivalence_iff_of_objectProperty C f).mpr) G η p
      (fun X ↦ (h X).2.2) (fun X ↦ (weakEquivalence_iff_of_objectProperty C (p.app X)).mpr
        (h X.obj).2.2)
  · let G := (bifibrantObjects C).lift (CofibrantObject.ι ⋙ R) fun X ↦ by
      have := (h X.obj).2.1
      have : IsCofibrant ((𝟭 C).obj X.obj) := X.property
      exact ⟨isCofibrant_of_cofibration (η.app X.obj), (h X.obj).1⟩
    let p : 𝟭 (CofibrantObject C) ⟶ G ⋙ BifibrantObject.ιCofibrantObject :=
      { app X := ObjectProperty.homMk (η.app X.obj)
        naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (η.naturality f.hom) }
    let q : 𝟭 (BifibrantObject C) ⟶ BifibrantObject.ιCofibrantObject ⋙ G :=
      { app X := ObjectProperty.homMk (η.app X.obj)
        naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (η.naturality f.hom) }
    exact compareUnit BifibrantObject.ιCofibrantObject _
      (fun ⦃_ _⦄ f hf ↦ (weakEquivalence_iff_of_objectProperty C f).mpr
        ((weakEquivalence_iff_of_objectProperty C
          (BifibrantObject.ιCofibrantObject.map f)).mp hf)) G p q
      (fun X ↦ (weakEquivalence_iff_of_objectProperty C (p.app X)).mpr (h X.obj).2.2)
      (fun X ↦ (weakEquivalence_iff_of_objectProperty C (q.app X)).mpr (h X.obj).2.2)

/-- The two routes from bifibrant objects to all objects agree strictly and the four
inclusion maps are equivalences after inverting weak equivalences (HA 1.3.4.16). -/
public theorem equivalentReplacementNerves
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)]
    [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)] :
    bifibrantToCofibrantNerve C ≫ cofibrantNerveInclusion C =
      bifibrantToFibrantNerve C ≫ fibrantNerveInclusion C ∧
    absoluteCartesianEquivalences (cofibrantNerveInclusion C) ∧
    absoluteCartesianEquivalences (fibrantNerveInclusion C) ∧
    absoluteCartesianEquivalences (bifibrantToCofibrantNerve C) ∧
    absoluteCartesianEquivalences (bifibrantToFibrantNerve C) := by
  obtain ⟨Q, π, hQ⟩ := cofibrantReplacementData C
  obtain ⟨R, η, hR⟩ := fibrantReplacementData C
  obtain ⟨hc, hbf⟩ := compareCofibrant C Q π hQ
  obtain ⟨hf, hbc⟩ := compareFibrant C R η hR
  exact ⟨MarkedSSet.hom_ext rfl, hc, hf, hbc, hbf⟩

/-- In a combinatorial model category the two factorizations are automatic. -/
public theorem equivalentReplacementNerves_of_combinatorial
    (h : IsCombinatorialModelCategory.{w} C) :
    bifibrantToCofibrantNerve C ≫ cofibrantNerveInclusion C =
      bifibrantToFibrantNerve C ≫ fibrantNerveInclusion C ∧
    absoluteCartesianEquivalences (cofibrantNerveInclusion C) ∧
    absoluteCartesianEquivalences (fibrantNerveInclusion C) ∧
    absoluteCartesianEquivalences (bifibrantToCofibrantNerve C) ∧
    absoluteCartesianEquivalences (bifibrantToFibrantNerve C) := by
  have := h.isLocallyPresentable
  obtain ⟨I, J, _, _, hc, ht, hi, hj⟩ := h.exists_generators
  have h₁ := hasFunctorialFactorization_smallObject I
  have h₂ := hasFunctorialFactorization_smallObject J
  rw [← hc, hi] at h₁
  rw [← ht, hj] at h₂
  exact equivalentReplacementNerves C

/-- Any commuting comparison square on marked localizations over a point induces a
categorical equivalence on the underlying quasicategories whenever the input map is
an absolute Cartesian equivalence. The comparison need not be the map of a chosen
replacement functor. -/
public theorem categoricalEquivalence_replacementComparison
    {A B : MarkedSSet.{u}} (f : A ⟶ B) (hf : absoluteCartesianEquivalences f)
    {X Y : MarkedSSetOver (Δ[0] : SSet.{u})}
    (i : overPointFunctor.obj A ⟶ X) (j : overPointFunctor.obj B ⟶ Y)
    (hi : IsCartesianEquivalence i) (hj : IsCartesianEquivalence j)
    (hX : markedAnodyne.rlp X.hom) (hY : markedAnodyne.rlp Y.hom)
    (g : X ⟶ Y) (w : overPointFunctor.map f ≫ j = i ≫ g) :
    SimplicialMap.IsCategoricalEquivalence g.left.hom := by
  let W := cartesianEquivalences (Δ[0] : SSet.{u})
  have hg : IsCartesianEquivalence g := by
    apply W.of_precomp i g hi
    rw [← w]
    exact W.comp_mem _ _ hf hj
  -- Over the point, pullback along the identity identifies the only fiber with its total space.
  -- The sole vertex fiber is the pullback along the identity of the point.
  let s := 𝟙 (Δ[0] : SSet.{u})
  have h := (cartesianEquivalence_iff_underlying_vertexFibers hX hY g).mp hg s
  have h' := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr h
  have hx := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst X.hom.hom s)
  have hy := SimplicialMap.IsCategoricalEquivalence.of_isIso (pullback.fst Y.hom.hom s)
  apply hx.of_precomp
  rw [← baseChangeMap_fst (congrArg MarkedSSet.Hom.hom (Over.w g)) s]
  exact h'.comp hy

private theorem replacementQuasicategory (A : MarkedSSet.{u}) :
    ((markedAnodyneReplacement _).obj (overPointFunctor.obj A)).left.obj.Quasicategory := by
  let X := overPointFunctor.obj A
  obtain ⟨hp, _⟩ := markedAnodyneReplacement_exists_eq_natural X
  exact (SSet.quasicategory_iff_of_isTerminal _
    SSet.stdSimplex.isTerminalObj₀).mpr hp.innerFibration

private theorem replaceMap {A B : MarkedSSet.{u}} (f : A ⟶ B)
    (hf : absoluteCartesianEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence
      (((overPointFunctor ⋙ markedAnodyneReplacement _).map f).left.hom) := by
  let η := markedAnodyneReplacementUnit (Δ[0] : SSet.{u})
  have hu (T : MarkedSSetOver (Δ[0] : SSet.{u})) : IsCartesianEquivalence (η.app T) :=
    isCartesianEquivalence_of_markedAnodyne _ (markedAnodyneReplacementUnit_markedAnodyne T)
  exact categoricalEquivalence_replacementComparison f hf
    (η.app (overPointFunctor.obj A)) (η.app (overPointFunctor.obj B)) (hu _) (hu _)
    (markedAnodyneReplacement_rlp _) (markedAnodyneReplacement_rlp _) _
    (η.naturality (overPointFunctor.map f))

/-- Realize the four comparisons by actual functors between the quasicategories
obtained by functorial marked-anodyne replacement over the point. -/
public theorem categoricalEquivalence_localizedInclusions
    [(cofibrations C).HasFunctorialFactorization (trivialFibrations C)]
    [(trivialCofibrations C).HasFunctorialFactorization (fibrations C)] :
    let L := overPointFunctor.{max u v} ⋙ markedAnodyneReplacement _
    ((L.obj (relativeNerve C)).left.obj).Quasicategory ∧
    ((L.obj (cofibrantMarkedNerve C)).left.obj).Quasicategory ∧
    ((L.obj (relativeNerve (FibrantObject C))).left.obj).Quasicategory ∧
    ((L.obj (relativeNerve (BifibrantObject C))).left.obj).Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence (L.map (cofibrantNerveInclusion C)).left.hom ∧
    SimplicialMap.IsCategoricalEquivalence (L.map (fibrantNerveInclusion C)).left.hom ∧
    SimplicialMap.IsCategoricalEquivalence (L.map (bifibrantToCofibrantNerve C)).left.hom ∧
    SimplicialMap.IsCategoricalEquivalence (L.map (bifibrantToFibrantNerve C)).left.hom := by
  obtain ⟨_, hc, hf, hbc, hbf⟩ := equivalentReplacementNerves C
  exact ⟨replacementQuasicategory _, replacementQuasicategory _, replacementQuasicategory _,
    replacementQuasicategory _, replaceMap _ hc, replaceMap _ hf, replaceMap _ hbc,
    replaceMap _ hbf⟩

/-- The tensor in HA 1.3.4.16 takes cofibrant inputs to a cofibrant output. -/
public theorem isCofibrant_tensor_of_model [MonoidalCategory C] [h : IsMonoidalModelCategory C]
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] : IsCofibrant (X ⊗ Y) := by
  have := h.tensorLeft_isLeftAdjoint X
  exact (isCofibrant_iff_of_isInitial (X ◁ initial.to Y)
    (initialIsInitial.isInitialObj (tensorLeft X) _)).mpr
    (h.tensor.map_cofibration X _ inferInstance).1

/-- In a monoidal model category the tensor of two weak equivalences between
cofibrant objects is a weak equivalence (HA 1.3.4.16). -/
public theorem weakEquivalence_tensor_of_cofibrant [MonoidalCategory C]
    [IsMonoidalModelCategory C] {X X' Y Y' : C} [IsCofibrant X] [IsCofibrant X']
    [IsCofibrant Y] [IsCofibrant Y'] (f : X ⟶ X') (g : Y ⟶ Y')
    [WeakEquivalence f] [WeakEquivalence g] : WeakEquivalence (f ⊗ₘ g) := by
  have h := IsMonoidalModelCategory.tensor (S := C)
  have : WeakEquivalence (f ▷ Y) := (isLeftQuillenBifunctor_flip.mpr h).map_weakEquivalence Y f
  have : WeakEquivalence (X' ◁ g) := h.map_weakEquivalence X' g
  rw [tensorHom_def]
  infer_instance

end
end HigherAlgebra.ModelCategory
