module

public import HASpec.Ch04.S01.S01.I015
import HABook.Ch04.S01.S01.I014
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import LeanFormalizations.Quasicategories.CocartesianComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences

public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory Limits
  MonoidalCategory SSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u

namespace HABook

/-- Having right adjoints after fixing one input depends only on the homotopy class of the tensor
functor. The same right adjoint works after transport. -/
private theorem tensorAdjoints_iff {C : SSet.{u}} [C.Quasicategory]
    {T T' : C ⊗ C ⟶ C} (h : AreHomotopic T T') (insertion : (C _⦋0⦌) → (C ⟶ C ⊗ C)) :
    (∀ c, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (insertion c ≫ T) G) ↔
      (∀ c, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (insertion c ≫ T') G) := by
  constructor
  · intro closed c
    obtain ⟨G, hG⟩ := closed c
    exact ⟨G, hG.of_areHomotopic_left (h.comp_left (insertion c))⟩
  · intro closed c
    obtain ⟨G, hG⟩ := closed c
    exact ⟨G, hG.of_areHomotopic_left (h.symm.comp_left (insertion c))⟩

/-- Swapping the inputs exchanges the two insertions, so a homotopy from the swapped tensor
to the original tensor identifies the left and right closedness conditions. -/
private theorem leftClosed_iff_rightClosed {C : SSet.{u}} [C.Quasicategory]
    {T : C ⊗ C ⟶ C} (h : AreHomotopic (lift (snd C C) (fst C C) ≫ T) T) :
    (∀ c : C _⦋0⦌, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (SSet.const c) (𝟙 C) ≫ T) G) ↔
    (∀ c : C _⦋0⦌, ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint
      (lift (𝟙 C) (SSet.const c) ≫ T) G) := by
  have swap (c : C _⦋0⦌) :
      lift (𝟙 C) (SSet.const c) ≫ lift (snd C C) (fst C C) =
        lift (SSet.const c) (𝟙 C) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simpa only [← Category.assoc, swap] using
    tensorAdjoints_iff h (fun c ↦ lift (𝟙 C) (SSet.const c))

/-- Identify the product indexed by the two inputs with the cartesian simplicial tensor. -/
private noncomputable def twoInputProductIso (C : SSet.{u}) :
    (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ C) ≅ C ⊗ C where
  hom := lift (Pi.π _ ⟨0⟩) (Pi.π _ ⟨1⟩)
  inv := Pi.lift fun i ↦ if i = ⟨0⟩ then fst _ _ else snd _ _
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun ⟨i⟩ ↦ ?_
    fin_cases i <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- A transport along each of the two projections gives the binary comparison in the reviewed
statement. -/
private theorem isTensorFunctor_two_iff {O X : SSet.{u}} {p : X ⟶ O} {a b : O _⦋0⦌}
    (g : ULift.{u} (Fin 2) → Edge a b) (f : Edge a b)
    (T : strictFiber p b ⊗ strictFiber p b ⟶ strictFiber p b) :
    IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T) ↔
      ∃ (F₀ F₁ L : strictFiber p a ⟶ strictFiber p b),
        (∃ H, IsEdgeTransport p (g ⟨0⟩) F₀ H) ∧
        (∃ H, IsEdgeTransport p (g ⟨1⟩) F₁ H) ∧
        (∃ H, IsEdgeTransport p f L H) ∧
        AreHomotopic (lift F₀ F₁ ≫ T) L := by
  have compare (F : ULift.{u} (Fin 2) → (strictFiber p a ⟶ strictFiber p b)) :
      Pi.lift F ≫ (twoInputProductIso (strictFiber p b)).hom = lift (F ⟨0⟩) (F ⟨1⟩) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [twoInputProductIso]
  constructor
  · rintro ⟨F, L, hF, hL, h⟩
    exact ⟨F ⟨0⟩, F ⟨1⟩, L, hF ⟨0⟩, hF ⟨1⟩, hL, by rwa [← Category.assoc, compare] at h⟩
  · rintro ⟨F₀, F₁, L, h₀, h₁, hL, h⟩
    let F (i : ULift.{u} (Fin 2)) := if i = ⟨0⟩ then F₀ else F₁
    refine ⟨F, L, fun ⟨i⟩ ↦ ?_, hL, ?_⟩
    · fin_cases i
      · simpa [F] using h₀
      · simpa [F] using h₁
    · simpa [← Category.assoc, compare, F] using h

/-- An indexed tensor functor gives a binary tensor functor on the same strict fiber. -/
private theorem exists_binaryTensor {X O : SSet.{u}} {p : X ⟶ O} {a b : O _⦋0⦌}
    {g : ULift.{u} (Fin 2) → Edge a b} {f : Edge a b}
    (h : ∃ G, IsTensorFunctor p g f G) :
    ∃ T : strictFiber p b ⊗ strictFiber p b ⟶ strictFiber p b,
      IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨(twoInputProductIso (strictFiber p b)).inv ≫ G, ?_⟩
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hG

/-- Homotopy uniqueness of indexed tensor functors restricts to the binary product. -/
private theorem areHomotopic_binaryTensor {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ HigherAlgebra.FinitePointed.nerve.{u}} {p : X ⟶ O} {a b : O _⦋0⦌}
    {g : ULift.{u} (Fin 2) → Edge a b} {f : Edge a b}
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hpr : IsInfinityOperad (p ≫ r))
    (hsum : IsDirectSum r (N := HigherAlgebra.FinitePointed.obj 2) (fun _ ↦ b) a g)
    {T T' : strictFiber p b ⊗ strictFiber p b ⟶ strictFiber p b}
    (hT : IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T))
    (hT' : IsTensorFunctor p g f ((twoInputProductIso (strictFiber p b)).hom ≫ T')) :
    AreHomotopic T T' := by
  have h := hr.areHomotopic_of_isTensorFunctor hp hpr hsum
    (fun i ↦ Edge.CompStruct.idComp (g i)) (Edge.CompStruct.idComp f) hT hT'
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
    h.comp_left (twoInputProductIso (strictFiber p b)).inv

/-- The closedness clauses follow from existence and homotopy uniqueness of the tensor. -/
private theorem closedMonoidalCategory_of_tensors {C : SSet.{u}} [C.Quasicategory]
    (isTensorProduct : (C ⊗ C ⟶ C) → Prop)
    (existsTensor : ∃ T, isTensorProduct T)
    (uniqueTensor : ∀ T T', isTensorProduct T → isTensorProduct T' → AreHomotopic T T') :
    let IsLeftClosed (T : C ⊗ C ⟶ C) := ∀ c : C _⦋0⦌,
      ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (lift (SSet.const c) (𝟙 C) ≫ T) G
    let IsRightClosed (T : C ⊗ C ⟶ C) := ∀ c : C _⦋0⦌,
      ∃ G : C ⟶ C, IsQuasicategoryLeftAdjoint (lift (𝟙 C) (SSet.const c) ≫ T) G
    let IsClosed (T : C ⊗ C ⟶ C) := IsLeftClosed T ∧ IsRightClosed T
    (∃ T, isTensorProduct T) ∧
      (∀ T T', isTensorProduct T → isTensorProduct T' →
        AreHomotopic T T' ∧
        (IsLeftClosed T ↔ IsLeftClosed T') ∧
        (IsRightClosed T ↔ IsRightClosed T') ∧
        (IsClosed T ↔ IsClosed T')) ∧
      ∀ T, isTensorProduct T → AreHomotopic (lift (snd C C) (fst C C) ≫ T) T →
        (IsLeftClosed T ↔ IsRightClosed T) ∧ (IsClosed T ↔ IsLeftClosed T) := by
  intro IsLeftClosed IsRightClosed IsClosed
  refine ⟨existsTensor, ?_, ?_⟩
  · intro T T' hT hT'
    have h := uniqueTensor T T' hT hT'
    have hLeft : IsLeftClosed T ↔ IsLeftClosed T' :=
      tensorAdjoints_iff h (fun c ↦ lift (SSet.const c) (𝟙 C))
    have hRight : IsRightClosed T ↔ IsRightClosed T' :=
      tensorAdjoints_iff h (fun c ↦ lift (𝟙 C) (SSet.const c))
    exact ⟨h, hLeft, hRight, and_congr hLeft hRight⟩
  · intro T _ h
    have hLeftRight : IsLeftClosed T ↔ IsRightClosed T := leftClosed_iff_rightClosed h
    exact ⟨hLeftRight, ⟨And.left, fun hLeft ↦ ⟨hLeft, hLeftRight.mp hLeft⟩⟩⟩

/-- Pulling back along the identity on finite pointed sets does not change the operad. -/
private theorem isInfinityOperad_of_id_pullback {O : SSet.{u}} [O.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u})
    [(pullback r (𝟙 _)).Quasicategory]
    (h : IsInfinityOperad (pullback.fst r (𝟙 _) ≫ r)) : IsInfinityOperad r := by
  let k := pullback.fst r (𝟙 _)
  let j := inv k
  have hj : IsCocartesianFibration j := (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso j)
  have hjk : j ≫ k ≫ r = r := by simp [← Category.assoc, j]
  have terminalFiber (v : (pullback r (𝟙 _)) _⦋0⦌) : IsTerminal (strictFiber j v) :=
    stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd j (SSet.const v))).symm
  suffices IsInfinityOperad (j ≫ k ≫ r) by rwa [hjk] at this
  refine h.comp_of_categoricalEquivalences hj fun N v hv ↦ ?_
  obtain ⟨z, edges, _, directSum⟩ := h.1.exists_isDirectSum hv
  choose F hF using fun i ↦ exists_isEdgeTransport hj (edges i)
  refine ⟨z, edges, F, directSum, hF, ?_⟩
  let productTerminal : IsTerminal (∏ᶜ fun i ↦ strictFiber j (z i)) :=
    IsTerminal.ofUniqueHom (fun A ↦ Pi.lift fun i ↦ (terminalFiber (z i)).from A)
      fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ (terminalFiber (z i)).hom_ext _ _
  have : IsIso (Pi.lift F) := isIso_of_isTerminal (terminalFiber v) productTerminal _
  exact MorphismProperty.of_isIso categoricalEquivalences _

/-- Higher Algebra, Definition 4.1.1.15. The closedness conditions are independent of
the tensor product witness, and agree under a homotopy reversing the two factors. -/
theorem closedMonoidalCategory : HASpec.closedMonoidalCategory.{u} := by
  unfold HASpec.closedMonoidalCategory
  intro _ LinOrd fiber _ _ _ AssocObj toFP _ assocProj AssocNerve assocMap _ _ ρAssoc _ μ₂ _ _
    X instX p hp fiberOf C induced isTensorProduct
    leftTensor rightTensor IsLeftClosed IsRightClosed IsClosed
  have pullbackComparison := HABook.symmetricMonoidalOfPullbackToAssoc.{u}
  unfold HASpec.symmetricMonoidalOfPullbackToAssoc at pullbackComparison
  obtain ⟨hPullback, comparison⟩ :=
    pullbackComparison FinitePointed.nerve (𝟙 _) isInfinityOperad_id
  have hId : IsCocartesianFibration (𝟙 FinitePointed.nerve.{u}) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _)
  have hIdOperad : IsInfinityOperad ((𝟙 FinitePointed.nerve.{u}) ≫ 𝟙 _) := by
    rw [Category.comp_id]
    exact isInfinityOperad_id
  have hOperad := (comparison.1 ⟨hId, hIdOperad⟩).2
  have : (pullback assocMap (𝟙 _)).Quasicategory := hPullback
  change IsInfinityOperad (pullback.fst assocMap (𝟙 _) ≫ assocMap) at hOperad
  have hr := isInfinityOperad_of_id_pullback assocMap hOperad
  have hsum : IsDirectSum assocMap (N := FinitePointed.obj 2)
      (fun _ ↦ ComposableArrows.mk₀ (⟨1⟩ : AssocObj)) (ComposableArrows.mk₀ (⟨2⟩ : AssocObj))
      (fun i ↦ nerve.edgeMk (ρAssoc ⟨2⟩ i)) := by
    refine ⟨rfl, fun i ↦ ?_⟩
    let projection := FinitePointed.ρ (FinitePointed.obj 2) i
    have hInert := FinitePointed.isInert_ρ (FinitePointed.obj 2) i
    obtain ⟨y, e, he⟩ := hr.1 (FinitePointed.obj 2) (FinitePointed.obj 1) projection
      hInert (ComposableArrows.mk₀ (⟨2⟩ : AssocObj)) rfl
    change (nerve AssocObj) _⦋0⦌ at y
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    have hb : assocProj.obj b = FinitePointed.obj 1 :=
      nerveMap_app_mk₀_eq_iff.1 he.1.target
    obtain rfl : b = (⟨1⟩ : AssocObj) := ULift.down_injective (congrArg FinitePointed.arity hb)
    obtain ⟨d, rfl⟩ := nerve.edgeMk_surjective e
    have hd : assocProj.map d = projection :=
      mk₁_injective ((nerveMap_app_mk₁ assocProj d).symm.trans he.1)
    change (Σ α : toFP ⟨2⟩ ⟶ toFP ⟨1⟩, ∀ j, LinOrd (fiber α j)) at d
    rcases d with ⟨α, orders⟩
    change α = projection at hd
    subst α
    -- Each inert fiber has one element, so its reflexive order is unique.
    have hOrder : orders = (ρAssoc ⟨2⟩ i).2 := by
      funext j
      apply Subtype.ext
      funext a b
      have hab : a = b := Subtype.ext (Option.some.inj ((hInert j).unique a.2 b.2))
      subst b
      exact propext ⟨fun _ ↦ trivial, fun _ ↦ (orders j).2.1 a⟩
    rwa [hOrder] at he
  change X ⟶ nerve AssocObj at p
  change IsCocartesianFibration p ∧ IsInfinityOperad (p ≫ assocMap) at hp
  obtain ⟨hp, hpr⟩ := hp
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : C.Quasicategory := quasicategory_strictFiber _
  let g (i : ULift.{u} (Fin 2)) := nerve.edgeMk (ρAssoc ⟨2⟩ i)
  let f := nerve.edgeMk μ₂
  have transport {a b : AssocObj} (f : a ⟶ b) (F : fiberOf a ⟶ fiberOf b) :
      induced f F ↔ ∃ H, IsEdgeTransport p (nerve.edgeMk f) F H := by
    constructor
    · rintro ⟨H, h⟩
      exact ⟨H, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
    · rintro ⟨H, h⟩
      exact ⟨H, h.ι₀_comp, h.ι₁_comp, h.comp_eq, h.isCocartesianEdge⟩
  have tensor_iff (T : C ⊗ C ⟶ C) :
      isTensorProduct T ↔ IsTensorFunctor p g f ((twoInputProductIso C).hom ≫ T) := by
    refine Iff.trans ?_ (isTensorFunctor_two_iff g f T).symm
    constructor
    · rintro ⟨F₀, F₁, L, h₀, h₁, hL, h⟩
      exact ⟨F₀, F₁, L, (transport _ _).1 h₀, (transport _ _).1 h₁, (transport _ _).1 hL, h⟩
    · rintro ⟨F₀, F₁, L, h₀, h₁, hL, h⟩
      exact ⟨F₀, F₁, L, (transport _ _).2 h₀, (transport _ _).2 h₁, (transport _ _).2 hL, h⟩
  obtain ⟨T, hT⟩ := exists_binaryTensor (hr.exists_isTensorFunctor hp hpr hsum f)
  exact closedMonoidalCategory_of_tensors isTensorProduct ⟨T, (tensor_iff T).2 hT⟩
    (fun T T' hT hT' ↦ areHomotopic_binaryTensor hr hp hpr hsum
      ((tensor_iff T).1 hT) ((tensor_iff T').1 hT'))


end HABook
