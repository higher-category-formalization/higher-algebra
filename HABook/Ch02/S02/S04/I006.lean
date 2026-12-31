module

public import HASpec.Ch02.S02.S04.I006
import HABook.Ch02.S02.S04.I003
import HABook.Ch02.S02.S04.I005
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Operad.SmashPattern
import all HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Operad.RelativeEnvelope.Basic
import HigherAlgebra.ColoredOperad.SingleColor
import all HigherAlgebra.Operad.SymmetricMonoidal
import HigherAlgebra.Operad.NaturalPreoperad
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.PrescribedVertexHomotopies
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EssentialImageClosure
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The sum on the active subcategory

[Higher Algebra, Remark 2.2.4.6](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=212).
The tensor is induced by the two inert projections and the active fold in the
symmetric monoidal envelope.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CategoryTheory.SemiCartesianMonoidalCategory (fst snd)
open CategoryTheory.CartesianMonoidalCategory (lift)
open HigherAlgebra.FinitePointed (ρ)
open HigherAlgebra.Operad.SmashPattern (Decomposition ordinary)
open HigherToposTheory (AreHomotopic IsCocartesianFibration)
open HigherToposTheory (fullSubcategory range_le_fullSubcategory_of_vertices
  mem_fullSubcategory_obj_zero simplicialJoin simplicialJoinInr trivialKanFibrations
  trivialKanFibrations_iff exists_section_of_trivialKanFibrations)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.SimplicialSet.JoinPrism (fill_cone boundaryLast)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

private abbrev one := FinitePointed.obj.{u} 1
private abbrev two := FinitePointed.obj.{u} 2
private abbrev fold : two.{u} ⟶ one.{u} :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

/-- Transporting the two projections across the unary-fiber isomorphism identifies the
indexed product in the tensor-functor theorem with the binary product. -/
private def binaryFiberIso {A D : SSet.{u}} (e : D ≅ A) :
    (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ D) ≅ A ⊗ A where
  hom := lift (Pi.π _ ⟨0⟩ ≫ e.hom) (Pi.π _ ⟨1⟩ ≫ e.hom)
  inv := Pi.lift fun j ↦ (if j.down = 0 then fst A A else snd A A) ≫ e.inv
  hom_inv_id := by
    apply Pi.hom_ext
    rintro ⟨j⟩
    fin_cases j <;> simp [Category.assoc]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]

private theorem tensorFunctor_iff {Y A : SSet.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
    (e : nerveFiber q one ≅ A) (G : A ⊗ A ⟶ A) :
    IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i)) (nerve.edgeMk fold)
        ((binaryFiberIso e).hom ≫ G ≫ e.inv) ↔
      ∃ (F : ULift.{u} (Fin 2) → (nerveFiber q two ⟶ nerveFiber q one))
          (L : nerveFiber q two ⟶ nerveFiber q one),
        (∀ i, IsFiberTransport q (ρ two i) (F i)) ∧
          IsFiberTransport q fold L ∧
          AreHomotopic (lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) (L ≫ e.hom) := by
  have hcomp (F : ULift.{u} (Fin 2) → (nerveFiber q two ⟶ nerveFiber q one)) :
      Pi.lift F ≫ (binaryFiberIso e).hom = lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [binaryFiberIso]
  constructor
  · rintro ⟨F, L, hF, hL, h⟩
    change ULift.{u} (Fin 2) → (nerveFiber q two ⟶ nerveFiber q one) at F
    change nerveFiber q two ⟶ nerveFiber q one at L
    refine ⟨F, L, fun i ↦ isFiberTransport_iff.mpr (hF i), isFiberTransport_iff.mpr hL, ?_⟩
    have h' : AreHomotopic
        ((Pi.lift F ≫ (binaryFiberIso e).hom ≫ G ≫ e.inv) ≫ e.hom) (L ≫ e.hom) :=
      h.comp_right e.hom
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, hcomp] at h'
    exact h'
  · rintro ⟨F, L, hF, hL, h⟩
    refine ⟨F, L, fun i ↦ isFiberTransport_iff.mp (hF i), isFiberTransport_iff.mp hL, ?_⟩
    have h' : AreHomotopic
        ((lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) ≫ e.inv) ((L ≫ e.hom) ≫ e.inv) :=
      h.comp_right e.inv
    rw [← hcomp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] at h'
    exact h'

private theorem exists_unique_binaryTensor {Y A : SSet.{u}} [Y.Quasicategory]
    {q : Y ⟶ FinitePointed.nerve.{u}} (hq : IsCocartesianFibration q)
    (hop : IsInfinityOperad (q ≫ 𝟙 _)) (e : nerveFiber q one ≅ A) :
    let isOplus (G : A ⊗ A ⟶ A) := IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i))
      (nerve.edgeMk fold) ((binaryFiberIso e).hom ≫ G ≫ e.inv)
    (∃ G, isOplus G) ∧ (∀ G G', isOplus G → isOplus G' → AreHomotopic G G') := by
  intro isOplus
  obtain ⟨T, hT⟩ : ∃ T : (∏ᶜ fun _ : ULift.{u} (Fin 2) ↦ nerveFiber q one) ⟶
      nerveFiber q one, IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i))
        (nerve.edgeMk fold) T :=
    isInfinityOperad_id.exists_isTensorFunctor hq hop (isDirectSum_id two) (nerve.edgeMk fold)
  refine ⟨⟨(binaryFiberIso e).inv ≫ T ≫ e.hom, ?_⟩, ?_⟩
  · change IsTensorFunctor _ _ _ ((binaryFiberIso e).hom ≫
      ((binaryFiberIso e).inv ≫ T ≫ e.hom) ≫ e.inv)
    rw [← Category.assoc (binaryFiberIso e).hom, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact hT
  · intro G G' hG hG'
    have h := isInfinityOperad_id.areHomotopic_of_isTensorFunctor hq hop (isDirectSum_id two)
      (fun i ↦ Edge.CompStruct.idComp (nerve.edgeMk (ρ two i)))
      (Edge.CompStruct.idComp (nerve.edgeMk fold)) hG hG'
    have cancel (f : A ⊗ A ⟶ A) :
        ((binaryFiberIso e).inv ≫ (binaryFiberIso e).hom ≫ f ≫ e.inv) ≫ e.hom = f := by
      rw [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h' : AreHomotopic
        (((binaryFiberIso e).inv ≫ (binaryFiberIso e).hom ≫ G ≫ e.inv) ≫ e.hom)
        (((binaryFiberIso e).inv ≫ (binaryFiberIso e).hom ≫ G' ≫ e.inv) ≫ e.hom) :=
      (h.comp_left (binaryFiberIso e).inv).comp_right e.hom
    rwa [cancel, cancel] at h'


/-- The ordered block projections used in the operadic colimit statements.
The indexing equivalence is the same one used in their base functor. -/
private abbrev orderedBlockProjection {n : ℕ} (M : Fin n → FinitePointed.{u}) (i : Fin n) :
    FinitePointed.obj (∑ j : Fin n, (M j).arity) ⟶ M i :=
  ⟨fun x ↦ match x with
    | none => none
    | some ⟨k⟩ =>
      let b := finSigmaFinEquiv.symm k
      if h : b.1 = i then some ⟨h ▸ b.2⟩ else none, rfl⟩

private theorem orderedBlockDecomposition {n : ℕ} (M : Fin n → FinitePointed.{u}) :
    Decomposition (fun i : ULift.{u} (Fin n) ↦ orderedBlockProjection M i.down) := by
  let α := ColoredOperad.finBlocks (fun i ↦ (M i).arity)
  let β : (Σ i : Fin n, Fin (M i).arity) ≃ Fin (∑ i, (M i).arity) := finSigmaFinEquiv
  have hα (i : ULift.{u} (Fin n)) (j : ULift.{u} (Fin (M i.down).arity)) :
      (orderedBlockProjection M i.down).toFun (some (α ⟨i, j⟩)) = some j := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    change (if h : (β.symm (β ⟨i, j⟩)).1 = i then
      some (ULift.up (h ▸ (β.symm (β ⟨i, j⟩)).2)) else none) =
        (some (ULift.up j) : Option (ULift.{u} (Fin (M i).arity)))
    rw [Equiv.symm_apply_apply]
    simp
  refine ⟨fun i j ↦ ⟨some (α ⟨i, j⟩), hα i j, ?_⟩, α, fun k ↦ hα k.1 k.2⟩
  rintro (_ | k) hk
  · exact (Option.some_ne_none j hk.symm).elim
  · rcases hσ : α.symm k with ⟨i', j'⟩
    have hk' : k = α ⟨i', j'⟩ := (α.apply_symm_apply k).symm.trans (congrArg α hσ)
    subst k
    obtain ⟨i⟩ := i
    obtain ⟨i'⟩ := i'
    obtain ⟨j'⟩ := j'
    change (if h : (β.symm (β ⟨i', j'⟩)).1 = i then
      some (ULift.up (h ▸ (β.symm (β ⟨i', j'⟩)).2)) else none) = some j at hk
    rw [Equiv.symm_apply_apply] at hk
    split_ifs at hk with h
    change i' = i at h
    subst i'
    obtain rfl := Option.some.inj hk
    rfl

/-- At each tuple of vertices, the specified ordered block projections lift to inert legs
with those exact target vertices. -/
private theorem exists_orderedBlockLifts {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {n : ℕ} (M : Fin n → FinitePointed.{u}) (z : Fin n → X _⦋0⦌)
    (hz : ∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (M i)) :
    ∃ (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)),
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj (∑ i, (M i).arity)) ∧
        ∀ i, IsCocartesianLift p (e i) (orderedBlockProjection M i) := by
  obtain ⟨x, e, hx, he⟩ :=
    (orderedBlockDecomposition M).lift hp (fun i ↦ z i.down) (fun i ↦ hz i.down)
  exact ⟨x, fun i ↦ e ⟨i⟩, hx, fun i ↦ he ⟨i⟩⟩


/-- Composing a prescribed inert block projection with the projections of its
target gives the projections of the ordered sum. -/
private theorem isDirectSum_of_blockLifts {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {J : Type u} {M : FinitePointed.{u}}
    {N : J → FinitePointed.{u}} {f : ∀ i, M ⟶ N i}
    (hi : ∀ i, FinitePointed.IsInert (f i))
    (α : (Σ i, ordinary (N i)) ≃ ordinary M)
    (hs : ∀ s, (f s.1).toFun (some (α s)) = some s.2)
    {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    {y : J → X _⦋0⦌} {b : ∀ i, Edge x (y i)}
    (hb : ∀ i, IsCocartesianLift p (b i) (f i))
    {z : ∀ i, ordinary (N i) → X _⦋0⦌} {e : ∀ i j, Edge (y i) (z i j)}
    (he : ∀ i, IsDirectSum p (z i) (y i) (e i)) :
    ∃ d, IsDirectSum p (N := M) (fun k ↦ z (α.symm k).1 (α.symm k).2) x d := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  have comp (k : ordinary M) : ∃ d : Edge x (z (α.symm k).1 (α.symm k).2),
      IsCocartesianLift p d (ρ M k) := by
    let s := α.symm k
    obtain ⟨d, ⟨τ⟩⟩ := exists_compStruct (b s.1) (e s.1 s.2)
    have w := (hb s.1).1.comp τ ((he s.1).2 s.2).1
    rw [comp_ρ_eq (hi s.1) (hs s), α.apply_symm_apply k] at w
    exact ⟨d, w, (isCocartesianEdge_iff_of_compStruct τ (hb s.1).2).mp ((he s.1).2 s.2).2⟩
  choose d hd using comp
  exact ⟨d, hx, hd⟩

/-- Coherent relative limit cones with prescribed base and legs. A chosen cone is
required at every vertex. The positive-dimensional lifting problems retain
all prescribed faces, so taking a section preserves the vertexwise condition. -/
private theorem exists_familyOfRelativeCones {D K X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (q : simplicialJoin Δ[0] D ⊗ K ⟶ S) (g : D ⊗ K ⟶ X)
    (hg : g ≫ p = (simplicialJoinInr Δ[0] D ▷ K) ≫ q)
    (good : (simplicialJoin Δ[0] D ⟶ X) → Prop)
    (hlim : ∀ c, good c → IsRelativeLimitDiagram p c)
    (h₀ : ∀ k : K _⦋0⦌, ∃ c : simplicialJoin Δ[0] D ⟶ X,
      c ≫ p = lift (𝟙 _) (SSet.const k) ≫ q ∧
      simplicialJoinInr Δ[0] D ≫ c = lift (𝟙 D) (SSet.const k) ≫ g ∧ good c) :
    ∃ l : simplicialJoin Δ[0] D ⊗ K ⟶ X,
      l ≫ p = q ∧ (simplicialJoinInr Δ[0] D ▷ K) ≫ l = g ∧
      ∀ k : K _⦋0⦌, good (lift (𝟙 _) (SSet.const k) ≫ l) := by
  let J := simplicialJoin (Δ[0] : SSet.{u}) D
  let j : D ⟶ J := simplicialJoinInr Δ[0] D
  let G : ObjectProperty ((ihom J).obj X).HomotopyCategory := fun v ↦
    good ((functionSpaceVertexEquiv J X).symm (HomotopyCategory.objEquiv v))
  let R := fullSubcategory ((ihom J).obj X) G
  let r := lift (R.ι ≫ (ihom J).map p) (R.ι ≫ (pre j).app X)
  let b₀ := lift (curry q) (curry g)
  let P := pullback r b₀
  let π : P ⟶ K := pullback.snd r b₀
  let ι : P ⟶ (ihom J).obj X := pullback.fst r b₀ ≫ R.ι
  have over : ι ≫ (ihom J).map p = π ≫ curry q := by
    change pullback.fst r b₀ ≫ R.ι ≫ (ihom J).map p = pullback.snd r b₀ ≫ curry q
    have w := (pullback.condition (f := r) (g := b₀)) =≫
      fst ((ihom J).obj S) ((ihom D).obj X)
    rw [Category.assoc, Category.assoc] at w
    change pullback.fst r b₀ ≫ lift _ _ ≫ fst _ _ =
      pullback.snd r b₀ ≫ lift _ _ ≫ fst _ _ at w
    simpa only [CartesianMonoidalCategory.lift_fst] using w
  have base : ι ≫ (pre j).app X = π ≫ curry g := by
    change pullback.fst r b₀ ≫ R.ι ≫ (pre j).app X = pullback.snd r b₀ ≫ curry g
    have w := (pullback.condition (f := r) (g := b₀)) =≫
      snd ((ihom J).obj S) ((ihom D).obj X)
    rw [Category.assoc, Category.assoc] at w
    change pullback.fst r b₀ ≫ lift _ _ ≫ snd _ _ =
      pullback.snd r b₀ ≫ lift _ _ ≫ snd _ _ at w
    simpa only [CartesianMonoidalCategory.lift_snd] using w
  have over_un {T : SSet.{u}} (a : T ⟶ P) :
      uncurry (a ≫ ι) ≫ p = (J ◁ (a ≫ π)) ≫ q := by
    rw [← uncurry_natural_right, Category.assoc, over, ← Category.assoc, uncurry_natural_left,
      uncurry_curry]
  have base_un {T : SSet.{u}} (a : T ⟶ P) :
      (j ▷ T) ≫ uncurry (a ≫ ι) = (D ◁ (a ≫ π)) ≫ g := by
    rw [← uncurry_pre_app, Category.assoc, base, ← Category.assoc, uncurry_natural_left,
      uncurry_curry]
  have ok {T : SSet.{u}} (a : T ⟶ P) (t : T _⦋0⦌) :
      good (lift (𝟙 J) (SSet.const t) ≫ uncurry (a ≫ ι)) := by
    rw [← functionSpaceVertexEquiv_symm_app]
    exact (mem_fullSubcategory_obj_zero G _).1
      ((a ≫ pullback.fst r b₀).app _ t).property
  have triv : trivialKanFibrations π := by
    apply (trivialKanFibrations_iff _).2
    intro n
    refine ⟨fun {a b} sq ↦ ?_⟩
    let f := uncurry (a ≫ ι)
    let q' := (J ◁ b) ≫ q
    let g' := (D ◁ b) ≫ g
    have hf : f ≫ p = (J ◁ (boundary n).ι) ≫ q' := by
      dsimp only [f, q']
      rw [over_un, sq.w, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hg' : g' ≫ p = (j ▷ Δ[n]) ≫ q' := by
      dsimp only [g', q']
      rw [Category.assoc, hg, whisker_exchange_assoc]
    have hfg : (j ▷ (∂Δ[n] : SSet.{u})) ≫ f = (D ◁ (boundary n).ι) ≫ g' := by
      dsimp only [f, g']
      rw [base_un, sq.w, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    obtain ⟨l, hlp, hlf, hlg, hlgood⟩ : ∃ l : J ⊗ Δ[n] ⟶ X,
        l ≫ p = q' ∧ (J ◁ (boundary n).ι) ≫ l = f ∧
        (j ▷ Δ[n]) ≫ l = g' ∧ ∀ v : (Δ[n] : SSet.{u}) _⦋0⦌,
          good (lift (𝟙 J) (SSet.const v) ≫ l) := by
      by_cases hn : n = 0
      · subst n
        let v := SSet.yonedaEquiv b
        have hb : b = SSet.const v := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        have hcst (A : SSet.{u}) : A ◁ b = lift (fst A Δ[0]) (SSet.const v) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · rw [CartesianMonoidalCategory.whiskerLeft_snd, hb, SSet.comp_const,
              CartesianMonoidalCategory.lift_snd]
        obtain ⟨c, hcp, hcg, hcg'⟩ := h₀ v
        refine ⟨fst J _ ≫ c, ?_, ?_, ?_, ?_⟩
        · dsimp only [q']
          rw [Category.assoc, hcp, hcst, ← Category.assoc]
          exact congrArg (· ≫ q) (show fst J Δ[0] ≫ lift (𝟙 J) (SSet.const v) =
            lift (fst J Δ[0]) (SSet.const v) by
              rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const])
        · have hinit : IsInitial (∂Δ[0] : SSet.{u}) := by
            rw [boundary_zero]
            exact Subcomplex.isInitialBot
          exact (hinit.isInitialObj (tensorLeft J)).hom_ext _ _
        · dsimp only [g']
          rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, show j ≫ c =
            lift (𝟙 D) (SSet.const v) ≫ g from hcg, hcst, ← Category.assoc]
          rfl
        · intro v'
          rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          exact hcg'
      · have hn' := Nat.pos_of_ne_zero hn
        obtain ⟨l, hl, hlf, hlg⟩ := fill_cone D n hn' p q' f g' hf hg' hfg
          (hlim _ (ok a (boundaryLast hn')))
        refine ⟨l, hl, hlf, hlg, fun v ↦ ?_⟩
        let v₀ : (∂Δ[n] : SSet.{u}) _⦋0⦌ := ⟨v, by
          rw [boundary_obj_eq_univ 0 n hn']
          trivial⟩
        have hv : lift (𝟙 J) (SSet.const v) = lift (𝟙 J) (SSet.const v₀) ≫
            (J ◁ (boundary n).ι) := by
          rw [CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
          rfl
        rw [hv, Category.assoc, hlf]
        exact ok a v₀
    let L := Subcomplex.lift (curry l) (range_le_fullSubcategory_of_vertices G _ fun v ↦ by
      change good ((functionSpaceVertexEquiv J X).symm ((curry l).app _ v))
      rw [functionSpaceVertexEquiv_symm_app, uncurry_curry]
      exact hlgood v)
    have hL : L ≫ R.ι = curry l := Subcomplex.lift_ι _ _
    have hpb : L ≫ r = b ≫ b₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [r, b₀]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
          hL, ← curry_natural_right, hlp, show q' = _ from rfl, curry_natural_left, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
      · dsimp only [r, b₀]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc, hL]
        apply uncurry_injective
        rw [uncurry_pre_app, uncurry_curry, hlg, show g' = _ from rfl, Category.assoc,
          CartesianMonoidalCategory.lift_snd, uncurry_natural_left, uncurry_curry]
    let w : (Δ[n] : SSet.{u}) ⟶ P := pullback.lift L b hpb
    refine CommSq.HasLift.mk' ⟨w, ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← cancel_mono R.ι, Category.assoc, hL]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, hlf]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      exact sq.w.symm
  obtain ⟨a, ha⟩ := exists_section_of_trivialKanFibrations triv
  refine ⟨uncurry (a ≫ ι), ?_, ?_, ok a⟩
  · rw [over_un, ha, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [base_un, ha, MonoidalCategory.whiskerLeft_id, Category.id_comp]


open HigherAlgebra.MarkedOver
open HigherAlgebra.Operad.SmashPattern (shape SpecifiedCone)
open HigherToposTheory (simplicialLeftConeDiagram)

/-- Assemble specified decomposition cones with inert legs over the given family of
finite pointed cones. -/
private theorem exists_familyOfInertCones {J : Type u} {K X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (q : shape J ⊗ K ⟶ FinitePointed.nerve.{u}) (g : nerve (Discrete J) ⊗ K ⟶ X)
    (hg : g ≫ p = (simplicialLeftConeDiagram.app _ ▷ K) ≫ q)
    (hpart : ∀ k : K _⦋0⦌, SpecifiedCone (lift (𝟙 _) (SSet.const k) ≫ q)) :
    ∃ l : shape J ⊗ K ⟶ X, l ≫ p = q ∧ (simplicialLeftConeDiagram.app _ ▷ K) ≫ l = g ∧
      ∀ (k : K _⦋0⦌) (i : J), IsInertEdge p (lift (discreteConeLeg i) (SSet.const k) ≫ l) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let D := nerve (Discrete J)
  let Z := naturalPreoperad p
  let f := (isTerminalBase const_mem_inertEdges).from Z
  have hf : f.hom.left.hom = p := hom_base _ _
  let good (c : shape J ⟶ X) := SpecifiedCone (c ≫ p) ∧
    ∀ i : J, IsInertEdge p (discreteConeLeg i ≫ c)
  have hlim (c : shape J ⟶ X) (hc : good c) : IsRelativeLimitDiagram p c := by
    rw [← hf]
    apply (hc.1.tests (isMarkedOperad_naturalPreoperad hp)).1 c
    exact ⟨rfl, fun i ↦ (marked_naturalPreoperad p).ge (hc.2 i)⟩
  obtain ⟨l, hlp, hlg, hgood⟩ := exists_familyOfRelativeCones (D := D) p q g hg good hlim
    (fun k ↦ by
      let γ : shape J ⟶ FinitePointed.nerve.{u} := lift (𝟙 _) (SSet.const k) ≫ q
      let z : D ⟶ X := lift (𝟙 D) (SSet.const k) ≫ g
      have hz : z ≫ f.hom.left.hom = simplicialLeftConeDiagram.app D ≫ γ := by
        refine (congrArg (z ≫ ·) hf).trans ?_
        change (lift (𝟙 D) (SSet.const k) ≫ g) ≫ p =
          simplicialLeftConeDiagram.app D ≫ (lift (𝟙 (shape J)) (SSet.const k) ≫ q)
        rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc]
        apply congrArg (· ≫ q)
        apply CategoryTheory.CartesianMonoidalCategory.hom_ext
        · simp; exact (Category.comp_id _).symm
        · simp [SSet.comp_const]
      have hγ := hpart k
      have hmarked : IsMarkedCone γ (base const_mem_inertEdges) γ := by
        refine ⟨Category.comp_id _, ?_⟩
        obtain ⟨M, N, legs, hlegs, _, he⟩ := hγ
        intro i
        exact ⟨M, N i, legs i, he i, hlegs.1 i⟩
      obtain ⟨c, hc, hcz, hcp⟩ :=
        (hγ.tests (isMarkedOperad_naturalPreoperad hp)).2 z γ hmarked hz
      rw [hf] at hcp
      exact ⟨c, hcp, hcz, hcp.symm ▸ hγ, fun i ↦ (marked_naturalPreoperad p).le (hc.2 i)⟩)
  refine ⟨l, hlp, hlg, fun k i ↦ ?_⟩
  have h : discreteConeLeg i ≫ lift (𝟙 (shape J)) (SSet.const k) =
      lift (discreteConeLeg i) (SSet.const k) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  exact (congrArg (IsInertEdge p) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ l) h))).mp ((hgood k).2 i)


open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose)
open HigherToposTheory (IsCocartesianEdge nerveEdge simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
  (uncurry_const_functionSpaceVertexEquiv)

/-- Cylinders with a common source form one cone of diagrams. -/
private theorem exists_coneOfCylinders {J : Type u} {K X : SSet.{u}}
    (F : K ⟶ X) (H : J → (K ⊗ Δ[1] ⟶ X))
    (h₀ : ∀ i, ι₀ ≫ H i = F) :
    ∃ l : simplicialLeftCone (nerve (Discrete J)) ⊗ K ⟶ X,
      (simplicialLeftConePoint.app _ ▷ K) ≫ l = snd _ _ ≫ F ∧
      ∀ i, (β_ K Δ[1]).hom ≫ (discreteConeLeg i ▷ K) ≫ l = H i := by
  let D := nerve (Discrete J)
  let W := simplicialLeftCone D
  let x := functionSpaceVertexEquiv K X F
  have hδ : K ◁ stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ ι₀ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have hsrc (i : J) : stdSimplex.δ 1 ≫ curry (H i) = SSet.const x := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hδ, Category.assoc, h₀,
      uncurry_const_functionSpaceVertexEquiv]
  obtain ⟨c, hc, hc'⟩ := (existsUnique_discreteCone x (fun i ↦ curry (H i)) hsrc).exists
  obtain ⟨l, hl⟩ : ∃ l : W ⊗ K ⟶ X, transpose l = c := transpose_bijective.surjective c
  refine ⟨l, ?_, fun i ↦ ?_⟩
  · apply transpose_bijective.injective
    rw [← comp_transpose, hl, hc]
    unfold transpose
    rw [← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, ←
      uncurry_const_functionSpaceVertexEquiv, curry_uncurry]
  · have eq : transpose (discreteConeLeg i ▷ K ≫ l) = curry (H i) := by
      rw [← comp_transpose, hl, hc']
    exact curry_injective eq


/-- A family of ordered block decompositions over a prescribed apex diagram
lifts coherently with both endpoints and the bases of all cylinders fixed. -/
private theorem exists_cylinders_over_decompositions {J : Type u} {K X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    (a : K ⟶ FinitePointed.nerve.{u}) (z : J → (K ⟶ X))
    (B : J → (K ⊗ Δ[1] ⟶ FinitePointed.nerve.{u}))
    (h₀ : ∀ i, ι₀ ≫ B i = a) (h₁ : ∀ i, ι₁ ≫ B i = z i ≫ p)
    (hpart : ∀ k : K _⦋0⦌, ∃ (M : FinitePointed.{u}) (N : J → FinitePointed.{u})
        (f : ∀ i, M ⟶ N i), Decomposition f ∧
        a.app (op ⦋0⦌) k = ComposableArrows.mk₀ M ∧
        ∀ i, lift (SSet.const k) (𝟙 _) ≫ B i = nerveEdge (f i)) :
    ∃ A : K ⟶ X, A ≫ p = a ∧ ∀ i : J, ∃ H : K ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = A ∧ ι₁ ≫ H = z i ∧ H ≫ p = B i ∧
      ∀ k : K _⦋0⦌, IsCocartesianEdge p (lift (SSet.const k) (𝟙 _) ≫ H) := by
  let D := nerve (Discrete J)
  let W := shape J
  let j := simplicialLeftConeDiagram.app D
  let pt : (Δ[0] : SSet.{u}) ⟶ W := simplicialLeftConePoint.app D
  obtain ⟨q, hq₀, hqleg⟩ := exists_coneOfCylinders a B h₀
  have hq' (i : J) : (discreteConeLeg i ▷ K) ≫ q = (β_ Δ[1] K).hom ≫ B i := by
    have hw := congrArg ((β_ Δ[1] K).hom ≫ ·) (hqleg i)
    have hh : (β_ Δ[1] K).hom ≫ (β_ K Δ[1]).hom = 𝟙 _ := by
      apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp
    simpa only [← Category.assoc, hh, Category.id_comp] using hw
  have end₀ : (stdSimplex.δ (1 : Fin 2) ▷ K) ≫ (β_ Δ[1] K).hom = snd _ _ ≫ ι₀ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have end₁ : (stdSimplex.δ (0 : Fin 2) ▷ K) ≫ (β_ Δ[1] K).hom = snd _ _ ≫ ι₁ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
        CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, ι₁_snd,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
  let χ := (nonempty_isColimit_discreteVertex J).some
  let G : D ⟶ (ihom K).obj X := χ.desc (Cofan.mk _ (fun i : J ↦
    SSet.const (functionSpaceVertexEquiv K X (z i))))
  obtain ⟨g, hg⟩ : ∃ g : D ⊗ K ⟶ X, transpose g = G := transpose_bijective.surjective G
  have hgleg (i : J) : (discreteVertex i ▷ K) ≫ g = snd _ _ ≫ z i := by
    apply transpose_bijective.injective
    rw [← comp_transpose, hg]
    have h : discreteVertex i ≫ G = SSet.const (functionSpaceVertexEquiv K X (z i)) :=
      χ.fac _ (Discrete.mk i)
    rw [h, transpose, ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      ← uncurry_const_functionSpaceVertexEquiv, curry_uncurry]
  have hqend (i : J) : (discreteVertex i ▷ K) ≫ (j ▷ K) ≫ q = snd _ _ ≫ z i ≫ p := by
    rw [← comp_whiskerRight_assoc, ← δ_zero_discreteConeLeg, comp_whiskerRight_assoc,
      hq', ← Category.assoc, end₁, Category.assoc, h₁]
  have hgp : g ≫ p = (j ▷ K) ≫ q := by
    apply transpose_bijective.injective
    apply Cofan.IsColimit.hom_ext χ
    intro i
    rw [comp_transpose, comp_transpose]
    apply congrArg transpose
    change (discreteVertex i ▷ K) ≫ g ≫ p = (discreteVertex i ▷ K) ≫ (j ▷ K) ≫ q
    rw [← Category.assoc (discreteVertex i ▷ K) g, hgleg, Category.assoc, hqend]
  have slice {A E : SSet.{u}} (f : A ⟶ E) (k : K _⦋0⦌) :
      f ≫ lift (𝟙 E) (SSet.const k) = lift (𝟙 A) (SSet.const k) ≫ (f ▷ K) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const,
      CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp]
  have hspec (k : K _⦋0⦌) : SpecifiedCone (lift (𝟙 W) (SSet.const k) ≫ q) := by
    obtain ⟨M, N, f, hf, hm, hlegs⟩ := hpart k
    refine ⟨M, N, f, hf, ?_, fun i ↦ ?_⟩
    · change pt ≫ lift (𝟙 W) (SSet.const k) ≫ q = _
      rw [← Category.assoc, slice, Category.assoc, hq₀]
      change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const k) ≫ snd Δ[0] K ≫ a = _
      refine ((Category.assoc _ _ _).symm.trans ?_).trans
        (congrArg (SSet.const (X := Δ[0]) (Y := FinitePointed.nerve.{u})) hm)
      rw [CartesianMonoidalCategory.lift_snd, SSet.const_comp]
    · rw [← Category.assoc, slice, Category.assoc, hq', ← Category.assoc]
      have hswap : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) ≫ (β_ Δ[1] K).hom =
          lift (SSet.const k) (𝟙 _) := by
        apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp
      rw [hswap, hlegs]
  obtain ⟨l, hl, hlj, hlegs⟩ := exists_familyOfInertCones hp q g hgp hspec
  let t := lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  have ht : t ≫ snd Δ[0] K = 𝟙 K := CartesianMonoidalCategory.lift_snd _ _
  have ht₀ : ι₀ ≫ (β_ K Δ[1]).hom = t ≫ (stdSimplex.δ (1 : Fin 2) ▷ K) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, ι₀_snd,
        Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc t]
      dsimp only [t]
      rw [CartesianMonoidalCategory.lift_fst, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · simp [t, Category.assoc]
  have ht₁ : ι₁ ≫ (β_ K Δ[1]).hom = t ≫ (stdSimplex.δ (0 : Fin 2) ▷ K) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, ι₁_snd,
        Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc t]
      dsimp only [t]
      rw [CartesianMonoidalCategory.lift_fst, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp [t, Category.assoc]
  refine ⟨t ≫ (pt ▷ K) ≫ l, ?_, fun i ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, hl, hq₀]
    change t ≫ snd Δ[0] K ≫ a = a
    rw [← Category.assoc, ht, Category.id_comp]
  refine ⟨(β_ K Δ[1]).hom ≫ (discreteConeLeg i ▷ K) ≫ l, ?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [← Category.assoc ι₀, ht₀, Category.assoc, ← comp_whiskerRight_assoc, δ_one_discreteConeLeg]
  · rw [← Category.assoc ι₁, ht₁, Category.assoc, ← comp_whiskerRight_assoc,
      δ_zero_discreteConeLeg, comp_whiskerRight_assoc, hlj, hgleg, ← Category.assoc,
      ht, Category.id_comp]
  · rw [Category.assoc, Category.assoc, hl, hqleg]
  · have hswap : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ K Δ[1]).hom =
        lift (𝟙 _) (SSet.const k) := by
      apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hswap, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      Category.id_comp]
    exact (hlegs k i).2


open HigherToposTheory (IsEquivalenceEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

/-- An equivalence of outputs preserves arity and carries every direct-sum
presentation to the same reindexing of its summands. -/
private theorem equivalent_directSum_permutation {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {N : FinitePointed.{u}} {x y : X _⦋0⦌}
    (e : Edge x y) [IsIso (HomotopyCategory.homMk e)]
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∃ σ : Equiv.Perm (ordinary N), ∀ (z : ordinary N → X _⦋0⦌) (b : ∀ i, Edge y (z i)),
        IsDirectSum p z y b → ∃ d, IsDirectSum p (z ∘ σ) x d := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  generalize hM : (p.app (op ⦋0⦌) x).obj 0 = M
  have hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := ComposableArrows.ext₀ hM
  obtain ⟨f, hf⟩ := exists_edgeOver e hx hy
  have hf' := (symm_edge_comp_eq_nerveEdge_iff e f).2 hf
  have he' : IsIso (HomotopyCategory.homMk (e.map p)) := by
    change IsIso ((mapHomotopyCategory p).map (HomotopyCategory.homMk e))
    infer_instance
  have hn : IsEquivalenceEdge (SSet.yonedaEquiv.symm (e.map p).edge) :=
    (isEquivalenceEdge_edge_iff _).2 he'
  have hne : SSet.yonedaEquiv.symm (e.map p).edge = HigherToposTheory.nerveEdge f := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf']
  rw [hne] at hn
  let isof : M ≅ N := @asIso _ _ _ _ f (HigherAlgebra.FactorizationSystems.isIso_of_isEquivalenceEdge hn)
  let E : Option (ordinary M) ≃ Option (ordinary N) :=
    { toFun := f.toFun
      invFun := isof.inv.toFun
      left_inv := fun t ↦ congrArg (fun k : M ⟶ M ↦ k.toFun t) isof.hom_inv_id
      right_inv := fun t ↦ congrArg (fun k : N ⟶ N ↦ k.toFun t) isof.inv_hom_id }
  have hcard : M.arity = N.arity := by
    simpa only [ordinary, Fintype.card_ulift, Fintype.card_fin] using Fintype.card_congr E.removeNone
  have eq : M = N := by
    cases M
    cases N
    congr 1
  clear hM
  subst M
  refine ⟨hx, E.removeNone, fun z b hb ↦ ?_⟩
  have hfi : FinitePointed.IsInert f := fun i ↦ ⟨E.symm (some i), E.apply_symm_apply _, fun _ hx' ↦
    E.injective (hx'.trans (E.apply_symm_apply _).symm)⟩
  have hE (i : ordinary N) : f.toFun (some i) = some (E.removeNone i) := by
    have hn : E (some i) ≠ none := fun h ↦ Option.some_ne_none _
      (E.injective (h.trans f.map_point.symm))
    exact (E.removeNone_some (Option.ne_none_iff_exists'.mp hn)).symm
  have hc := isCocartesianEdge_of_isIso_homMk p e
  have each (i : ordinary N) : ∃ k : Edge x (z (E.removeNone i)),
      IsCocartesianLift p k (ρ N i) := by
    obtain ⟨k, ⟨τ⟩⟩ := exists_compStruct e (b (E.removeNone i))
    have h := hf.comp τ (hb.2 (E.removeNone i)).1
    rw [comp_ρ_eq hfi (hE i)] at h
    exact ⟨k, h, (isCocartesianEdge_iff_of_compStruct τ hc).mp (hb.2 (E.removeNone i)).2⟩
  choose d hd using each
  exact ⟨d, hx, hd⟩

private theorem homotopic_directSum_permutation {K X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {F G : K ⟶ X} (h : AreHomotopic F G)
    (k : K _⦋0⦌) {N : FinitePointed.{u}}
    (hy : p.app (op ⦋0⦌) (G.app (op ⦋0⦌) k) = ComposableArrows.mk₀ N) :
    p.app (op ⦋0⦌) (F.app (op ⦋0⦌) k) = ComposableArrows.mk₀ N ∧
      ∃ σ : Equiv.Perm (ordinary N), ∀ (z : ordinary N → X _⦋0⦌)
        (b : ∀ i, Edge (G.app (op ⦋0⦌) k) (z i)),
        IsDirectSum p z (G.app (op ⦋0⦌) k) b →
          ∃ d, IsDirectSum p (z ∘ σ) (F.app (op ⦋0⦌) k) d := by
  obtain ⟨j⟩ := h.iso_app_zero k
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom j.hom
  have hIso : IsIso (HomotopyCategory.homMk e) := he.symm ▸ inferInstanceAs (IsIso j.hom)
  exact @equivalent_directSum_permutation _ _ p N _ _ e hIso hy

/-- The ordered tensor's object formula determines the object formula for any
homotopic tensor. The reindexing depends only on the equivalence of the outputs. -/
private theorem tensor_object_formula_of_ordered {A X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : HasInertLifts p) (ι : A ⟶ X)
    {G G₀ : A ⊗ A ⟶ A} (hG : AreHomotopic G G₀)
    (M N : FinitePointed.{u}) (x y : A _⦋0⦌)
    (hx : p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N)
    (h₀ : ∀ (z : ordinary M → X _⦋0⦌) (w : ordinary N → X _⦋0⦌)
        (a : ∀ i, Edge (ι.app (op ⦋0⦌) x) (z i))
        (b : ∀ j, Edge (ι.app (op ⦋0⦌) y) (w j)),
      IsDirectSum p z (ι.app (op ⦋0⦌) x) a → IsDirectSum p w (ι.app (op ⦋0⦌) y) b →
      ∃ d, IsDirectSum p (N := FinitePointed.obj (M.arity + N.arity))
        (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down)
        (ι.app (op ⦋0⦌) (G₀.app (op ⦋0⦌) (x, y))) d) :
    let s := ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) (x, y))
    let S := FinitePointed.obj.{u} (M.arity + N.arity)
    p.app (op ⦋0⦌) s = ComposableArrows.mk₀ S ∧
      ∃ σ : Equiv.Perm (ordinary S), ∀ (z : ordinary M → X _⦋0⦌) (w : ordinary N → X _⦋0⦌)
          (a : ∀ i, Edge (ι.app (op ⦋0⦌) x) (z i))
          (b : ∀ j, Edge (ι.app (op ⦋0⦌) y) (w j)),
        IsDirectSum p z (ι.app (op ⦋0⦌) x) a → IsDirectSum p w (ι.app (op ⦋0⦌) y) b →
          ∃ d, IsDirectSum p (N := S)
            (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) (σ k).down) s d := by
  intro s S
  obtain ⟨z, a, _, ha⟩ := hp.exists_isDirectSum hx
  obtain ⟨w, b, _, hb⟩ := hp.exists_isDirectSum hy
  obtain ⟨d, hd⟩ := h₀ z w a b ha hb
  obtain ⟨hs, σ, hσ⟩ := homotopic_directSum_permutation (hG.comp_right ι) (x, y) hd.1
  exact ⟨hs, σ, fun z w a b ha hb ↦
    let ⟨e, he⟩ := h₀ z w a b ha hb
    hσ _ e he⟩


open HigherToposTheory (evalAtVertex)
open HigherAlgebra.Operad.MonoidalEnvelope (Env' π₁ π₂ q' ActiveArrow activeSource activeTarget
  mkVertex mkVertex_fst mkVertex_snd mkVertex_proj mkEdge mkEdge_fst mkEdge_proj
  mkEdge_isCocartesian exists_iso_activeArrowsSubcomplex)

/-- The ordinary active-arrow presentation of the relative envelope over the
nerve of finite pointed sets preserves both projections. -/
private theorem exists_envelopeIso_preserves_projections {C : SSet.{u}}
    (p : C ⟶ FinitePointed.nerve.{u}) :
    ∃ e : Env' p ≅ RelativeEnvelope.obj (𝟙 _) p,
      e.hom ≫ RelativeEnvelope.source (𝟙 _) p = π₁ p ∧
      e.hom ≫ RelativeEnvelope.proj (𝟙 _) p = q' p := by
  obtain ⟨e, h₀, h₁⟩ := exists_iso_activeArrowsSubcomplex.{u}
  let ev₀ := evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) FinitePointed.nerve.{u}
  let ev₁ := evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) FinitePointed.nerve.{u}
  let t := pullback.map p (nerveMap.{u, u} activeSource.{u})
    p (activeArrowsSubcomplex.{u}.ι ≫ ev₀) (𝟙 C) e.hom (𝟙 _)
    (by simp) (by rw [Category.comp_id, h₀])
  refine ⟨asIso t, ?_, ?_⟩
  · change t ≫ pullback.fst _ _ = π₁ p
    rw [pullback.lift_fst, Category.comp_id]
  · change t ≫ pullback.snd _ _ ≫ activeArrowsSubcomplex.{u}.ι ≫ ev₁ = q' p
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, h₁]

private theorem exists_envelopeProjectionLift {C : SSet.{u}}
    {p : C ⟶ FinitePointed.nerve.{u}} {x y : C _⦋0⦌} {S T : ActiveArrow.{u}}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ S.obj.left)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ T.obj.left)
    (φ : S ⟶ T) (e : Edge x y) (he : IsCocartesianLift p e φ.hom.left)
    (hφ : FinitePointed.IsInert φ.hom.left) :
    ∃ k : Edge (mkVertex p hx) (mkVertex p hy), IsCocartesianLift (q' p) k φ.hom.right := by
  let e' : Edge ((π₁ p).app (op ⦋0⦌) (mkVertex p hx)) ((π₁ p).app (op ⦋0⦌) (mkVertex p hy)) :=
    Edge.mk e.edge (e.src_eq.trans (mkVertex_fst p hx).symm)
      (e.tgt_eq.trans (mkVertex_fst p hy).symm)
  have he' : IsCocartesianLift p e' φ.hom.left := he
  exact ⟨_, mkEdge_proj p e' φ (mkVertex_snd p hx) (mkVertex_snd p hy) he'.1,
    mkEdge_isCocartesian p e' φ (mkVertex_snd p hx) (mkVertex_snd p hy) he' hφ⟩


private abbrev binaryN (M N : FinitePointed.{u}) (i : ULift.{u} Bool) : FinitePointed.{u} :=
  if i.down then N else M

private abbrev binaryS (M N : FinitePointed.{u}) :=
  FinitePointed.obj.{u} (M.arity + N.arity)

private def binaryEquiv (M N : FinitePointed.{u}) :
    (Σ i, ordinary (binaryN M N i)) ≃ ordinary (binaryS M N) where
  toFun
    | ⟨⟨false⟩, j⟩ => ⟨Fin.castAdd N.arity j.down⟩
    | ⟨⟨true⟩, j⟩ => ⟨Fin.natAdd M.arity j.down⟩
  invFun x := Fin.addCases (fun j ↦ ⟨⟨false⟩, ⟨j⟩⟩) (fun j ↦ ⟨⟨true⟩, ⟨j⟩⟩) x.down
  left_inv := by
    rintro ⟨⟨i⟩, ⟨j⟩⟩
    cases i
    · exact Fin.addCases_left _
    · exact Fin.addCases_right _
  right_inv := by
    rintro ⟨k⟩
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
    | right j =>
      simp only [Fin.addCases_right]

private abbrev blockIndex (i : ULift.{u} Bool) : ordinary two.{u} :=
  ⟨if i.down then 1 else 0⟩

private def binaryBlockMap (M N : FinitePointed.{u}) : binaryS M N ⟶ two.{u} :=
  ⟨fun x ↦ x.map fun j ↦ blockIndex ((binaryEquiv M N).symm j).1, rfl⟩

private def binaryBlockProj (M N : FinitePointed.{u}) (i : ULift.{u} Bool) :
    binaryS M N ⟶ binaryN M N i :=
  ⟨fun x ↦ x.bind fun k ↦
    let s := (binaryEquiv M N).symm k
    if h : s.1 = i then some (h ▸ s.2) else none, rfl⟩

private theorem binaryBlockProj_value (M N : FinitePointed.{u}) (i : ULift.{u} Bool)
    (j : ordinary (binaryN M N i)) :
    (binaryBlockProj M N i).toFun (some (binaryEquiv M N ⟨i, j⟩)) = some j := by
  let α := binaryEquiv M N
  change (if h : (α.symm (α ⟨i, j⟩)).1 = i then some (h ▸ (α.symm (α ⟨i, j⟩)).2)
    else none) = some j
  rw [Equiv.symm_apply_apply]
  simp

private theorem binaryBlockDecomposition (M N : FinitePointed.{u}) :
    Decomposition (binaryBlockProj M N) := by
  let α := binaryEquiv M N
  have hα := binaryBlockProj_value M N
  refine ⟨fun i j ↦ ⟨some (α ⟨i, j⟩), hα i j, ?_⟩, α, fun s ↦ hα s.1 s.2⟩
  rintro (_ | k) hk
  · exact (Option.some_ne_none _ hk.symm).elim
  · change (if h : (α.symm k).1 = i then some (h ▸ (α.symm k).2) else none) = some j at hk
    rcases hs : α.symm k with ⟨i', j'⟩
    rw [hs] at hk
    split_ifs at hk with h
    change i' = i at h
    subst i'
    obtain rfl := Option.some.inj hk
    exact congrArg some ((α.apply_symm_apply k).symm.trans (congrArg α hs))

private def unaryFold (M : FinitePointed.{u}) : M ⟶ one.{u} :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

private theorem unaryFold_active (M : FinitePointed.{u}) :
    (unaryFold M).toFun ⁻¹' {none} = {none} := by
  ext (_ | _) <;> simp [unaryFold]

private theorem binaryBlock_active (M N : FinitePointed.{u}) :
    (binaryBlockMap M N).toFun ⁻¹' {none} = {none} := by
  ext (_ | _) <;> simp [binaryBlockMap]

private theorem binaryBlockProj_square (M N : FinitePointed.{u}) (i : ULift.{u} Bool) :
    binaryBlockProj M N i ≫ unaryFold (binaryN M N i) =
      binaryBlockMap M N ≫ ρ two (blockIndex i) := by
  have index_inj : Function.Injective (blockIndex : ULift.{u} Bool → ordinary two.{u}) := by
    rintro ⟨i⟩ ⟨j⟩ e
    cases i <;> cases j <;> first | rfl | simp [blockIndex] at e
  rw [← Category.comp_id (binaryBlockMap M N ≫ ρ two (blockIndex i))]
  refine HigherAlgebra.Operad.MonoidalEnvelope.active_square_to_one rfl _ _ _
    (unaryFold_active _) _ ?_
  rintro (_ | k)
  · simp [binaryBlockProj, binaryBlockMap]
  · change (if h : ((binaryEquiv M N).symm k).1 = i then
      some (h ▸ ((binaryEquiv M N).symm k).2) else none) = none ↔
      some (blockIndex ((binaryEquiv M N).symm k).1) ≠ some (blockIndex i)
    split_ifs with h
    · simp [h]
    · simp [index_inj.ne h]

private theorem exists_binaryBlockLifts {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {M N : FinitePointed.{u}} {x y : X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ (s : X _⦋0⦌) (e : ∀ i : ULift.{u} Bool, Edge s (if i.down then y else x)),
      p.app (op ⦋0⦌) s = ComposableArrows.mk₀ (binaryS M N) ∧
      (∀ i, IsCocartesianLift p (e i) (binaryBlockProj M N i)) ∧
      ∀ (z : ordinary M → X _⦋0⦌) (w : ordinary N → X _⦋0⦌)
          (a : ∀ i, Edge x (z i)) (b : ∀ i, Edge y (w i)),
        IsDirectSum p z x a → IsDirectSum p w y b → ∃ d, IsDirectSum p
          (N := binaryS M N) (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) s d := by
  let Y (i : ULift.{u} Bool) := if i.down then y else x
  have hY (i : ULift.{u} Bool) : p.app (op ⦋0⦌) (Y i) = ComposableArrows.mk₀ (binaryN M N i) := by
    rcases i with ⟨i⟩
    cases i
    · exact hx
    · exact hy
  obtain ⟨s, e, hs, he⟩ := (binaryBlockDecomposition M N).lift hp Y hY
  refine ⟨s, e, hs, he, fun z w a b ha hb ↦ ?_⟩
  let v (i : ULift.{u} Bool) : ordinary (binaryN M N i) → X _⦋0⦌ :=
    match i with
    | ⟨false⟩ => z
    | ⟨true⟩ => w
  let c (i : ULift.{u} Bool) : ∀ j, Edge (Y i) (v i j) :=
    match i with
    | ⟨false⟩ => a
    | ⟨true⟩ => b
  have hc (i : ULift.{u} Bool) : IsDirectSum p (v i) (Y i) (c i) := by
    rcases i with ⟨i⟩
    cases i
    · exact ha
    · exact hb
  have h := isDirectSum_of_blockLifts (binaryBlockDecomposition M N).1 (binaryEquiv M N)
    (fun i ↦ binaryBlockProj_value M N i.1 i.2) hs he hc
  have eq : (fun k : ordinary (binaryS M N) ↦
      v ((binaryEquiv M N).symm k).1 ((binaryEquiv M N).symm k).2) =
      fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down := by
    funext k
    rcases k with ⟨k⟩
    induction k using Fin.addCases
    case left i =>
      rw [Fin.append_left]
      have hi : (binaryEquiv M N).symm ⟨Fin.castAdd N.arity i⟩ =
          ⟨⟨false⟩, ⟨i⟩⟩ := (binaryEquiv M N).symm_apply_eq.mpr rfl
      rw [hi]
      rfl
    case right i =>
      rw [Fin.append_right]
      have hi : (binaryEquiv M N).symm ⟨Fin.natAdd M.arity i⟩ =
          ⟨⟨true⟩, ⟨i⟩⟩ := (binaryEquiv M N).symm_apply_eq.mpr rfl
      rw [hi]
      rfl
  exact Eq.mp (congrArg (fun f ↦ ∃ d, IsDirectSum p f s d) eq) h


open HigherToposTheory (IsCocartesianEdge isIso_homMk_iff_nonempty_invStruct)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (exists_coherentIso_of_isomorphic_vertices)

private theorem transportVertex_iso {X B : SSet.{u}} [X.Quasicategory] [B.Quasicategory]
    {q : X ⟶ B} [InnerFibration q] {s t : B _⦋0⦌} {g : Edge s t}
    {F : strictFiber q s ⟶ strictFiber q t} {H : strictFiber q s ⊗ Δ[1] ⟶ X}
    (h : IsEdgeTransport q g F H) (v : (strictFiber q s) _⦋0⦌)
    (w : (strictFiber q t) _⦋0⦌)
    (e : Edge ((pullback.fst q _).app (op ⦋0⦌) v) ((pullback.fst q _).app (op ⦋0⦌) w))
    (he : q.app (op ⦋1⦌) e.edge = g.edge)
    (hc : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) :
    Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk w) := by
  obtain ⟨a, _, ha, hac⟩ := h.exists_edge v
  obtain ⟨l, _, ⟨τ⟩, hl⟩ := exists_invStruct_of_isCocartesianEdge a e hac hc (ha.trans he.symm)
  have hlc := (isCocartesianEdge_iff_of_compStruct τ hac).2 hc
  have hl' := hl.trans (congrArg (B.σ 0) (strictFiber_over (F.app (op ⦋0⦌) v)))
  obtain ⟨b, hb⟩ := exists_strictFiber_edge l hl' hlc
  have : (strictFiber q t).Quasicategory := quasicategory_strictFiber t
  let : IsIso (HomotopyCategory.homMk b) := (isIso_homMk_iff_nonempty_invStruct _).2 hb
  exact ⟨asIso (HomotopyCategory.homMk b)⟩

private theorem exists_ordered_replacement {A C : SSet.{u}} [A.Quasicategory]
    (j : A ⟶ C) (G : A ⊗ A ⟶ A)
    (P : (A ⊗ A) _⦋0⦌ → C _⦋0⦌ → Prop)
    (h : ∀ k, ∃ (v : A _⦋0⦌), P k (j.app (op ⦋0⦌) v) ∧
        Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) k) ≅ HomotopyCategory.mk v)) :
    ∃ G' : A ⊗ A ⟶ A, AreHomotopic G G' ∧
      ∀ k, P k (j.app (op ⦋0⦌) (G'.app (op ⦋0⦌) k)) := by
  choose v hv hi using h
  obtain ⟨G', hG', hGv⟩ := HigherToposTheory.exists_areHomotopic_of_vertices G v hi
  exact ⟨G', hG', fun k ↦ (hGv k).symm ▸ hv k⟩

private theorem binaryMap_iso_at_vertices {A D : SSet.{u}} [A.Quasicategory] [D.Quasicategory]
    (G : A ⊗ A ⟶ D) {x x' y y' : A _⦋0⦌}
    (hx : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk x'))
    (hy : Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk y')) :
    Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) (x, y)) ≅
      HomotopyCategory.mk (G.app (op ⦋0⦌) (x', y'))) := by
  obtain ⟨j, hj₀, hj₁⟩ := exists_coherentIso_of_isomorphic_vertices hx.some
  obtain ⟨k, hk₀, hk₁⟩ := exists_coherentIso_of_isomorphic_vertices hy.some
  let w := lift j k ≫ G
  have hw₀ : w.app (op ⦋0⦌) coherentIso.x₀ = G.app (op ⦋0⦌) (x, y) := by
    change G.app (op ⦋0⦌) (j.app _ coherentIso.x₀, k.app _ coherentIso.x₀) = _
    rw [hj₀, hk₀]
  have hw₁ : w.app (op ⦋0⦌) coherentIso.x₁ = G.app (op ⦋0⦌) (x', y') := by
    change G.app (op ⦋0⦌) (j.app _ coherentIso.x₁, k.app _ coherentIso.x₁) = _
    rw [hj₁, hk₁]
  let e := coherentIso.hom.map w
  have : IsIso (HomotopyCategory.homMk e) :=
    (isIso_homMk_iff_nonempty_invStruct e).2 ⟨coherentIso.invStructHom.map w⟩
  rw [← hw₀, ← hw₁]
  exact ⟨asIso (HomotopyCategory.homMk e)⟩


private def envelopeVertex {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    (E : Env' p ≅ RelativeEnvelope.obj (𝟙 _) p)
    {x : C _⦋0⦌} (S : ActiveArrow.{u})
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ S.obj.left) :
    (RelativeEnvelope.obj (𝟙 _) p) _⦋0⦌ :=
  E.hom.app (op ⦋0⦌) (mkVertex p hx)

private theorem envelopeVertex_proj {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    (E : Env' p ≅ RelativeEnvelope.obj (𝟙 _) p)
    (he : E.hom ≫ RelativeEnvelope.proj (𝟙 _) p = q' p)
    {x : C _⦋0⦌} (S : ActiveArrow.{u})
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ S.obj.left) :
    (RelativeEnvelope.proj (𝟙 _) p).app (op ⦋0⦌) (envelopeVertex E S hx) =
      ComposableArrows.mk₀ S.obj.right :=
  (ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (mkVertex p hx)).trans (mkVertex_proj p hx)

private theorem envelopeVertex_source {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}}
    (E : Env' p ≅ RelativeEnvelope.obj (𝟙 _) p)
    (he : E.hom ≫ RelativeEnvelope.source (𝟙 _) p = π₁ p)
    {x : C _⦋0⦌} (S : ActiveArrow.{u})
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ S.obj.left) :
    (RelativeEnvelope.source (𝟙 _) p).app (op ⦋0⦌) (envelopeVertex E S hx) = x :=
  (ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (mkVertex p hx)).trans (mkVertex_fst p hx)

private theorem exists_relativeEnvelopeProjectionLift {C : SSet.{u}}
    {p : C ⟶ FinitePointed.nerve.{u}}
    (E : Env' p ≅ RelativeEnvelope.obj (𝟙 _) p)
    (hE : E.hom ≫ RelativeEnvelope.proj (𝟙 _) p = q' p)
    {x y : C _⦋0⦌} {S T : ActiveArrow.{u}}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ S.obj.left)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ T.obj.left)
    (φ : S ⟶ T) (e : Edge x y) (he : IsCocartesianLift p e φ.hom.left)
    (hφ : FinitePointed.IsInert φ.hom.left) :
    ∃ k : Edge (envelopeVertex E S hx) (envelopeVertex E T hy),
      IsCocartesianLift (RelativeEnvelope.proj (𝟙 _) p) k φ.hom.right := by
  obtain ⟨k, h₁, h₂⟩ := exists_envelopeProjectionLift hx hy φ e he hφ
  refine ⟨k.map E.hom, ?_, ?_⟩
  · change (RelativeEnvelope.proj (𝟙 _) p).app (op ⦋1⦌) (E.hom.app (op ⦋1⦌) k.edge) =
      ComposableArrows.mk₁ φ.hom.right
    have hk : (q' p).app (op ⦋1⦌) k.edge = ComposableArrows.mk₁ φ.hom.right := h₁
    exact (ConcreteCategory.congr_hom (congr_app hE (op ⦋1⦌)) k.edge).trans hk
  · have hE' : E.inv ≫ q' p = RelativeEnvelope.proj (𝟙 _) p := (Iso.inv_comp_eq E).2 hE.symm
    have sq : IsPullback E.inv (RelativeEnvelope.proj (𝟙 _) p) (q' p) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨hE'.trans (Category.comp_id _).symm⟩
    refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
    rw [SSet.yonedaEquiv_symm_comp]
    change IsCocartesianEdge (q' p)
      (SSet.yonedaEquiv.symm ((E.hom ≫ E.inv).app (op ⦋1⦌) k.edge))
    simpa only [Iso.hom_inv_id, NatTrans.id_app, ConcreteCategory.id_apply] using h₂

private abbrev envelopeFiber {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) :=
  nerveFiber (RelativeEnvelope.proj (𝟙 _) p) M

private theorem exists_binaryEnvelopeLifts {C : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    {M N : FinitePointed.{u}} {x y : C _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    let q := RelativeEnvelope.proj (𝟙 _) p
    let source (T : FinitePointed.{u}) (a : (envelopeFiber p T) _⦋0⦌) :=
      (nerveFiberι q T ≫ RelativeEnvelope.source (𝟙 _) p).app (op ⦋0⦌) a
    ∃ (v : (envelopeFiber p two) _⦋0⦌) (a b c : (envelopeFiber p one) _⦋0⦌),
      source one a = x ∧ source one b = y ∧
      (∃ d : Edge ((nerveFiberι q two).app (op ⦋0⦌) v) ((nerveFiberι q one).app (op ⦋0⦌) a),
        IsCocartesianLift q d (ρ two ⟨0⟩)) ∧
      (∃ d : Edge ((nerveFiberι q two).app (op ⦋0⦌) v) ((nerveFiberι q one).app (op ⦋0⦌) b),
        IsCocartesianLift q d (ρ two ⟨1⟩)) ∧
      (∃ d : Edge ((nerveFiberι q two).app (op ⦋0⦌) v) ((nerveFiberι q one).app (op ⦋0⦌) c),
        IsCocartesianLift q d fold) ∧
      ∀ (z : ordinary M → C _⦋0⦌) (w : ordinary N → C _⦋0⦌)
          (d : ∀ i, Edge x (z i)) (e : ∀ i, Edge y (w i)),
        IsDirectSum p z x d → IsDirectSum p w y e → ∃ f, IsDirectSum p
          (N := binaryS M N) (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down)
          (source one c) f := by
  intro q source
  obtain ⟨E, hsource, hproj⟩ := exists_envelopeIso_preserves_projections p
  obtain ⟨s, d, hs, hd, hsum⟩ := exists_binaryBlockLifts hp hx hy
  let S : ActiveArrow.{u} := ⟨Arrow.mk (binaryBlockMap M N), binaryBlock_active M N⟩
  let T (i : ULift.{u} Bool) : ActiveArrow.{u} :=
    ⟨Arrow.mk (unaryFold (binaryN M N i)), unaryFold_active _⟩
  have htarget (i : ULift.{u} Bool) :
      p.app (op ⦋0⦌) (if i.down then y else x) = ComposableArrows.mk₀ (T i).obj.left := by
    rcases i with ⟨i⟩
    cases i
    · exact hx
    · exact hy
  let U : ActiveArrow.{u} := ⟨Arrow.mk (unaryFold (binaryS M N)), unaryFold_active _⟩
  let φ (i : ULift.{u} Bool) : S ⟶ T i :=
    ObjectProperty.homMk (Arrow.homMk (binaryBlockProj M N i) (ρ two (blockIndex i))
      (binaryBlockProj_square M N i))
  have hfold : 𝟙 (binaryS M N) ≫ unaryFold (binaryS M N) = binaryBlockMap M N ≫ fold := by
    apply Pointed.Hom.ext
    funext k
    cases k <;> rfl
  let ψ : S ⟶ U := ObjectProperty.homMk (Arrow.homMk (𝟙 _) fold hfold)
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : IsIso (HomotopyCategory.homMk (Edge.id s)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hψ : IsCocartesianLift p (Edge.id s) ψ.hom.left :=
    ⟨EdgeOver.id hs, isCocartesianEdge_of_isIso_homMk p (Edge.id s)⟩
  obtain ⟨g, hg⟩ := exists_relativeEnvelopeProjectionLift E hproj (S := S) (T := U)
      hs hs ψ (Edge.id s) hψ (fun i ↦ ⟨some i, rfl, fun _ hi ↦ hi⟩)
  have projLift (i : ULift.{u} Bool) :
      ∃ e : Edge (envelopeVertex E S hs) (envelopeVertex E (T i) (htarget i)),
        IsCocartesianLift q e (ρ two (blockIndex i)) :=
    exists_relativeEnvelopeProjectionLift E hproj hs (htarget i) (φ i) (d i) (hd i)
      ((binaryBlockDecomposition M N).1 i)
  obtain ⟨v, hv⟩ := exists_nerveFiber_vertex (envelopeVertex_proj E hproj S hs)
  obtain ⟨a, ha⟩ := exists_nerveFiber_vertex (envelopeVertex_proj E hproj (T ⟨false⟩) (htarget ⟨false⟩))
  obtain ⟨b, hb⟩ := exists_nerveFiber_vertex (envelopeVertex_proj E hproj (T ⟨true⟩) (htarget ⟨true⟩))
  obtain ⟨c, hc⟩ := exists_nerveFiber_vertex (envelopeVertex_proj E hproj U hs)
  have ha' : source one a = x :=
    (congrArg ((RelativeEnvelope.source (𝟙 _) p).app (op ⦋0⦌)) ha).trans
      (envelopeVertex_source E hsource (T ⟨false⟩) (htarget ⟨false⟩))
  have hb' : source one b = y :=
    (congrArg ((RelativeEnvelope.source (𝟙 _) p).app (op ⦋0⦌)) hb).trans
      (envelopeVertex_source E hsource (T ⟨true⟩) (htarget ⟨true⟩))
  have hc' : source one c = s :=
    (congrArg ((RelativeEnvelope.source (𝟙 _) p).app (op ⦋0⦌)) hc).trans
      (envelopeVertex_source E hsource U hs)
  change (nerveFiberι q two).app (op ⦋0⦌) v = _ at hv
  change (nerveFiberι q one).app (op ⦋0⦌) a = _ at ha
  change (nerveFiberι q one).app (op ⦋0⦌) b = _ at hb
  change (nerveFiberι q one).app (op ⦋0⦌) c = _ at hc
  refine ⟨v, a, b, c, ha', hb', ?_, ?_, ?_, ?_⟩
  · rw [hv, ha]
    exact projLift ⟨false⟩
  · rw [hv, hb]
    exact projLift ⟨true⟩
  · rw [hv, hc]
    exact ⟨g, hg⟩
  · rw [hc']
    exact hsum


private theorem transportIso_of_lift {X : SSet.{u}} [X.Quasicategory]
    {q : X ⟶ FinitePointed.nerve.{u}} {M N : FinitePointed.{u}} {f : M ⟶ N}
    {F : nerveFiber q M ⟶ nerveFiber q N} (hF : IsFiberTransport q f F)
    {a : (nerveFiber q M) _⦋0⦌} {b : (nerveFiber q N) _⦋0⦌}
    (h : ∃ d : Edge ((nerveFiberι q M).app (op ⦋0⦌) a) ((nerveFiberι q N).app (op ⦋0⦌) b),
      IsCocartesianLift q d f) :
    Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk b) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨H, hH⟩ := isFiberTransport_iff.1 hF
  obtain ⟨d, h₁, h₂⟩ := h
  exact transportVertex_iso hH a b d h₁ h₂

private theorem exists_tensorVertex_of_ordered {C A : SSet.{u}} [C.Quasicategory] [A.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    [(RelativeEnvelope.obj (𝟙 _) p).Quasicategory]
    (ι : A ⟶ C) (e : envelopeFiber p one ≅ A)
    (he : e.hom ≫ ι = nerveFiberι (RelativeEnvelope.proj (𝟙 _) p) one ≫ RelativeEnvelope.source (𝟙 _) p)
    {G : A ⊗ A ⟶ A}
    (hG : IsTensorFunctor (RelativeEnvelope.proj (𝟙 _) p) (fun i ↦ nerve.edgeMk (ρ two i))
      (nerve.edgeMk fold) ((binaryFiberIso e).hom ≫ G ≫ e.inv))
    {M N : FinitePointed.{u}} {x y : A _⦋0⦌}
    (hx : p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N)
    (hinj : Function.Injective (fun a : A _⦋0⦌ ↦ ι.app (op ⦋0⦌) a)) :
    ∃ t : A _⦋0⦌,
      Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌) (x, y)) ≅ HomotopyCategory.mk t) ∧
      ∀ (z : ordinary M → C _⦋0⦌) (w : ordinary N → C _⦋0⦌)
          (d : ∀ i, Edge (ι.app (op ⦋0⦌) x) (z i)) (f : ∀ i, Edge (ι.app (op ⦋0⦌) y) (w i)),
        IsDirectSum p z _ d → IsDirectSum p w _ f →
          ∃ g, IsDirectSum p (N := binaryS M N)
            (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) (ι.app (op ⦋0⦌) t) g := by
  obtain ⟨F, L, hF, hL, hcomp⟩ := (tensorFunctor_iff e G).1 hG
  obtain ⟨v, a, b, c, ha, hb, hproj₀, hproj₁, hfold, hsum⟩ :=
    exists_binaryEnvelopeLifts hp hx hy
  have ha' : e.hom.app (op ⦋0⦌) a = x :=
    hinj ((ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) a).trans ha)
  have hb' : e.hom.app (op ⦋0⦌) b = y :=
    hinj ((ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) b).trans hb)
  obtain ⟨ja⟩ := transportIso_of_lift (hF ⟨0⟩) hproj₀
  obtain ⟨jb⟩ := transportIso_of_lift (hF ⟨1⟩) hproj₁
  obtain ⟨jc⟩ := transportIso_of_lift hL hfold
  have haIso : Nonempty (HomotopyCategory.mk ((F ⟨0⟩ ≫ e.hom).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk x) := by
    rw [← ha']
    exact ⟨(mapHomotopyCategory e.hom).mapIso ja⟩
  have hbIso : Nonempty (HomotopyCategory.mk ((F ⟨1⟩ ≫ e.hom).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk y) := by
    rw [← hb']
    exact ⟨(mapHomotopyCategory e.hom).mapIso jb⟩
  obtain ⟨j⟩ := binaryMap_iso_at_vertices G haIso hbIso
  obtain ⟨k⟩ := hcomp.iso_app_zero v
  refine ⟨e.hom.app (op ⦋0⦌) c, ⟨j.symm ≪≫ k ≪≫ (mapHomotopyCategory e.hom).mapIso jc⟩, ?_⟩
  have hc := ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) c
  change ι.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) c) =
    (nerveFiberι (RelativeEnvelope.proj (𝟙 _) p) one ≫ RelativeEnvelope.source (𝟙 _) p).app
      (op ⦋0⦌) c at hc
  rw [hc]
  exact hsum

private theorem exists_orderedTensor {C A : SSet.{u}} [C.Quasicategory] [A.Quasicategory]
    {p : C ⟶ FinitePointed.nerve.{u}} (hp : IsInfinityOperad p)
    [(RelativeEnvelope.obj (𝟙 _) p).Quasicategory]
    (ι : A ⟶ C) (e : envelopeFiber p one ≅ A)
    (he : e.hom ≫ ι = nerveFiberι (RelativeEnvelope.proj (𝟙 _) p) one ≫ RelativeEnvelope.source (𝟙 _) p)
    (hinj : Function.Injective (fun a : A _⦋0⦌ ↦ ι.app (op ⦋0⦌) a))
    (G₀ : A ⊗ A ⟶ A) :
    let q := RelativeEnvelope.proj (𝟙 _) p
    let isTensor (G : A ⊗ A ⟶ A) :=
      IsTensorFunctor q (fun i ↦ nerve.edgeMk (ρ two i)) (nerve.edgeMk fold)
        ((binaryFiberIso e).hom ≫ G ≫ e.inv)
    let ordered (x y : A _⦋0⦌) (t : C _⦋0⦌) :=
      ∀ (M N : FinitePointed.{u}),
        p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M →
        p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N →
        ∀ (z : ordinary M → C _⦋0⦌) (w : ordinary N → C _⦋0⦌)
            (d : ∀ i, Edge (ι.app (op ⦋0⦌) x) (z i)) (f : ∀ i, Edge (ι.app (op ⦋0⦌) y) (w i)),
          IsDirectSum p z _ d → IsDirectSum p w _ f →
            ∃ g, IsDirectSum p (N := binaryS M N)
              (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) t g
    isTensor G₀ → ∃ G, isTensor G ∧ ∀ x y, ordered x y (ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) (x, y))) := by
  intro q isTensor ordered hG₀
  have h (k : (A ⊗ A) _⦋0⦌) : ∃ t : A _⦋0⦌, ordered k.1 k.2 (ι.app (op ⦋0⦌) t) ∧
      Nonempty (HomotopyCategory.mk (G₀.app (op ⦋0⦌) k) ≅ HomotopyCategory.mk t) := by
    let x := k.1
    let y := k.2
    let M := (p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x)).obj 0
    let N := (p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) y)).obj 0
    have hx : p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M := ComposableArrows.ext₀ rfl
    have hy : p.app (op ⦋0⦌) (ι.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N := ComposableArrows.ext₀ rfl
    obtain ⟨t, ht, ht'⟩ := exists_tensorVertex_of_ordered hp ι e he hG₀ hx hy hinj
    refine ⟨t, ?_, ht⟩
    intro M' N' hx' hy'
    have hM : M = M' := congrArg (fun a ↦ a.obj 0) (hx.symm.trans hx')
    have hN : N = N' := congrArg (fun a ↦ a.obj 0) (hy.symm.trans hy')
    subst M'
    subst N'
    exact ht'
  obtain ⟨G, hG, hordered⟩ := exists_ordered_replacement ι G₀ (fun k t ↦ ordered k.1 k.2 t) h
  obtain ⟨F, L, hF, hL, hcomp⟩ := (tensorFunctor_iff e G₀).1 hG₀
  exact ⟨G, (tensorFunctor_iff e G).2 ⟨F, L, hF, hL, (hG.symm.comp_left _).trans hcomp⟩,
    fun x y ↦ hordered (x, y)⟩

end

/-- Higher Algebra, Remark 2.2.4.6. The induced binary tensor concatenates the
summands up to a permutation, and one choice realizes the ordered concatenation. -/
public theorem activeSymmetricMonoidalSum : HASpec.activeSymmetricMonoidalSum.{u} := by
  intro C _ p hp
  obtain ⟨hEnv, hq, hop⟩ := Operad.monoidalEnvelope_isSymmetricMonoidal p hp
  obtain ⟨hAct, _, _, e, he⟩ := symmetricEnvelopeFiber C p hp
  let := hEnv
  let := hAct
  have hop' : IsInfinityOperad (Operad.monoidalEnvelopeProj p ≫ 𝟙 _) := by
    rwa [Category.comp_id]
  obtain ⟨⟨G₀, hG₀⟩, huniq⟩ := exists_unique_binaryTensor hq hop' e
  obtain ⟨G₁, hG₁, hOrder⟩ := exists_orderedTensor hp _ e he Subtype.val_injective G₀ hG₀
  refine ⟨e, he, ⟨G₁, (tensorFunctor_iff e G₁).1 hG₁⟩, ?_, ?_,
    ⟨G₁, (tensorFunctor_iff e G₁).1 hG₁, fun M N x y hx hy ↦ hOrder x y M N hx hy⟩⟩
  · intro G G' hG hG'
    exact huniq G G' ((tensorFunctor_iff e G).2 hG) ((tensorFunctor_iff e G').2 hG')
  · intro G hG M N x y hx hy
    have hHom := huniq G G₁ ((tensorFunctor_iff e G).2 hG) hG₁
    exact tensor_object_formula_of_ordered hp.1 _ hHom M N x y hx hy (hOrder x y M N hx hy)


end HABook
