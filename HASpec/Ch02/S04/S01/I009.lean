module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdmitsFiniteProducts IsCocartesianEdge IsCocartesianFibration
  IsProductDiagram MarkedSSet MarkedSSetOver PreservesFiniteProductDiagrams SmallQuasicategory
  SmallSimplicialCategory catInfinity catInfinitySimplicial coherentNerveEdgeEquiv
  coherentNerveVertexEquiv nerveEdge simplicialEnrichmentULift simplicialLeftConeFunctor
  simplicialNerveFunctor simplicialULiftExpComparison)
open HigherToposTheory.MarkedSSet (flatMapOver ihomSubcomplex sharpMapOver sharpMapOverComp
  sharpMapOverId)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  simplicialJoin simplicialJoinInl simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.4.1.9 (p. 286). Let `Op` be the ∞-category of small ∞-operads
(Definition 2.1.4.1, written as in Remark 2.1.4.12) and let `catInfinity` be the ∞-category of
small ∞-categories (HTT Definition 3.0.0.1).

Let `CatSymCart ⊆ Op` be the subcategory `Cat_∞^{⊗,×}` spanned by the Cartesian symmetric monoidal
∞-categories (Definition 2.4.0.1) and symmetric monoidal functors (Variant 2.1.4.13). Let
`CatCart ⊆ catInfinity` be the subcategory `Cat_∞^{Cart}` spanned by the small ∞-categories that
admit finite products (`AdmitsFiniteProducts`) and the functors that preserve finite products
(`PreservesFiniteProductDiagrams`).

The forgetful functor `g : Op ⟶ catInfinity` takes each ∞-operad to its underlying ∞-category
(its fiber over `⟨1⟩`) and restricts maps of ∞-operads to their underlying functors. The
corollary asserts that such a forgetful functor `g` exists and that for every such `g`, its
restriction `θ : CatSymCart ⟶ CatCart` is an equivalence of ∞-categories. -/
def cartesianSymmetricMonoidalEquivalence : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X p
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let discreteVertex {J : Type u} (j : J) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete J) :=
    SSet.const (ComposableArrows.mk₀ (Discrete.mk j))
  let discreteConeLeg {J : Type u} (j : J) :
      (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (discreteVertex j)
  let isProductCone {D : SSet.{u}} {J : Type u} (x : D _⦋0⦌)
      (e : J → ((Δ[1] : SSet.{u}) ⟶ D)) : Prop :=
    ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) ⟶ D,
      simplicialJoinInl _ _ ≫ g = SSet.const x ∧
      (∀ j : J, discreteConeLeg j ≫ g = e j) ∧
      IsProductDiagram g
  let fiber {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (M : FinitePointed.{u}) : SSet.{u} :=
    pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
  let isCartesianSymmetricMonoidal (X : SSet.{u}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let C : SSet.{u} := fiber p (FinitePointed.obj 1)
    let transport {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ a : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ H)
    let choice (N : FinitePointed.{u}) {A : SSet.{u}} (x : ULift.{u} (Fin N.arity) → (A ⟶ C))
        (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X)) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
      (∀ i, transport (ρ N i) (K i) ∧ ι₀ ≫ K i = ι₀ ≫ H ∧ ι₁ ≫ K i = x i ≫ pullback.fst _ _) ∧
        transport (β N) H
    isSymmetricMonoidal X p ∧
    ∀ (e : (Δ[0] : SSet.{u}) ⟶ C) (T : C ⊗ C ⟶ C) K₀ H₀ K H,
      choice (FinitePointed.obj 0) (fun i ↦ i.down.elim0) K₀ H₀ → ι₁ ≫ H₀ = e ≫ pullback.fst _ _ →
      choice (FinitePointed.obj 2) (fun i ↦ ![fst C C, snd C C] i.down) K H →
      ι₁ ≫ H = T ≫ pullback.fst _ _ →
        IsFinal C (SSet.yonedaEquiv e) ∧
        ∀ (c d : C _⦋0⦌) (t_c t_d : (Δ[1] : SSet.{u}) ⟶ C),
          stdSimplex.δ 1 ≫ t_c = SSet.const c → stdSimplex.δ 0 ≫ t_c = e →
          stdSimplex.δ 1 ≫ t_d = SSet.const d → stdSimplex.δ 0 ≫ t_d = e →
            isProductCone (T.app (op ⦋0⦌) (c, d)) fun i : ULift.{u} (Fin 2) ↦
              if i.down = 0 then lift (SSet.const c) t_d ≫ T else lift t_c (SSet.const d) ≫ T
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let POp := isPreoperad.FullSubcategory
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : POp :=
    ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p, by
      rintro _ (h | ⟨x, rfl⟩)
      · exact h.1
      · exact ⟨(p.app _ x).obj 0, (p.app _ x).obj 0, 𝟙 _, (SSet.const_comp x p).trans
          ((Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
            (((p.app _ x).map_id 0).trans (Category.comp_id _).symm))),
          fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
  let Operads : Type (u + 1) :=
    {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isInfinityOperad P.1 P.2}
  letI (P : Operads) : P.1.1.Quasicategory := P.2.choose
  let nat (P : Operads) : POp := natural P.1.1 P.1.2
  letI : EnrichedCategory SSet.{u} Operads :=
    { Hom := fun P Q ↦ sharpMapOver (nat P).obj (nat Q).obj
      id := fun P ↦ sharpMapOverId (nat P).obj
      comp := fun P Q R ↦ sharpMapOverComp (nat P).obj (nat Q).obj (nat R).obj
      id_comp := fun P Q ↦ e_id_comp SSet.{u} (nat P).obj (nat Q).obj
      comp_id := fun P Q ↦ e_comp_id SSet.{u} (nat P).obj (nat Q).obj
      assoc := fun P Q R S ↦ e_assoc SSet.{u} (nat P).obj (nat Q).obj (nat R).obj (nat S).obj }
  let OpΔ : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} Operads
  let Op : SSet.{u + 1} := simplicialNerveFunctor.obj OpΔ
  let L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}
  let inc (P Q : Operads) : (P ⟶[SSet.{u}] Q) ⟶ (ihom P.1.1).obj Q.1.1 :=
    (sharpMapOver (nat P).obj (nat Q).obj).ι ≫ (flatMapOver (nat P).obj (nat Q).obj).ι ≫
      (ihomSubcomplex (nat P).obj.left (nat Q).obj.left).ι
  let U (P : Operads) : SSet.{u} := fiber P.1.2 (FinitePointed.obj 1)
  let j (P : Operads) : U P ⟶ P.1.1 := pullback.fst _ _
  let subcategory {C : SSet.{u + 1}} (Ob : C _⦋0⦌ → Prop) (Mor : C _⦋1⦌ → Prop) : C.Subcomplex :=
    { obj d := {s | (∀ v : ⦋0⦌ ⟶ d.unop, Ob (C.map v.op s)) ∧
        ∀ e : ⦋1⦌ ⟶ d.unop, Mor (C.map e.op s)}
      map f s hs := ⟨fun v ↦ by simpa using hs.1 (v ≫ f.unop),
        fun e ↦ by simpa using hs.2 (e ≫ f.unop)⟩ }
  let CatSymCart : Op.Subcomplex :=
    subcategory
      (fun x ↦ let P : Operads := coherentNerveVertexEquiv OpΔ x;
        haveI : P.1.1.Quasicategory := P.2.choose
        isCartesianSymmetricMonoidal P.1.1 P.1.2)
      (fun s ↦
        let f : (Δ[1] : SSet.{u + 1}) ⟶ Op := SSet.yonedaEquiv.symm s
        let P : OpΔ := coherentNerveVertexEquiv OpΔ
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ f))
        let Q : OpΔ := coherentNerveVertexEquiv OpΔ
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ f))
        let v : (P ⟶[SSet.{u + 1}] Q) _⦋0⦌ := coherentNerveEdgeEquiv P Q ⟨f, rfl, rfl⟩
        let F : P.1.1 ⟶ Q.1.1 :=
          (SSet.functionSpaceVertexEquiv P.1.1 Q.1.1).symm ((inc P Q).app (op ⦋0⦌) v.down)
        preserves P.1.2 Q.1.2 F)
  let CatCart : (catInfinity.{u}).Subcomplex :=
    subcategory
      (fun x ↦ AdmitsFiniteProducts (catInfinity.vertexEquiv x).1)
      (fun s ↦
        let f : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := SSet.yonedaEquiv.symm s
        let C : SmallQuasicategory.{u} := catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ f))
        let D : SmallQuasicategory.{u} := catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ f))
        PreservesFiniteProductDiagrams (catInfinity.edgeEquiv C D ⟨f, rfl, rfl⟩))
  let IsForgetful (q : ∀ P : Operads, (U P).Quasicategory)
      (k : ∀ P Q : OpΔ, (P ⟶[SSet.{u + 1}] Q) ⟶
        ((⟨U P, q P⟩ : SmallQuasicategory.{u}) ⟶[SSet.{u + 1}] ⟨U Q, q Q⟩)) : Prop :=
    (∀ P, eId SSet.{u + 1} P ≫ k P P = eId SSet.{u + 1} _) ∧
    (∀ P Q R, eComp SSet.{u + 1} P Q R ≫ k P R = (k P Q ⊗ₘ k Q R) ≫ eComp SSet.{u + 1} _ _ _) ∧
    ∀ P Q : Operads, k P Q ≫ catInfinity.homInclusion ⟨U P, q P⟩ ⟨U Q, q Q⟩ ≫
        (ihom (L.obj (U P))).map (L.map (j Q)) =
      L.map (inc P Q) ≫ simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
        (pre (L.map (j P))).app (L.obj Q.1.1)
  (∃ q k, IsForgetful q k) ∧
  ∀ q k (h : IsForgetful q k),
    let g : Op ⟶ catInfinity.{u} :=
      simplicialNerveFunctor.map (⟨fun P ↦ ⟨U P, q P⟩, k, h.1, h.2.1⟩ : OpΔ ⟶ catInfinitySimplicial.{u})
    ∃ θ : (CatSymCart : SSet.{u + 1}) ⟶ (CatCart : SSet.{u + 1}),
      θ ≫ CatCart.ι = CatSymCart.ι ≫ g ∧ categoricalEquivalences θ

end HASpec
