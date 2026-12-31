module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AdmitsColimitsIndexedBy AreHomotopic IsCocartesianEdge
  IsCocartesianFibration PreservesColimitsIndexedBy fullSubcategory
  functorsPreservingColimits nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsFullyFaithful)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.8.1.10 (pp. 710–711).

Let `K ⊆ K'` be small (`u`-small) sets of small (`u`-small) simplicial sets, `r : O⊗ ⟶ N(Fin∗)`
an ∞-operad, and `q : C⊗ ⟶ O⊗` a coCartesian fibration of ∞-operads whose `O`-monoidal structure is
compatible with `K`-indexed colimits (Definition 3.1.1.18 and Variant 3.1.1.19: each fiber `C_X`
admits `K`-indexed colimits, and for every multimorphism `f ∈ Mul_O({Xᵢ}, U)` the tensor product
functor `⊗_f : ∏ᵢ C_{Xᵢ} ⟶ C_U` preserves `K`-indexed colimits separately in each variable).
(As in Remark 4.8.1.9, requiring `Small.{u} K'` ensures the free cocompletions `P_K^{K'}(C_X)`
remain in the same universe `u`; instantiating `u ↦ u + 1` yields the large-category version of
Variant 4.8.1.11 for all collections of `u`-small simplicial sets.)

Then there exists a coCartesian fibration of ∞-operads `q' : D⊗ ⟶ O⊗` and an `O`-monoidal functor
`f : C⊗ ⟶ D⊗` such that:
1. the `O`-monoidal structure on `D⊗` is compatible with `K'`-indexed colimits;
2. for each `X ∈ O`, the underlying fiber functor `f_X : C_X ⟶ D_X` preserves `K`-indexed colimits;
3. for every ∞-category `E` admitting `K'`-indexed colimits and every `X ∈ O`, precomposition with
   `f_X` restricts to a categorical equivalence `Fun_{K'}(D_X, E) ⟶ Fun_K(C_X, E)`; in particular,
   `f_X` is fully faithful;
4. for every coCartesian fibration of ∞-operads `p_E : E⊗ ⟶ O⊗` compatible with `K'`-indexed
   colimits, precomposition with `f` restricts to a categorical equivalence from the full
   subcategory of `Alg_{D/O}(E)` spanned by algebra objects `A` whose fiber functors
   `A_X : D_X ⟶ E_X` preserve `K'`-indexed colimits to the full subcategory of `Alg_{C/O}(E)`
   spanned by algebra objects `B` whose fiber functors `B_X : C_X ⟶ E_X` preserve `K`-indexed
   colimits. -/
def operadCocompletionMonoidal : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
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
    let cond1 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let cond2 : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let cond3 : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    cond1 ∧ cond2 ∧ cond3
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let isMonoidal {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O)
      (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ isOperadMap (p ≫ r) (q ≫ r) F ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let fiberMap {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p)
      (T : S _⦋0⦌) : fiber p T ⟶ fiber q T :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, hF, pullback.condition])
  let isSum {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    r.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, r.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge r (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let preservesSeparately (𝒦 : ObjectProperty SSet.{u}) {N : FinitePointed.{u}}
      {Xs : ULift.{u} (Fin N.arity) → SSet.{u}} {Y : SSet.{u}}
      (G : (∏ᶜ Xs) ⟶ Y) : Prop :=
    ∀ (i₀ : ULift.{u} (Fin N.arity)) (x : ∀ i : ULift.{u} (Fin N.arity), i ≠ i₀ → (Xs i) _⦋0⦌),
      PreservesColimitsIndexedBy 𝒦
        (Pi.lift (fun i ↦ if h : i = i₀ then eqToHom (congrArg Xs h.symm)
          else SSet.const (x i h)) ≫ G)
  let compatibleWith {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (𝒦 : ObjectProperty SSet.{u}) : Prop :=
    (∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one → AdmitsColimitsIndexedBy 𝒦 (fiber p T)) ∧
    ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U), isSum r T' T g →
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
        ∀ G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U, isTensor p g f G →
          preservesSeparately 𝒦 G
  let AlgPreserving {X E O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (pX : X ⟶ O) (pE : E ⟶ O)
      (𝒦 : ObjectProperty SSet.{u}) :
      (overMappingSpace (Over.mk pX) (Over.mk pE)).Subcomplex :=
    fullSubcategory (overMappingSpace (Over.mk pX) (Over.mk pE)) fun A ↦
      let a := overMappingSpaceVertexEquiv (Over.mk pX) (Over.mk pE) (HomotopyCategory.objEquiv A)
      isOperadMap (pX ≫ r) (pE ≫ r) a.left ∧
        ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one →
          PreservesColimitsIndexedBy 𝒦 (fiberMap a.left a.w T)
  ∀ (𝒦 𝒦' : Set SSet.{u}), 𝒦 ⊆ 𝒦' → Small.{u} 𝒦' →
    ∀ (O C : SSet.{u}) [O.Quasicategory] [C.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O),
      isInfinityOperad O r → isOperadCocartesianFibration r q →
      compatibleWith r q (fun K ↦ K ∈ 𝒦) →
      ∃ (D : SSet.{u}) (_ : D.Quasicategory) (q' : D ⟶ O) (f : C ⟶ D) (hf : f ≫ q' = q),
        isOperadCocartesianFibration r q' ∧
        isMonoidal r q q' f ∧
        compatibleWith r q' (fun K ↦ K ∈ 𝒦') ∧
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one →
          PreservesColimitsIndexedBy (fun K ↦ K ∈ 𝒦) (fiberMap f hf X)) ∧
        (∀ X : O _⦋0⦌, r.app (op ⦋0⦌) X = one →
          IsFullyFaithful (fiberMap f hf X) ∧
          ∀ (E : SSet.{u}) [E.Quasicategory], AdmitsColimitsIndexedBy (fun K ↦ K ∈ 𝒦') E →
            ∃ R : (functorsPreservingColimits (fun K ↦ K ∈ 𝒦') (fiber q' X) E : SSet.{u}) ⟶
                (functorsPreservingColimits (fun K ↦ K ∈ 𝒦) (fiber q X) E : SSet.{u}),
              R ≫ (functorsPreservingColimits (fun K ↦ K ∈ 𝒦) (fiber q X) E).ι =
                (functorsPreservingColimits (fun K ↦ K ∈ 𝒦') (fiber q' X) E).ι ≫
                  (pre (fiberMap f hf X)).app E ∧
              categoricalEquivalences R) ∧
        ∀ (E : SSet.{u}) [E.Quasicategory] (pE : E ⟶ O),
          isOperadCocartesianFibration r pE → compatibleWith r pE (fun K ↦ K ∈ 𝒦') →
          ∃ R : (AlgPreserving r q' pE (fun K ↦ K ∈ 𝒦') : SSet.{u}) ⟶
              (AlgPreserving r q pE (fun K ↦ K ∈ 𝒦) : SSet.{u}),
            R ≫ (AlgPreserving r q pE (fun K ↦ K ∈ 𝒦)).ι ≫ pullback.fst _ _ =
              (AlgPreserving r q' pE (fun K ↦ K ∈ 𝒦')).ι ≫ pullback.fst _ _ ≫ (pre f).app E ∧
            categoricalEquivalences R

end HASpec
