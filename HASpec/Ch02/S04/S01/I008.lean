module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialJoin

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdmitsFiniteProducts AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsProductDiagram PreservesFiniteProductDiagrams fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv simplicialLeftConeFunctor)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  simplicialJoin simplicialJoinInl simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 2.4.1.8 (p. 286). Let `p : X ⟶ N(Fin∗)` be a Cartesian symmetric
monoidal ∞-category whose underlying ∞-category `C = X_{⟨1⟩}` admits finite products, and let `D`
be an ∞-category which admits finite products.

Let `Dcart` (`D×`) with projection `q : Dcart ⟶ N(Fin∗)` and Cartesian structure `π : Dcart ⟶ D`
be Construction 2.4.1.4 and Proposition 2.4.1.5, and let `Sym = Fun⊗(X, D×)` be the ∞-category of
symmetric monoidal functors from `X` to `D×`. Let `θ : Fun⊗(X, D×) ⟶ Fun(C, D)` be the restriction
functor obtained by composing with `π : D× ⟶ D` and restricting along `jC : C ⟶ X`. Then:
1. `θ` is fully faithful (`SimplicialMap.IsFullyFaithful θ`).
2. The essential image of `θ` consists of the functors `G : C ⟶ D` which preserve finite products
   (`PreservesFiniteProductDiagrams G`).
3. Taking `D = C` with Cartesian symmetric monoidal model `Ccart` (`C×`, projection `qC`, structure
   map `πC : C× ⟶ C`), there exists a symmetric monoidal equivalence `F : X ⟶ Ccart` whose
   restriction `jC ≫ F ≫ πC : C ⟶ C` to `C` is homotopic to `𝟙 C`. -/
def cartesianSymmetricMonoidalFunctors : Prop :=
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
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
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
  let Γ := Σ X : FinitePointed.{u}, Set (ULift.{u} (Fin X.arity))
  letI : SmallCategory Γ :=
    { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // ∀ x y, f.toFun (some x) = some y → y ∈ B.2 → x ∈ A.2}
      id := fun A ↦ ⟨𝟙 A.1, fun _ _ h hy ↦ (Option.some.inj h).symm ▸ hy⟩
      comp := fun f g ↦ ⟨f.1 ≫ g.1, by
        intro x z h hz
        change g.1.toFun (f.1.toFun (some x)) = some z at h
        cases he : f.1.toFun (some x) with
        | none =>
          rw [he, show g.1.toFun none = none from g.1.map_point] at h
          contradiction
        | some y =>
          rw [he] at h
          exact f.2 x y he (g.2 y z h hz)⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let pΓ : Γ ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }
  let s : FinitePointed.{u} ⥤ Γ :=
    { obj := fun X ↦ ⟨X, Set.univ⟩
      map := fun f ↦ ⟨f, fun _ _ _ _ ↦ trivial⟩ }
  have hs : nerveMap s ≫ nerveMap pΓ = 𝟙 FinitePointed.nerve.{u} := by
    ext d x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      change (x.map _) = 𝟙 _ ≫ x.map _ ≫ 𝟙 _
      simp)
  let IsCartesianTilde (D : SSet.{u}) (Dtilde : SSet.{u})
      (qTilde : Dtilde ⟶ FinitePointed.nerve.{u})
      (ev : pullback qTilde (nerveMap pΓ) ⟶ D) : Prop :=
    ∀ (K : SSet.{u}) (k : K ⟶ FinitePointed.nerve.{u}),
      Function.Bijective fun f : {f : K ⟶ Dtilde // f ≫ qTilde = k} ↦
        pullback.lift (pullback.fst k (nerveMap pΓ) ≫ f.1) (pullback.snd k (nerveMap pΓ))
          (by rw [Category.assoc, f.2, pullback.condition]) ≫ ev
  let cartSubcomplex {D Dtilde : SSet.{u}} (qTilde : Dtilde ⟶ FinitePointed.nerve.{u})
      (ev : pullback qTilde (nerveMap pΓ) ⟶ D) : Dtilde.Subcomplex :=
    fullSubcategory Dtilde fun v ↦
      let v₀ : Dtilde _⦋0⦌ := HomotopyCategory.objEquiv v
      let N : FinitePointed.{u} := (qTilde.app (op ⦋0⦌) v₀).obj 0
      ∀ S : Set (ULift.{u} (Fin N.arity)),
        let objV : (Δ[0] : SSet.{u}) ⟶ pullback qTilde (nerveMap pΓ) :=
          pullback.lift (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ Dtilde)
            (SSet.const (ComposableArrows.mk₀ (⟨N, S⟩ : Γ)) : (Δ[0] : SSet.{u}) ⟶ nerve Γ)
            (by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
                show SSet.yonedaEquiv
                  (SSet.const (ComposableArrows.mk₀ (⟨N, S⟩ : Γ)) :
                    (Δ[0] : SSet.{u}) ⟶ nerve Γ) =
                  ComposableArrows.mk₀ (⟨N, S⟩ : Γ) from SSet.yonedaEquiv_const _]
              exact ComposableArrows.ext₀ rfl)
        let legEdge (j : S) : (Δ[1] : SSet.{u}) ⟶ pullback qTilde (nerveMap pΓ) :=
          let m : (⟨N, S⟩ : Γ) ⟶ ⟨N, {j.1}⟩ :=
            ⟨𝟙 N, fun x y hx hy ↦ by
              have hxy : x = y := Option.some.inj hx
              rw [hxy, Set.mem_singleton_iff.1 hy]
              exact j.2⟩
          pullback.lift (SSet.const v₀ : (Δ[1] : SSet.{u}) ⟶ Dtilde) (nerveEdge m)
            (by
              apply SSet.yonedaEquiv.injective
              rw [SSet.const_comp, SSet.yonedaEquiv_comp,
                show SSet.yonedaEquiv (nerveEdge m) = ComposableArrows.mk₁ m from
                  Equiv.apply_symm_apply _ _]
              exact ComposableArrows.ext₁ rfl rfl (by
                change (qTilde.app (op ⦋0⦌) v₀).map (𝟙 0) = 𝟙 N ≫ pΓ.map m ≫ 𝟙 N
                rw [(qTilde.app (op ⦋0⦌) v₀).map_id 0, Category.id_comp, Category.comp_id]))
        isProductCone (ev.app (op ⦋0⦌) (SSet.yonedaEquiv objV)) (fun j : S ↦ legEdge j ≫ ev)
  let cartPi {D Dtilde : SSet.{u}} (qTilde : Dtilde ⟶ FinitePointed.nerve.{u})
      (ev : pullback qTilde (nerveMap pΓ) ⟶ D) :
      (cartSubcomplex qTilde ev : SSet.{u}) ⟶ D :=
    (cartSubcomplex qTilde ev).ι ≫
      pullback.lift (𝟙 Dtilde) (qTilde ≫ nerveMap s)
        (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id]) ≫ ev
  ∀ (X D : SSet.{u}) [X.Quasicategory] [D.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    let C : SSet.{u} := fiber p (FinitePointed.obj 1)
    let jC : C ⟶ X := pullback.fst _ _
    isCartesianSymmetricMonoidal X p → AdmitsFiniteProducts C → AdmitsFiniteProducts D →
      (∀ (Dtilde : SSet.{u}) (qTilde : Dtilde ⟶ FinitePointed.nerve.{u})
        (ev : pullback qTilde (nerveMap pΓ) ⟶ D), IsCartesianTilde D Dtilde qTilde ev →
        let Dcart := cartSubcomplex qTilde ev
        let q : (Dcart : SSet.{u}) ⟶ FinitePointed.nerve.{u} := Dcart.ι ≫ qTilde
        let π : (Dcart : SSet.{u}) ⟶ D := cartPi qTilde ev
        let FunOver : SSet.{u} := overMappingSpace (Over.mk p) (Over.mk q)
        let mapOver (F : FunOver _⦋0⦌) : X ⟶ (Dcart : SSet.{u}) :=
          (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) F).left
        let Sym : FunOver.Subcomplex :=
          fullSubcategory FunOver fun F ↦
            isOperadMap p q (mapOver (HomotopyCategory.objEquiv F)) ∧
            preserves p q (mapOver (HomotopyCategory.objEquiv F))
        let θ : (Sym : SSet.{u}) ⟶ (ihom C).obj D :=
          Sym.ι ≫ pullback.fst _ _ ≫ (ihom X).map π ≫ (pre jC).app D
        HigherToposTheory.SimplicialMap.IsFullyFaithful θ ∧
        ∀ G : C ⟶ D,
          (SSet.mapHomotopyCategory θ).essImage
            (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C D G)) ↔
          PreservesFiniteProductDiagrams G) ∧
      ∀ (Ctilde : SSet.{u}) (qTildeC : Ctilde ⟶ FinitePointed.nerve.{u})
        (evC : pullback qTildeC (nerveMap pΓ) ⟶ C), IsCartesianTilde C Ctilde qTildeC evC →
        let Ccart := cartSubcomplex qTildeC evC
        let qC : (Ccart : SSet.{u}) ⟶ FinitePointed.nerve.{u} := Ccart.ι ≫ qTildeC
        let πC : (Ccart : SSet.{u}) ⟶ C := cartPi qTildeC evC
        ∃ F : X ⟶ (Ccart : SSet.{u}),
          isOperadMap p qC F ∧ preserves p qC F ∧
          categoricalEquivalences F ∧ AreHomotopic (jC ≫ F ≫ πC) (𝟙 C)

end HASpec
