module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge evalAtVertex fullSubcategory nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.4.6 (p. 212). Let `p : C ⟶ N(Fin∗)` be an ∞-operad, and let
`q : Env ⟶ N(Fin∗)` be the canonical symmetric monoidal structure on the ∞-category `Cact` of
active morphisms of `C` (Corollary 2.2.4.5), identified with the fiber of `q` over `⟨1⟩` via the
unique isomorphism `e : fiber ⟨1⟩ ≅ Cact` over `C` (Remark 2.2.4.3).

A binary tensor product functor `G : Cact ⊗ Cact ⟶ Cact` induced by `q` (written `⊕` in the source)
is specified by `isOplus e G`, following Remark 2.1.2.16: there exist `q`-coCartesian fiber
transports `F 0, F 1 : fiber ⟨2⟩ ⟶ fiber ⟨1⟩` along `ρ⁰, ρ¹ : ⟨2⟩ ⟶ ⟨1⟩` and `L : fiber ⟨2⟩ ⟶
fiber ⟨1⟩` along the active map `β : ⟨2⟩ ⟶ ⟨1⟩` such that `⟨F 0 ≫ e.hom, F 1 ≫ e.hom⟩ ≫ G` is
homotopic (`AreHomotopic`) to `L ≫ e.hom`.

The statement asserts four claims:
* Such a functor `G` exists, and any two choices of `G` are homotopic (`AreHomotopic`).
* For every choice of `G`, if `x` lies over `⟨m⟩` and `y` lies over `⟨n⟩`, then `G(x, y)` lies
  strictly over `⟨m + n⟩` (since `Fin∗` is skeletal) and there exists a permutation `σ` of
  `Fin (m + n)` such that for every sequence `z₁, …, zₘ` classified by `x` and every sequence
  `w₁, …, wₙ` classified by `y`, `G(x, y)` classifies the permuted concatenation of `z` and `w`
  (as a direct sum `isSum` in the sense of Remark 2.1.1.15). The permutation accounts for the fact
  that `G` is only fixed up to equivalence in `Cact`, and equivalences in `Cact` may cover
  arbitrary permutations of `⟨m + n⟩`.
* Moreover, there exists a choice of `G` satisfying `isOplus e G` for which `G(x, y)` classifies
  the unpermuted concatenation `Fin.append z w` for all `x`, `y`, and all choices of their
  sequences `z` and `w`.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Active edges are written out as in
Definition 2.1.2.3. Fibers are strict pullbacks. -/
def activeSymmetricMonoidalSum : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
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
  let activeEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ active f
  let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let Act : ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
    fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}) fun α ↦
      activeEdge (𝟙 FinitePointed.nerve.{u})
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
          (HomotopyCategory.objEquiv α))
  ∀ (C : SSet.{u}) [C.Quasicategory] (p : C ⟶ FinitePointed.nerve.{u}), isInfinityOperad C p →
    let Env : SSet.{u} := pullback p (Act.ι ≫ evalAtVertex (vertex 0) FinitePointed.nerve.{u})
    let q : Env ⟶ FinitePointed.nerve.{u} :=
      pullback.snd _ _ ≫ Act.ι ≫ evalAtVertex (vertex 1) FinitePointed.nerve.{u}
    let Cact : C.Subcomplex :=
      { obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop,
          activeEdge p (SSet.yonedaEquiv.symm (C.map e.op s))}
        map f s hs e := by
          have h := hs (e ≫ f.unop)
          rwa [op_comp, Functor.map_comp_apply] at h }
    let fiber (M : FinitePointed.{u}) : SSet.{u} :=
      pullback q (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let induced {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fiber M ⟶ fiber N) : Prop :=
      ∃ H : fiber M ⊗ Δ[1] ⟶ Env,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
        H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ c : (fiber M) _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)
    let one : FinitePointed.{u} := FinitePointed.obj 1
    let two : FinitePointed.{u} := FinitePointed.obj 2
    let isSum {N : FinitePointed.{u}} (z : ULift.{u} (Fin N.arity) → C _⦋0⦌) (s : C _⦋0⦌)
        (e : ∀ i, Edge s (z i)) : Prop :=
      p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N ∧
        ∀ i, p.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
          IsCocartesianEdge p (SSet.yonedaEquiv.symm (e i).edge)
    ∃ e : fiber one ≅ (Cact : SSet.{u}),
      e.hom ≫ Cact.ι = pullback.fst _ _ ≫ pullback.fst _ _ ∧
      let isOplus (G : (Cact : SSet.{u}) ⊗ (Cact : SSet.{u}) ⟶ (Cact : SSet.{u})) : Prop :=
        ∃ (F : ULift.{u} (Fin 2) → (fiber two ⟶ fiber one)) (L : fiber two ⟶ fiber one),
          (∀ i, induced (ρ two i) (F i)) ∧ induced (β two) L ∧
            AreHomotopic (lift (F ⟨0⟩ ≫ e.hom) (F ⟨1⟩ ≫ e.hom) ≫ G) (L ≫ e.hom)
      (∃ G, isOplus G) ∧
      (∀ G G', isOplus G → isOplus G' → AreHomotopic G G') ∧
      (∀ G, isOplus G →
        ∀ (M N : FinitePointed.{u}) (x y : (Cact : SSet.{u}) _⦋0⦌),
          p.app (op ⦋0⦌) (Cact.ι.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M →
          p.app (op ⦋0⦌) (Cact.ι.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N →
            let s : C _⦋0⦌ := Cact.ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) (x, y))
            p.app (op ⦋0⦌) s = ComposableArrows.mk₀ (FinitePointed.obj (M.arity + N.arity)) ∧
            ∃ σ : Equiv.Perm (ULift.{u} (Fin (M.arity + N.arity))),
              ∀ (z : ULift.{u} (Fin M.arity) → C _⦋0⦌) (w : ULift.{u} (Fin N.arity) → C _⦋0⦌)
                (a : ∀ i, Edge (Cact.ι.app (op ⦋0⦌) x) (z i))
                (b : ∀ j, Edge (Cact.ι.app (op ⦋0⦌) y) (w j)),
                isSum z (Cact.ι.app (op ⦋0⦌) x) a → isSum w (Cact.ι.app (op ⦋0⦌) y) b →
                  ∃ d, isSum (N := FinitePointed.obj (M.arity + N.arity))
                    (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) (σ k).down) s d) ∧
      ∃ G, isOplus G ∧
        ∀ (M N : FinitePointed.{u}) (x y : (Cact : SSet.{u}) _⦋0⦌),
          p.app (op ⦋0⦌) (Cact.ι.app (op ⦋0⦌) x) = ComposableArrows.mk₀ M →
          p.app (op ⦋0⦌) (Cact.ι.app (op ⦋0⦌) y) = ComposableArrows.mk₀ N →
            let s : C _⦋0⦌ := Cact.ι.app (op ⦋0⦌) (G.app (op ⦋0⦌) (x, y))
            ∀ (z : ULift.{u} (Fin M.arity) → C _⦋0⦌) (w : ULift.{u} (Fin N.arity) → C _⦋0⦌)
              (a : ∀ i, Edge (Cact.ι.app (op ⦋0⦌) x) (z i))
              (b : ∀ j, Edge (Cact.ι.app (op ⦋0⦌) y) (w j)),
              isSum z (Cact.ι.app (op ⦋0⦌) x) a → isSum w (Cact.ι.app (op ⦋0⦌) y) b →
                ∃ d, isSum (N := FinitePointed.obj (M.arity + N.arity))
                  (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) s d

end HASpec
