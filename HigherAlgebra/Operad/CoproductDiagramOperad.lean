module

public import HigherAlgebra.Operad.CoproductDiagramEdges
import HigherAlgebra.Quasicategory.DiscreteConeSimplices
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.Product
public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimit
public import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherAlgebra.SimplicialSet.JoinSimplices
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# The ∞-operad of coproduct diagrams

Let `C` be a quasicategory. We show that the family of coproduct diagrams with values in `C` is an
∞-operad (`isInfinityOperad_family`). A vertex of the family over a pointed set `N` is a family of
vertices of `C` indexed by the ordinary elements of `N`, and the maps `ρ N i` have coCartesian lifts
with constant components. The main point is that the cone formed by these lifts is a limit relative
to `N(Fin⁎)`.

This condition is a lifting problem for the inclusion of `∂Δ[n] ⋆ K ∪ Δ[n] ⋆ D` into `Δ[n] ⋆ K`,
where `D` is the discrete set of ordinary elements of `N` and `K` is the left cone over `D`. A
section over a simplex that does not belong to the smaller object extends to exactly one section
over `Δ[n] ⋆ Δ[1]` for one leg `Δ[1] ⟶ K` of the cone. Hence it is enough to extend maps from
`∂Δ[n] ⋆ Δ[1] ∪ Δ[n] ⋆ {1}` to `Δ[n] ⋆ Δ[1]` with values in `C`. This is possible because the leg
goes to an equivalence of `C`.

An object over `N(Fin⁎)` that represents the same functor as the family is isomorphic to it
(`exists_iso_family`), hence it is an ∞-operad as well (`exists_isInfinityOperad_of_classify`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConePoint simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInr simplicialJoinInl_naturality simplicialJoinInr_naturality
  JoinLiftingProblem)
open HigherToposTheory.NerveSimplices (point edge)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra

open HigherAlgebra.Quasicategory

namespace Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert ρ)
open FinitePointed.ChosenInput

variable {C : SSet.{u}} {N : FinitePointed.{u}} {n : ℕ}

/-- The ordinary elements of a finite pointed set. -/
private abbrev Input (N : FinitePointed.{u}) := ULift.{u} (Fin N.arity)

private noncomputable abbrev cell (n : ℕ) (i : Input N) :
    simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶
      simplicialJoin (Δ[n] : SSet.{u}) (simplicialLeftCone (nerve (Discrete (Input N)))) :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteConeLeg i)

private theorem map_comp_map {X X' X'' Y Y' Y'' Z : SSet.{u}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (h : simplicialJoin X'' Y'' ⟶ Z) :
    simplicialJoinBifunctor.map (f ×ₘ g) ≫ simplicialJoinBifunctor.map (f' ×ₘ g') ≫ h =
      simplicialJoinBifunctor.map ((f ≫ f') ×ₘ (g ≫ g')) ≫ h := by
  rw [← Functor.map_comp_assoc]
  rfl

private theorem map_id_comp (X : SSet.{u}) {Y Y' Y'' : SSet.{u}} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ g) ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ g') =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ (g ≫ g')) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

/-- Extension of a map from `∂Δ[n] ⋆ Δ[1] ∪ Δ[n] ⋆ {1}` to `Δ[n] ⋆ Δ[1]` when the edge `Δ[1]` goes
to an equivalence. -/
private theorem exists_filler [C.Quasicategory]
    (L : simplicialJoin (∂Δ[n] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ C)
    (R : simplicialJoin (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C)
    (w : simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) ≫ R =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ L)
    (h : IsEquivalenceEdge (simplicialJoinInr _ _ ≫ L)) :
    ∃ G : simplicialJoin (Δ[n] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ C,
      simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) ≫ G = L ∧
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ G = R := by
  let k := (Λ[0 + 1, Fin.last (0 + 1)].ι : (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}) ⟶ Δ[0 + 1])
  let t := stdSimplex.isTerminalObj₀.from (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u})
  have hk : k = t ≫ stdSimplex.δ 0 := by
    ext ⟨⟨d⟩⟩ ⟨x, hx⟩ i
    obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range x _).1 hx
    have h₁ : j.1 ≠ (x i).1 := fun h ↦ hj' ⟨i, (Fin.ext h).symm⟩
    have h₂ : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
    have h₃ : (x i).1 = 1 := by
      have := j.2
      have := (x i).2
      omega
    exact h₃
  obtain ⟨s, hs⟩ : ∃ s : (Δ[0] : SSet.{u}) ⟶ (Λ[0 + 1, Fin.last (0 + 1)] : SSet.{u}),
      s ≫ k = stdSimplex.δ 0 := by
    have : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) ∈
        (Λ[0 + 1, Fin.last (0 + 1)] : (Δ[0 + 1] : SSet.{u}).Subcomplex).obj _ :=
      (mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, by
        rintro ⟨i, hi⟩
        cases congrArg Fin.val hi⟩
    exact ⟨SSet.yonedaEquiv.symm ⟨_, this⟩, by
      rw [SSet.yonedaEquiv_symm_comp]
      exact Equiv.symm_apply_apply _ _⟩
  let P : JoinLiftingProblem (∂Δ[n]).ι k (terminal.from C) :=
    { left := L
      right := simplicialJoinBifunctor.map (𝟙 _ ×ₘ t) ≫ R
      base := terminal.from _
      w := by
        have h' : simplicialJoinBifunctor.map (𝟙 _ ×ₘ t) ≫
              simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) ≫ R =
            simplicialJoinBifunctor.map (𝟙 _ ×ₘ t) ≫
              simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ L := by rw [w]
        simpa only [map_comp_map, Category.id_comp, Category.comp_id, ← hk] using h'
      w_left := terminal.hom_ext _ _
      w_right := terminal.hom_ext _ _ }
  obtain ⟨G, h₁, h₂, -⟩ := P.hasLift_of_isCartesianEdge (n := 0) (by
    have h₀ : HigherToposTheory.MarkedSSet.finalEdge 0 = 𝟙 (Δ[1] : SSet.{u}) :=
      (congrArg stdSimplex.map (by decide)).trans (CategoryTheory.Functor.map_id _ _)
    rw [h₀, Category.id_comp]
    have h₁ := (HigherToposTheory.isCartesianEdge_iff_isIso_homMk_of_isTerminal (terminal.from C)
      terminalIsTerminal (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ L)))).2 h
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h₁)
  refine ⟨G, h₁, ?_⟩
  have h₃ : simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ s) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ k) ≫ G =
      simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ s) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ t) ≫ R := by rw [h₂]
  rw [map_comp_map, map_comp_map, hs, stdSimplex.isTerminalObj₀.hom_ext (s ≫ t) (𝟙 _),
    Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h₃
  exact h₃

/-- A special case of `exists_lift` with two partial lifts. -/
private theorem exists_lift_of_two {A₀ A₁ B : SSet.{u}} (b : B ⟶ FinitePointed.nerve.{u})
    (j₀ : A₀ ⟶ B) (j₁ : A₁ ⟶ B) [Mono j₀] [Mono j₁]
    (f₀ : A₀ ⟶ (family C).left) (f₁ : A₁ ⟶ (family C).left)
    (hf₀ : f₀ ≫ (family C).hom = j₀ ≫ b) (hf₁ : f₁ ≫ (family C).hom = j₁ ≫ b)
    {ι : Type*} {T : ι → SSet.{u}}
    (t : ∀ i, T i ⟶ B) (g : ∀ i, T i ⟶ nerve ChosenInput.{u})
    (hg : ∀ i, t i ≫ b = g i ≫ nerveMap projection) (G : ∀ i, T i ⟶ C)
    (cover : ∀ (n : ℕ) (x : Δ[n] ⟶ B) (γ : Δ[n] ⟶ nerve ChosenInput.{u}),
      x ≫ b = γ ≫ nerveMap projection → (∀ y, y ≫ j₀ ≠ x) → (∀ y, y ≫ j₁ ≠ x) →
        ∃ i y, y ≫ t i = x ∧ y ≫ g i = γ)
    (compat₀ : ∀ (n : ℕ) (x : Δ[n] ⟶ A₀) (y : Δ[n] ⟶ A₁), x ≫ j₀ = y ≫ j₁ → x ≫ f₀ = y ≫ f₁)
    (compat₁ : ∀ (n : ℕ) (i : ι) (x : Δ[n] ⟶ A₀) (y : Δ[n] ⟶ T i) (h : x ≫ j₀ = y ≫ t i),
      component (x ≫ f₀) (y ≫ g i)
        (by rw [Category.assoc, hf₀, reassoc_of% h, hg, Category.assoc]) = y ≫ G i)
    (compat₁' : ∀ (n : ℕ) (i : ι) (x : Δ[n] ⟶ A₁) (y : Δ[n] ⟶ T i) (h : x ≫ j₁ = y ≫ t i),
      component (x ≫ f₁) (y ≫ g i)
        (by rw [Category.assoc, hf₁, reassoc_of% h, hg, Category.assoc]) = y ≫ G i)
    (compat₂ : ∀ (n : ℕ) (i i' : ι) (y : Δ[n] ⟶ T i) (y' : Δ[n] ⟶ T i'), y ≫ t i = y' ≫ t i' →
      y ≫ g i = y' ≫ g i' → (∀ x, x ≫ j₀ ≠ y ≫ t i) → (∀ x, x ≫ j₁ ≠ y ≫ t i) →
        y ≫ G i = y' ≫ G i') :
    ∃ l : B ⟶ (family C).left, j₀ ≫ l = f₀ ∧ j₁ ≫ l = f₁ ∧ l ≫ (family C).hom = b := by
  let A : Unit ⊕ Unit → SSet.{u} := Sum.elim (fun _ ↦ A₀) fun _ ↦ A₁
  let j : ∀ a, A a ⟶ B := fun a ↦ match a with
    | .inl _ => j₀
    | .inr _ => j₁
  let f : ∀ a, A a ⟶ (family C).left := fun a ↦ match a with
    | .inl _ => f₀
    | .inr _ => f₁
  obtain ⟨l, hl, hl', -⟩ := exists_lift b j f (Sum.rec (fun _ ↦ hf₀) fun _ ↦ hf₁) t g hg G
    (fun n x γ h ↦ by
      by_cases h₀ : ∃ y, y ≫ j₀ = x
      · exact .inl ⟨.inl (), h₀⟩
      · by_cases h₁ : ∃ y, y ≫ j₁ = x
        · exact .inl ⟨.inr (), h₁⟩
        · exact .inr (cover n x γ h (fun y hy ↦ h₀ ⟨y, hy⟩) fun y hy ↦ h₁ ⟨y, hy⟩))
    (fun n a a' x y h ↦ by
      rcases a with ⟨⟩ | ⟨⟩ <;> rcases a' with ⟨⟩ | ⟨⟩
      · exact congrArg (· ≫ f₀) ((cancel_mono j₀).1 h)
      · exact compat₀ n x y h
      · exact (compat₀ n y x h.symm).symm
      · exact congrArg (· ≫ f₁) ((cancel_mono j₁).1 h))
    (fun n a i x y h ↦ by
      rcases a with ⟨⟩ | ⟨⟩
      · exact compat₁ n i x y h
      · exact compat₁' n i x y h)
    (fun n i i' y y' h h' H ↦ compat₂ n i i' y y' h h' (H (.inl ())) (H (.inr ())))
  exact ⟨l, hl (.inl ()), hl (.inr ()), hl'⟩

/-- The vertex `k` of a standard simplex, as a map from the point. -/
private abbrev stdVertex {m : ℕ} (k : Fin (m + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)

private theorem yonedaEquiv_stdVertex {m r : ℕ} (z : (Δ[m] : SSet.{u}) ⟶ Δ[r]) (k : Fin (m + 1)) :
    SSet.yonedaEquiv (stdVertex k ≫ z) 0 = SSet.yonedaEquiv z k := by
  rw [← SSet.yonedaEquiv_naturality]
  rfl

/-- Sections over `Δ[n] ⋆ Δ[1]` that extend a section over a simplex. -/
private theorem existsUnique_section_join {m : ℕ}
    (b : simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶ FinitePointed.nerve.{u})
    (z : (Δ[m] : SSet.{u}) ⟶ simplicialJoin (Δ[n] : SSet.{u}) Δ[1])
    (h₀ : stdVertex 0 ≫ z = stdVertex 0 ≫ simplicialJoinInl _ _)
    (γ : Δ[m] ⟶ nerve ChosenInput.{u}) (h : z ≫ b = γ ≫ nerveMap projection)
    (hl : stdVertex (Fin.last m) ≫ z = stdSimplex.δ 0 ≫ simplicialJoinInr _ _ ∨
      stdVertex (Fin.last m) ≫ z = stdSimplex.δ 1 ≫ simplicialJoinInr _ _ ∧
        ∃ ε : (Δ[1] : SSet.{u}) ⟶ nerve ChosenInput.{u},
          simplicialJoinInr _ _ ≫ b = ε ≫ nerveMap projection ∧
          stdSimplex.δ 1 ≫ ε = stdVertex (Fin.last m) ≫ γ) :
    ∃! g : simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶ nerve ChosenInput.{u},
      b = g ≫ nerveMap projection ∧ z ≫ g = γ := by
  let e := HigherToposTheory.simplicialJoinStdIso.{u} n 1
  suffices H : ∃! g : (Δ[n + 1 + 1] : SSet.{u}) ⟶ nerve ChosenInput.{u},
      e.inv ≫ b = g ≫ nerveMap projection ∧ (z ≫ e.hom) ≫ g = γ by
    obtain ⟨g, ⟨hg₁, hg₂⟩, hg₃⟩ := H
    refine ⟨e.hom ≫ g, ⟨?_, ?_⟩, fun g' ⟨hg', hg''⟩ ↦ ?_⟩
    · rw [Category.assoc, ← hg₁, e.hom_inv_id_assoc]
    · rw [← hg₂, Category.assoc]
    · rw [← hg₃ (e.inv ≫ g') ⟨by rw [hg', Category.assoc], by
        rw [Category.assoc, e.hom_inv_id_assoc, hg'']⟩, e.hom_inv_id_assoc]
  have hinr : simplicialJoinInr _ _ ≫ e.hom =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌) :=
    HigherToposTheory.simplicialJoinStdIso_inr n 1
  have hinr' (j : Fin 2) : ((SSet.yonedaEquiv (simplicialJoinInr (Δ[n] : SSet.{u}) Δ[1] ≫ e.hom) j :
      Fin (n + 1 + 1 + 1)) : ℕ) = n + 1 + j := by
    rw [hinr]
    exact (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋1⦌ j)).trans (by simp)
  have hz₀ : SSet.yonedaEquiv (z ≫ e.hom) 0 = 0 := by
    rw [← yonedaEquiv_stdVertex, ← Category.assoc, h₀, Category.assoc,
      HigherToposTheory.simplicialJoinStdIso_inl, yonedaEquiv_stdVertex]
    exact (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋1⦌ 0).trans (Fin.ext (by simp))
  have hb : IsInert (initialArrow (e.inv ≫ b) (SSet.yonedaEquiv (z ≫ e.hom) 0)) := by
    rw [hz₀]
    exact isInert_initialArrow_zero _
  have h' : (z ≫ e.hom) ≫ e.inv ≫ b = γ ≫ nerveMap projection := by
    rw [Category.assoc, e.hom_inv_id_assoc, h]
  have hlast : SSet.yonedaEquiv (simplicialJoinInr (Δ[n] : SSet.{u}) Δ[1] ≫ e.hom) 1 =
      Fin.last (n + 1 + 1) := Fin.ext (hinr' 1)
  obtain hl | ⟨hl, ε, hε, hε'⟩ := hl
  · refine existsUnique_section _ _ ?_ hb γ h'
    have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdVertex 1 :=
      congrArg stdSimplex.map (by decide)
    rw [← yonedaEquiv_stdVertex, ← Category.assoc, hl, Category.assoc, ← hlast, hδ,
      yonedaEquiv_stdVertex]
  · refine existsUnique_section_of_edge _ _ hb γ h' (simplicialJoinInr _ _ ≫ e.hom) ε ?_ hlast ?_
      hε'
    · rw [Category.assoc, e.hom_inv_id_assoc, hε]
    · rw [← Category.assoc, ← hl, Category.assoc]

private theorem discreteVertex_injective {J : Type u} :
    Function.Injective (discreteVertex : J → _) := fun i j h ↦ by
  have h' := (SSet.yonedaEquiv_const _).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))
  exact congrArg (fun t : ComposableArrows (Discrete J) 0 ↦ (t.obj 0).as) h'

private theorem exists_of_comp_map_eq {A K' S T : SSet.{u}} (i : K' ⟶ A) (j : S ⟶ T) [Mono i]
    [Mono j] {m : ℕ} (y : Δ[m] ⟶ simplicialJoin A S) (z : Δ[m] ⟶ simplicialJoin K' T)
    (h : y ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ j) = z ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 T)) :
    ∃ x, x ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 S) = y ∧
      x ≫ simplicialJoinBifunctor.map (𝟙 K' ×ₘ j) = z := by
  obtain ⟨x, h₁, h₂⟩ := SimplicialSet.exists_of_simplicialJoin_map_eq i j (SSet.yonedaEquiv y)
    (SSet.yonedaEquiv z) (congrArg SSet.yonedaEquiv h)
  refine ⟨SSet.yonedaEquiv.symm x, ?_, ?_⟩ <;> apply SSet.yonedaEquiv.injective <;>
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exacts [h₁, h₂]

/-- The partial lift of a joined lifting problem over the family of diagrams exists if the legs of
the cone go to edges over the morphisms `ρ N i` whose components are equivalences. -/
private theorem hasLift_of_legs [C.Quasicategory]
    {k : nerve (Discrete (Input N)) ⟶ simplicialLeftCone (nerve (Discrete (Input N)))}
    (hk : k = simplicialLeftConeDiagram.app _)
    (P : JoinLiftingProblem (∂Δ[n]).ι k (family C).hom)
    (h₀ : (simplicialLeftConePoint.app (nerve (Discrete (Input N))) ≫ simplicialJoinInr _ _ ≫
      P.left) ≫ (family C).hom = point.{u, u} N)
    (h₁ : ∀ i, (discreteConeLeg i ≫ simplicialJoinInr _ _ ≫ P.left) ≫ (family C).hom =
      edge.{u, u} (ρ N i))
    (h₂ : ∀ i g hg, IsEquivalenceEdge
      (component (discreteConeLeg i ≫ simplicialJoinInr _ _ ≫ P.left) g hg)) : P.HasLift := by
  let K := simplicialLeftCone (nerve (Discrete (Input N)))
  let π := nerveMap projection.{u}
  have : Mono (simplicialJoinInr (Δ[n] : SSet.{u}) K) := by
    have h := simplicialJoinInr_naturality (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) (𝟙 K)
    rw [Category.id_comp] at h
    have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) := mono_simplicialLeftConeDiagram K
    exact mono_of_mono_fac h
  have hS (i : Input N) : simplicialJoinInr _ _ ≫ cell n i ≫ P.base = edge.{u, u} (ρ N i) := by
    have h := simplicialJoinInr_naturality (∂Δ[n]).ι (𝟙 K)
    rw [Category.id_comp] at h
    rw [← h₁, ← Category.assoc, simplicialJoinInr_naturality, ← h, Category.assoc, Category.assoc,
      P.w_left]
    simp only [Category.assoc]
    rfl
  have hv (i : Input N) : discreteVertex i ≫ k = stdSimplex.δ 0 ≫ discreteConeLeg i :=
    by
    rw [hk]
    exact (δ_zero_discreteConeLeg i).symm
  have hkh : k ≫ discreteConeHeight (Input N) =
      stdSimplex.isTerminalObj₀.from (nerve (Discrete (Input N))) ≫ stdSimplex.δ 0 := by
    rw [hk]
    exact simplicialLeftConeDiagram_height
  let pt : (Δ[0] : SSet.{u}) ⟶ K := simplicialLeftConePoint.app (nerve (Discrete (Input N)))
  have hpt (i : Input N) : stdSimplex.δ 1 ≫ discreteConeLeg i = pt := δ_one_discreteConeLeg i
  have hpt' : pt ≫ simplicialJoinInr _ _ ≫ P.base = point.{u, u} N := by
    have h := simplicialJoinInr_naturality (∂Δ[n]).ι (𝟙 K)
    rw [Category.id_comp] at h
    rw [← h₀, ← h, Category.assoc, P.w_left]
    simp only [Category.assoc]
    rfl
  have hright {m : ℕ} (x : Δ[m] ⟶ simplicialJoin (Δ[n] : SSet.{u}) K) (s : Δ[m] ⟶ Δ[n])
      (hs : s ≫ simplicialJoinInl _ _ = x) :
      ∃ y, y ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) = x :=
    ⟨s ≫ simplicialJoinInl _ _, by
      rw [Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hs]⟩
  have hσδ (i : Fin 2) : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hleft (i : Input N) {m : ℕ} (y : Δ[m] ⟶ simplicialJoin (∂Δ[n] : SSet.{u}) Δ[1]) (z)
      (hy : y ≫ simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) = z) :
      ∃ y', y' ≫ simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 K) = z ≫ cell n i := by
    refine ⟨y ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteConeLeg i), ?_⟩
    rw [← hy, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, prod_comp,
      prod_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  -- the extensions to the cells
  have key (i : Input N) (g : simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶ nerve ChosenInput.{u})
      (hg : cell n i ≫ P.base = g ≫ π) :
      ∃ (h₀ : _) (h₀' : _) (G : simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶ C),
        simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) ≫ G =
          component (simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteConeLeg i) ≫ P.left)
            (simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) ≫ g) h₀ ∧
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ G =
          component (simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteVertex i) ≫ P.right)
            (simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ g) h₀' := by
    have h₀ : (simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteConeLeg i) ≫ P.left) ≫ (family C).hom =
        (simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 _) ≫ g) ≫ π := by
      rw [Category.assoc, Category.assoc, ← hg, ← P.w_left, map_comp_map, map_comp_map]
      simp only [Category.id_comp, Category.comp_id]
    have h₀' : (simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteVertex i) ≫ P.right) ≫ (family C).hom =
        (simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ g) ≫ π := by
      rw [Category.assoc, Category.assoc, ← hg, ← P.w_right, map_comp_map, map_comp_map, hv]
    refine ⟨h₀, h₀', exists_filler _ _ ?_ ?_⟩
    · rw [comp_component, comp_component]
      refine component_congr ?_ ?_ _
      · have h := congrArg (simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteVertex i) ≫ ·) P.w
        rw [map_comp_map, map_comp_map, hv] at h
        rw [map_comp_map, map_comp_map]
        simpa only [Category.id_comp, Category.comp_id] using h
      · rw [map_comp_map, map_comp_map]
        simp only [Category.id_comp, Category.comp_id]
    · rw [comp_component, component_congr (by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]) rfl]
      exact h₂ i _ _
  choose q₀ q₁ G hG₀ hG₁ using key
  have : Mono k := hk ▸ mono_simplicialLeftConeDiagram _
  have : Mono (simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 K)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  have : Mono (simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ k)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono _ _
  refine exists_lift_of_two P.base (simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 K))
    (simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ k)) P.left P.right P.w_left.symm
    P.w_right.symm (ι := {p : (Σ _ : Input N, simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶
      nerve ChosenInput.{u}) // cell n p.1 ≫ P.base = p.2 ≫ π})
    (fun p ↦ cell n p.1.1) (fun p ↦ p.1.2) (fun p ↦ p.2) (fun p ↦ G _ _ p.2) ?_ ?_ ?_ ?_ ?_
  · -- each section over a simplex comes from a cell
    intro m x γ hx n₀ n₁
    have finish (i : Input N) (z : Δ[m] ⟶ simplicialJoin (Δ[n] : SSet.{u}) Δ[1])
        (hz : z ≫ cell n i = x)
        (hl : stdVertex (Fin.last m) ≫ z = stdSimplex.δ 0 ≫ simplicialJoinInr _ _ ∨
          stdVertex (Fin.last m) ≫ z = stdSimplex.δ 1 ≫ simplicialJoinInr _ _ ∧
            ∃ ε : (Δ[1] : SSet.{u}) ⟶ nerve ChosenInput.{u},
              simplicialJoinInr _ _ ≫ cell n i ≫ P.base = ε ≫ π ∧
              stdSimplex.δ 1 ≫ ε = stdVertex (Fin.last m) ≫ γ) :
        ∃ (p : {p : (Σ _ : Input N, simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶
          nerve ChosenInput.{u}) // cell n p.1 ≫ P.base = p.2 ≫ π}) (y : _),
          y ≫ cell n p.1.1 = x ∧ y ≫ p.1.2 = γ := by
      obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_section_join (cell n i ≫ P.base) z
        (first_comp_join z fun y hy ↦ by
          obtain ⟨y', hy'⟩ := hleft i y z hy
          exact n₀ y' (hy'.trans hz)) γ
        (by rw [← Category.assoc, hz, hx]) hl
      exact ⟨⟨⟨i, g⟩, hg⟩, z, hz, hg'⟩
    have apex (z : Δ[m] ⟶ simplicialJoin (Δ[n] : SSet.{u}) Δ[1])
        (hz : z ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.σ 0 ≫ pt)) = x)
        (hl : stdVertex (Fin.last m) ≫ z = stdSimplex.δ 1 ≫ simplicialJoinInr _ _) :
        ∃ (p : {p : (Σ _ : Input N, simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶
          nerve ChosenInput.{u}) // cell n p.1 ≫ P.base = p.2 ≫ π}) (y : _),
          y ≫ cell n p.1.1 = x ∧ y ≫ p.1.2 = γ := by
      have hγ : point.{u, u} N = (stdVertex (Fin.last m) ≫ γ) ≫ π := by
        have h : stdVertex (Fin.last m) ≫ x = pt ≫ simplicialJoinInr _ _ := by
          rw [← hz, ← Category.assoc, hl, Category.assoc, simplicialJoinInr_naturality,
            ← Category.assoc, ← Category.assoc, hσδ, Category.id_comp]
        rw [Category.assoc, ← hx, ← Category.assoc, h, Category.assoc, hpt']
      obtain ⟨i, hi⟩ := exists_eq_vertex hγ
      have hρ : (ρ N i).toFun (some i) = some ⟨0⟩ := by simp [FinitePointed.ρ_toFun]
      refine finish i z ?_ (.inr ⟨hl, inputEdge (ρ N i) hρ, ?_, ?_⟩)
      · rw [← comp_join_map_σ_δ z hl, Category.assoc, map_id_comp, Category.assoc, hpt, hz]
      · rw [hS, inputEdge_projection]
      · rw [δ_one_inputEdge, hi]
    obtain h | ⟨q, w, h⟩ := exists_right_part x
    · obtain ⟨y, hy⟩ := h k
      exact (n₁ y hy).elim
    obtain ⟨t, ht⟩ | ⟨i, w', hw⟩ := exists_comp_point_or_leg w
    · obtain ⟨z₀, hz₀⟩ := h pt ⟨t, ht⟩
      have hz : (z₀ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 1)) ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.σ 0 ≫ pt)) = x := by
        rw [Category.assoc, map_id_comp, ← Category.assoc, hσδ, Category.id_comp, hz₀]
      refine apex _ hz ?_
      obtain ⟨s, hs⟩ | hl | hl := comp_join_cases
        (z₀ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 1))
      · rw [← hs, Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at hz
        obtain ⟨y, hy⟩ := hright x s hz
        exact (n₁ y hy).elim
      · exact hl
      · have hz' : (z₀ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 1)) ≫
            simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.σ 0 ≫ stdSimplex.δ 1)) =
              z₀ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 1) := by
          rw [Category.assoc, map_id_comp, ← Category.assoc (stdSimplex.δ 1), hσδ, Category.id_comp]
        rw [← hz', ← Category.assoc, hl, Category.assoc, simplicialJoinInr_naturality,
          ← Category.assoc, ← Category.assoc, hσδ, Category.id_comp]
    · obtain ⟨z, hz⟩ := h (discreteConeLeg i) ⟨w', hw⟩
      obtain ⟨s, hs⟩ | hl | hl := comp_join_cases z
      · rw [← hs, Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at hz
        obtain ⟨y, hy⟩ := hright x s hz
        exact (n₁ y hy).elim
      · refine apex z ?_ hl
        rw [← hz, ← hpt i]
        conv_rhs => rw [← comp_join_map_σ_δ z hl]
        rw [Category.assoc, map_id_comp, Category.assoc]
      · exact finish i z hz (.inl hl)
  · intro m x y h
    obtain ⟨w, hw, hw'⟩ := exists_of_comp_map_eq (∂Δ[n]).ι k y x h.symm
    rw [← hw, ← hw', Category.assoc, Category.assoc, P.w]
  · intro m p x y h
    obtain ⟨w, rfl, rfl⟩ := exists_of_comp_map_eq (∂Δ[n]).ι (discreteConeLeg p.1.1) y x h.symm
    refine (component_congr (Category.assoc _ _ _) (Category.assoc _ _ _) _).trans
      (Eq.symm ((Category.assoc _ _ _).trans ?_))
    rw [hG₀, comp_component]
  · intro m p x y h
    let w := x ≫ simplicialJoinBifunctor.map
      (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from (nerve (Discrete (Input N))))
    have hy : w ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) = y := by
      rw [Category.assoc, map_id_comp, ← hkh, ← map_id_comp]
      have h' : (x ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ k)) ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteConeHeight (Input N)) = y := by
        rw [h, Category.assoc, map_id_comp, discreteConeLeg_height, ← prod_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      rwa [Category.assoc] at h'
    have hx : w ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteVertex p.1.1) = x := by
      rw [← cancel_mono (simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ k)), Category.assoc,
        map_id_comp, hv, ← map_id_comp, ← Category.assoc, hy, h]
    subst hy
    refine (component_congr
      ((congrArg (· ≫ P.right) hx).symm.trans (Category.assoc _ _ _))
      (Category.assoc _ _ _) _).trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
    rw [hG₁, comp_component]
  · rintro m ⟨⟨i, g⟩, hg⟩ ⟨⟨i', g'⟩, hg'⟩ y y' h h' n₀ n₁
    dsimp only at h h' n₀ n₁ hg hg' ⊢
    obtain rfl : y = y' := by
      have h'' := congrArg (· ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ discreteConeHeight (Input N))) h
      simpa only [Category.assoc, map_id_comp, discreteConeLeg_height, ← prod_id,
        CategoryTheory.Functor.map_id, Category.comp_id] using h''
    have hl := (comp_join_cases y).resolve_left fun ⟨s, hs⟩ ↦ by
      obtain ⟨y', hy'⟩ := hright (y ≫ cell n i) s (by
        rw [← hs, Category.assoc, simplicialJoinInl_naturality, Category.id_comp])
      exact n₁ y' hy'
    have hsource (i : Input N) (g : simplicialJoin (Δ[n] : SSet.{u}) Δ[1] ⟶ _)
        (hg : cell n i ≫ P.base = g ≫ π) :
        stdSimplex.δ 1 ≫ simplicialJoinInr _ _ ≫ g = vertex N i := by
      obtain ⟨a, b, hab, h⟩ := exists_eq_inputEdge (α := ρ N i) (g := simplicialJoinInr _ _ ≫ g)
        (by rw [← hS i, hg, Category.assoc])
      have ha : a = i := by
        by_contra hai
        simp [FinitePointed.ρ_toFun, hai] at hab
      rw [h, δ_one_inputEdge, ha]
    obtain rfl : i = i' := by
      obtain hl | hl := hl
      · refine vertex_injective N ?_
        rw [← hsource i g hg, ← hsource i' g' hg', ← Category.assoc, ← hl, Category.assoc, h',
          ← Category.assoc, hl, Category.assoc]
      · have h₃ (i : Input N) : stdVertex (Fin.last m) ≫ y ≫ cell n i =
            discreteVertex i ≫ k ≫ simplicialJoinInr _ _ := by
          rw [← Category.assoc, hl, Category.assoc, simplicialJoinInr_naturality, ← Category.assoc,
            ← hv, Category.assoc]
        have h₄ : discreteVertex i ≫ k ≫ simplicialJoinInr Δ[n] K =
            discreteVertex i' ≫ k ≫ simplicialJoinInr _ _ := by rw [← h₃, ← h₃, h]
        rw [← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at h₄
        exact discreteVertex_injective h₄
    obtain rfl : g = g' := by
      refine (existsUnique_section_join (cell n i ≫ P.base) y ?_ (y ≫ g) ?_ ?_).unique
        ⟨hg, rfl⟩ ⟨hg', h'.symm⟩
      · exact first_comp_join y fun w hw ↦ by
          obtain ⟨w', hw'⟩ := hleft i w y hw
          exact n₀ w' hw'
      · rw [hg, Category.assoc]
      · exact hl.symm.imp id fun hl ↦ ⟨hl, simplicialJoinInr _ _ ≫ g, by
          rw [hg, Category.assoc], by rw [← Category.assoc, ← hl, Category.assoc]⟩
    rfl

/-- An edge of a simplicial set from a map out of `Δ[1]` with given source. -/
private theorem exists_edge {X : SSet.{u}} (x : X _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ X)
    (h : stdSimplex.δ 1 ≫ g = SSet.yonedaEquiv.symm x) :
    ∃ (y : X _⦋0⦌) (e : Edge x y), SSet.yonedaEquiv.symm e.edge = g := by
  refine ⟨X.δ 0 (SSet.yonedaEquiv g), Edge.mk (SSet.yonedaEquiv g) ?_ rfl,
    Equiv.symm_apply_apply _ _⟩
  exact (SSet.yonedaEquiv_naturality _ _).trans
    ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))

private theorem app_eq_iff {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {m : ℕ} (x : X _⦋m⦌)
    (y : FinitePointed.nerve.{u} _⦋m⦌) :
    p.app (op ⦋m⦌) x = y ↔ SSet.yonedaEquiv.symm x ≫ p = SSet.yonedaEquiv.symm y := by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv.symm.injective.eq_iff]

/-- The family of diagrams indexed by the ordinary elements of finite pointed sets, with values in
a quasicategory, is an ∞-operad. -/
theorem isInfinityOperad_family [C.Quasicategory] : IsInfinityOperad (family C).hom := by
  rw [isInfinityOperad_iff]
  refine ⟨fun M N f hf x hx ↦ ?_, fun M N f x y hx hy ↦ ?_, fun N z hz ↦ ?_⟩
  · obtain ⟨e, he, he', hec, -⟩ := exists_inert_lift hf _ ((app_eq_iff _ _).1 hx)
    obtain ⟨y, e', rfl⟩ := exists_edge x e he'
    exact ⟨y, e', (app_eq_iff _ _).2 he, hec⟩
  · have hy' := (app_eq_iff _ _).1 hy
    choose e he he' hec heq using fun i ↦ exists_inert_lift (FinitePointed.isInert_ρ N i) _ hy'
    choose z e' hz using fun i ↦ exists_edge y (e i) (he' i)
    obtain rfl : e = fun i ↦ SSet.yonedaEquiv.symm (e' i).edge := (funext hz).symm
    have hl (i) : IsCocartesianLift (family C).hom (e' i) (ρ N i) :=
      ⟨(app_eq_iff _ _).2 (he i), hec i⟩
    refine ⟨z, e', hl, ?_⟩
    obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := existsUnique_discreteCone y
      (fun i ↦ SSet.yonedaEquiv.symm (e' i).edge) fun i ↦
        (he' i).trans (SSet.yonedaEquiv_symm_zero _)
    refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc₁ hc₂ (fun i ↦ (hl i).1) hy).1 ?_
      x M f hx
    rw [isRelativeLimitDiagram_iff]
    rintro _ _ _ @⟨n⟩
    refine ⟨fun {a b} sq ↦ JoinLiftingProblem.hasLift_of_ofOvercategory sq ?_⟩
    have hP := JoinLiftingProblem.inr_ofOvercategory_left sq
    have hleg (i) : discreteConeLeg i ≫ simplicialJoinInr _ _ ≫
        (JoinLiftingProblem.ofOvercategory sq).left = SSet.yonedaEquiv.symm (e' i).edge :=
      (congrArg (discreteConeLeg i ≫ ·) hP).trans (hc₂ i)
    refine hasLift_of_legs rfl _ ?_ (fun i ↦ ?_) (fun i g hg ↦ ?_)
    · exact (congrArg (· ≫ _) ((congrArg (_ ≫ ·) hP).trans
        (hc₁.trans (SSet.yonedaEquiv_symm_zero _).symm))).trans hy'
    · exact (congrArg (· ≫ _) (hleg i)).trans (he i)
    · have h := heq i g ((he i).symm.trans ((congrArg (· ≫ _) (hleg i)).symm.trans hg))
      rw [component_congr (hleg i) rfl, h]
      exact isEquivalenceEdge_σ_comp _
  · obtain ⟨y, e, hy, he⟩ := exists_segal_vertex N (fun i ↦ SSet.yonedaEquiv.symm (z i))
      fun i ↦ (app_eq_iff _ _).1 (hz i)
    refine ⟨SSet.yonedaEquiv y, fun i ↦ Edge.mk (SSet.yonedaEquiv (e i)) ?_ ?_, ?_,
      fun i ↦ ⟨?_, ?_⟩⟩
    · exact (SSet.yonedaEquiv_naturality _ _).trans (congrArg SSet.yonedaEquiv (he i).1)
    · exact (SSet.yonedaEquiv_naturality _ _).trans
        ((congrArg SSet.yonedaEquiv (he i).2.1).trans (Equiv.apply_symm_apply _ _))
    · exact (app_eq_iff _ _).2 ((congrArg (· ≫ _) (Equiv.symm_apply_apply _ _)).trans hy)
    · exact (app_eq_iff _ _).2 ((congrArg (· ≫ _) (Equiv.symm_apply_apply _ _)).trans (he i).2.2.1)
    · exact (congrArg (IsCocartesianEdge _) (Equiv.symm_apply_apply _ _)).mpr (he i).2.2.2

/-! ### Representing objects -/

section Representing

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
  (e : ∀ K : Over FinitePointed.nerve.{u},
    (K ⟶ Over.mk p) ≃ (pullback K.hom (nerveMap projection) ⟶ C))

/-- An object over the nerve of finite pointed sets that classifies diagrams on pullbacks is
isomorphic to the family of diagrams, and the isomorphism is compatible with the classifying
bijections. -/
theorem exists_iso_family
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk p),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g) :
    ∃ θ : Over.mk p ≅ family C, ∀ (K : Over FinitePointed.nerve.{u}) (g : K ⟶ Over.mk p),
      classify K.hom C (g ≫ θ.hom) = e K g := by
  let a : Over.mk p ⟶ family C := (classify p C).symm (e _ (𝟙 _))
  let b : family C ⟶ Over.mk p := (e (family C)).symm (evaluation C)
  have ha : classify p C a = e _ (𝟙 _) := Equiv.apply_symm_apply _ _
  have hb : e (family C) b = evaluation C := Equiv.apply_symm_apply _ _
  have ha' {K : Over FinitePointed.nerve.{u}} (g : K ⟶ Over.mk p) :
      classify K.hom C (g ≫ a) = e K g := by
    refine (classify_precomp (k := K.hom) g a).trans ?_
    rw [ha, ← he, Category.comp_id]
  refine ⟨⟨a, b, ?_, ?_⟩, fun K g ↦ ha' g⟩
  · refine (e _).injective ((he a b).trans ?_)
    rw [hb]
    exact (classify_eq_restrict a).symm.trans ha
  · exact (classify (family C).hom C).injective ((ha' b).trans hb)

/-- Every object over the nerve of finite pointed sets that classifies diagrams on pullbacks, with
values in a quasicategory, is an ∞-operad. -/
theorem exists_isInfinityOperad_of_classify [C.Quasicategory]
    (he : ∀ {K L : Over FinitePointed.nerve.{u}} (α : K ⟶ L) (g : L ⟶ Over.mk p),
      e K (α ≫ g) = restrict (k := K.hom) (l := L.hom) α ≫ e L g) :
    ∃ _ : X.Quasicategory, IsInfinityOperad p := by
  obtain ⟨θ, -⟩ := exists_iso_family e he
  have : IsIso θ.hom.left := inferInstance
  obtain ⟨h, h', -⟩ := IsInfinityOperad.of_isPullback_nerve (k := θ.hom.left) (t := p)
    (p := (family C).hom) (q := 𝟙 _)
    (.of_horiz_isIso ⟨(Over.w θ.hom).trans (Category.comp_id _).symm⟩)
    isInfinityOperad_family isInfinityOperad_id
  exact ⟨h, by simpa only [Category.comp_id] using h'⟩

end Representing

end Operad.CoproductDiagrams

end HigherAlgebra
