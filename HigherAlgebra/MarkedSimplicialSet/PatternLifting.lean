module

public import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherAlgebra.Fibrations.CocartesianTwoOfSix
import HigherAlgebra.Fibrations.OuterHornFace
import HigherAlgebra.Quasicategory.RelativeLimitBoundary
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.MarkedStraighteningProductEdgeCases
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Objects with the extension property for pattern-anodyne maps

Let `MS`, `T` and `p` be a categorical pattern on a simplicial set `S`. We describe the objects `X`
of the marked slice over the pattern which have the right lifting property against all
pattern-anodyne maps. These are the objects with the following three properties.

* The marking of `X` is coCartesian: `HasCocartesianMarking MS T X`.
* The coCartesian sections of `X` over the cones `p α` are limits relative to `X ⟶ S`.
* A coCartesian section over the base of a cone `p α` extends to a coCartesian section over `p α`.

## Main result

* `isLocal_patternAnodyne_iff_hasCocartesianMarking`: this description.

## Proof

The lifting property against the generating maps is a list of conditions on edges and simplices of
`X`, the structure `HasPatternLifts`. In one direction the main step is the lift of outer horns from
`exists_lift_horn_of_isCocartesianEdgeOver`, and the edges of a tetrahedron with two constant edges.
In the other direction the main step is that a locally coCartesian edge over an edge of `MS` is
marked. It differs from a marked edge by an equivalence in a fiber of `X`, and the tetrahedron
marks such equivalences.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory (IsLocal)
open HigherToposTheory
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial

universe u w

namespace HigherAlgebra

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
  {A : Type w} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

/-- The cone in `∂Δ[n + 1] ⋆ K` whose cone point is the last vertex of `∂Δ[n + 1]`. -/
private noncomputable abbrev boundaryCone (n : ℕ) (K : SSet.{u}) :
    simplicialLeftCone K ⟶ simplicialJoin (∂Δ[n + 1] : SSet.{u}) K :=
  (simplicialJoinFixedRight K).map (SSet.const (boundaryLastVertex n))

private theorem boundaryCone_map_ι (n : ℕ) (K : SSet.{u}) :
    boundaryCone n K ≫ (simplicialJoinFixedRight K).map ∂Δ[n + 1].ι = lastVertexCone (n + 1) K :=
  ((simplicialJoinFixedRight K).map_comp _ _).symm

variable (MS T p) in
/-- The lifting conditions for the generating pattern-anodyne maps, in terms of edges and
simplices. -/
private structure HasPatternLifts (X : MarkedSSetOver S) : Prop where
  triangle (σ : Δ[2] ⟶ X.left.obj) : σ ≫ X.hom.hom ∈ T → (∀ e, e ≫ σ ≫ X.hom.hom ∈ MS) →
    stdSimplex.δ 2 ≫ σ ∈ X.left.marked → stdSimplex.δ 0 ≫ σ ∈ X.left.marked →
      ∀ e, e ≫ σ ∈ X.left.marked
  tetrahedron (σ : collapsedTetrahedron ⟶ X.left.obj) : (∀ e, e ≫ σ ≫ X.hom.hom ∈ MS) →
    (∀ τ, τ ≫ σ ≫ X.hom.hom ∈ T) → ∀ e, e ≫ σ ∈ X.left.marked
  edge (x : Δ[0] ⟶ X.left.obj) (e : Δ[1] ⟶ S) : e ∈ MS → x ≫ X.hom.hom = stdSimplex.δ 1 ≫ e →
    ∃ e' ∈ X.left.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ X.hom.hom = e
  cone (α : A) (s₀ : K α ⟶ X.left.obj) : (∀ e, e ≫ s₀ ∈ X.left.marked) →
    s₀ ≫ X.hom.hom = simplicialLeftConeDiagram.app (K α) ≫ p α →
      ∃ s, simplicialLeftConeDiagram.app (K α) ≫ s = s₀ ∧ s ≫ X.hom.hom = p α ∧
        ∀ e, e ≫ s ∈ X.left.marked
  outerHorn (n : ℕ) (a : (Λ[n + 2, 0] : SSet.{u}) ⟶ X.left.obj) (b : Δ[n + 2] ⟶ S) :
    a ≫ X.hom.hom = Λ[n + 2, 0].ι ≫ b → stdSimplexOuterTriangle n ≫ b ∈ T →
      (∀ e, e ≫ Λ[n + 2, 0].ι = stdSimplexInitialEdge (n + 1) → e ≫ a ∈ X.left.marked) →
        ∃ l, Λ[n + 2, 0].ι ≫ l = a ∧ l ≫ X.hom.hom = b
  innerHorn : InnerFibration X.hom.hom
  join (n : ℕ) (α : A) (a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) (K α) ⟶ X.left.obj)
    (b : simplicialJoin Δ[n + 1] (K α) ⟶ S) :
    a ≫ X.hom.hom = (simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι ≫ b →
      lastVertexCone (n + 1) (K α) ≫ b = p α →
        (∀ e, e ≫ boundaryCone n (K α) ≫ a ∈ X.left.marked) →
          ∃ l, (simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι ≫ l = a ∧ l ≫ X.hom.hom = b

/-- The lifting property of an object for a map of the form `cell j b hb`. -/
private theorem hasLiftingProperty_cell_iff [HasTerminal (MarkedOver MS)] {Z : MarkedOver MS}
    {U V : MarkedSSet.{u}} (j : U ⟶ V) (b : V.obj ⟶ S) (hb : ∀ e ∈ V.marked, e ≫ b ∈ MS) :
    HasLiftingProperty (MarkedOver.cell j b hb) (terminal.from Z) ↔
      ∀ a : U.obj ⟶ Z.obj.left.obj, (∀ e ∈ U.marked, e ≫ a ∈ Z.obj.left.marked) →
        a ≫ Z.obj.hom.hom = j.hom ≫ b → ∃ l : V.obj ⟶ Z.obj.left.obj, j.hom ≫ l = a ∧
          l ≫ Z.obj.hom.hom = b ∧ ∀ e ∈ V.marked, e ≫ l ∈ Z.obj.left.marked := by
  constructor
  · intro H a ha hab
    let t : (⟨MarkedSSetOver.mk U (j.hom ≫ b), fun _ he ↦ hb _ (j.map_mem he)⟩ :
        MarkedOver MS) ⟶ Z :=
      ObjectProperty.homMk (Over.homMk ⟨a, fun he ↦ ha _ he⟩ (MarkedSSet.hom_ext hab))
    have sq : CommSq t (MarkedOver.cell j b hb) (terminal.from Z) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have h := sq.fac_left
    refine ⟨sq.lift.hom.left.hom, ?_, ?_, fun e he ↦ sq.lift.hom.left.map_mem he⟩
    · exact congrArg (fun t ↦ t.hom.left.hom) h
    · exact congrArg MarkedSSet.Hom.hom (Over.w sq.lift.hom)
  · intro H
    refine ⟨fun {t _} sq ↦ ?_⟩
    obtain ⟨l, hl, hl', hm⟩ := H t.hom.left.hom (fun e he ↦ t.hom.left.map_mem he)
      (congrArg MarkedSSet.Hom.hom (Over.w t.hom))
    exact CommSq.HasLift.mk' ⟨ObjectProperty.homMk (Over.homMk ⟨l, fun he ↦ hm _ he⟩
      (MarkedSSet.hom_ext hl')), MarkedOver.hom_ext hl, terminal.hom_ext _ _⟩

/-- An edge of a simplex is given by two vertices. -/
private theorem exists_eq_edge {n : ℕ} (e : (Δ[1] : SSet.{u}) ⟶ Δ[n]) :
    ∃ (a b : Fin (n + 1)) (h : a ≤ b), e = SSet.yonedaEquiv.symm (stdSimplex.edge n a b h) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  refine ⟨x 0, x 1, stdSimplex.monotone_apply x (Fin.zero_le _), congrArg _ ?_⟩
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

private theorem edge_self {n : ℕ} (a : Fin (n + 1)) :
    (SSet.yonedaEquiv.symm (stdSimplex.edge n a a le_rfl) : (Δ[1] : SSet.{u}) ⟶ Δ[n]) =
      SSet.const (stdSimplex.obj₀Equiv.symm a) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

/-- An edge of a triangle is constant or one of the three sides. -/
private theorem edge_cases (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    (∃ x, e = SSet.const x) ∨ ∃ i : Fin 3, e = stdSimplex.δ i := by
  obtain ⟨a, b, h, rfl⟩ := exists_eq_edge e
  obtain rfl | hab := eq_or_ne a b
  · exact .inl ⟨_, edge_self a⟩
  · obtain ⟨i, h₀, h₁⟩ : ∃ i : Fin 3, i.succAbove 0 = a ∧ i.succAbove 1 = b := by
      decide +revert
    refine .inr ⟨i, SSet.yonedaEquiv.symm_apply_eq.2 (stdSimplex.ext _ _ fun k ↦ ?_)⟩
    fin_cases k
    · exact h₀.symm
    · exact h₁.symm

private theorem exists_horn_initialEdge (n : ℕ) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ Λ[n + 2, 0], e ≫ Λ[n + 2, 0].ι = stdSimplexInitialEdge (n + 1) := by
  refine ⟨SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (stdSimplexInitialEdge (n + 1)), ?_⟩, ?_⟩
  · rw [stdSimplexInitialEdge_eq, Equiv.apply_symm_apply, mem_horn_iff, ne_eq,
      Set.eq_univ_iff_forall]
    intro h
    have h₂ : (2 : Fin (n + 2 + 1)).val = 2 := Nat.mod_eq_of_lt (show 2 < n + 2 + 1 by omega)
    obtain ⟨k, hk⟩ | h := h 2
    · fin_cases k
      · exact Nat.zero_ne_add_one 1 ((congrArg Fin.val hk).trans h₂)
      · have h₁ : (1 : Fin (n + 2 + 1)).val = 2 := (congrArg Fin.val hk).trans h₂
        rw [Fin.val_one] at h₁
        omega
    · exact Nat.zero_ne_add_one 1 ((congrArg Fin.val h).symm.trans h₂)
  · rw [SSet.yonedaEquiv_symm_comp]
    exact SSet.yonedaEquiv.symm_apply_apply _

private theorem horn_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u})) :
    (∃ x, e ≫ Λ[2, 1].ι = SSet.const x) ∨ e ≫ Λ[2, 1].ι = stdSimplex.δ 2 ∨
      e ≫ Λ[2, 1].ι = stdSimplex.δ 0 := by
  obtain h | ⟨i, hi⟩ := edge_cases (e ≫ Λ[2, 1].ι)
  · exact .inl h
  fin_cases i
  · exact .inr (.inr hi)
  · exact ((objEquiv_symm_δ_notMem_horn_iff (1 : Fin 3) 1).2 rfl
      ((congrArg SSet.yonedaEquiv hi) ▸ (SSet.yonedaEquiv e).property)).elim
  · exact .inr (.inl hi)

/-- The marked edges of the source of a map `(ofEdges V E).comapHom i`. -/
private theorem comp_mem_of_comap {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
    {E : Set ((Δ[1] : SSet.{u}) ⟶ V)} {X : MarkedSSet.{u}} {a : U ⟶ X.obj}
    (h : ∀ e : Δ[1] ⟶ U, e ≫ i ∈ E → e ≫ a ∈ X.marked) :
    ∀ e ∈ ((ofEdges V E).comap i).marked, e ≫ a ∈ X.marked := by
  rintro e (he | ⟨x, hx⟩)
  · exact h e he
  · rw [eq_const_of_comp_eq_const i hx.symm]
    exact X.const_comp_mem _ a

/-- An object is local for the pattern-anodyne maps if and only if it satisfies the lifting
conditions for the generators. -/
private theorem isLocal_patternAnodyne_iff_hasPatternLifts [HasTerminal (MarkedOver MS)]
    (hp : IsCategoricalPattern S MS T K p) (Z : MarkedOver MS) :
    IsLocal (patternAnodyne MS T p) Z ↔ HasPatternLifts MS T p Z.obj := by
  rw [isLocal_patternAnodyne_iff, IsLocal]
  have key {U V : MarkedSSet.{u}} {j : U ⟶ V} {b : V.obj ⟶ S} {hb}
      (H : HasLiftingProperty (MarkedOver.cell (MS := MS) j b hb) (terminal.from Z)) :=
    (hasLiftingProperty_cell_iff j b hb).1 H
  constructor
  · intro H
    refine ⟨fun σ hT hσ h₂ h₀ e ↦ ?_, fun σ hσ hT e ↦ ?_, fun x e he hx ↦ ?_, fun α s₀ hs hs' ↦ ?_,
      fun n a b hab hT ha ↦ ?_, ?_, fun n α a b hab hb ha ↦ ?_⟩
    · obtain ⟨l, hl, -, hm⟩ := key (H _ (.triangle (σ ≫ Z.obj.hom.hom) hT fun e _ ↦ hσ e)) σ
        (by
          rintro _ (⟨e, rfl⟩ | ⟨x, rfl⟩)
          · obtain ⟨x, hx⟩ | hx | hx := horn_edge_cases e
            · dsimp only
              rw [hx]
              exact Z.obj.left.const_comp_mem x σ
            · dsimp only
              rwa [hx]
            · dsimp only
              rwa [hx]
          · exact Z.obj.left.const_comp_mem x σ) (Category.id_comp _).symm
      rw [← hl]
      exact hm _ trivial
    · obtain ⟨l, hl, -, hm⟩ := key (H _ (.tetrahedron (σ ≫ Z.obj.hom.hom) hT fun e _ ↦ hσ e)) σ
        (by
          rintro _ ⟨x, rfl⟩
          exact Z.obj.left.const_comp_mem x σ) (Category.id_comp _).symm
      rw [← hl]
      exact hm _ trivial
    · obtain ⟨l, hl, hl', hm⟩ := key (H _ (.edge e fun k _ ↦ by
          obtain rfl | ⟨y, rfl⟩ := edge_of_stdSimplex_one k
          · rwa [Category.id_comp]
          · rw [SSet.const_comp]
            exact hp.const_mem _)) x (fun k _ ↦ by
            rw [show k = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
              stdSimplex.isTerminalObj₀.hom_ext _ _]
            exact Z.obj.left.const_comp_mem _ x) hx
      exact ⟨l, by simpa using hm (𝟙 _) trivial, hl, hl'⟩
    · obtain ⟨l, hl, hl', hm⟩ := key (H _ (.cone α fun k _ ↦ (hp.2.2 α).1 k)) s₀
        (fun e _ ↦ hs e) hs'
      exact ⟨l, hl, hl', fun e ↦ hm e trivial⟩
    · have hb : stdSimplexInitialEdge (n + 1) ≫ b ∈ MS := by
        obtain ⟨e, he⟩ := exists_horn_initialEdge.{u} n
        rw [← he, Category.assoc, ← hab, ← Category.assoc]
        exact Z.property _ (ha e he)
      obtain ⟨l, hl, hl', -⟩ := key (H _ (.outerHorn n b hT
        (MarkedOver.comp_mem_of_mem_ofEdges hp.const_mem (by rintro _ rfl; exact hb)))) a
          (comp_mem_of_comap Λ[n + 2, 0].ι ha) hab
      exact ⟨l, hl, hl'⟩
    · refine (innerFibration_iff _).2 ?_
      rintro _ _ _ ⟨k, h₀, hn⟩
      refine ⟨fun {a b} sq ↦ ?_⟩
      obtain ⟨l, hl, hl', -⟩ := key (H _ (.innerHorn _ k h₀ hn b (by
        rintro _ ⟨x, rfl⟩
        rw [SSet.const_comp]
        exact hp.const_mem _))) a (by
          rintro _ ⟨x, rfl⟩
          exact Z.obj.left.const_comp_mem x a) sq.w
      exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩
    · obtain ⟨l, hl, hl', -⟩ := key (H _ (.join n α b hb
        (MarkedOver.comp_mem_of_mem_ofEdges hp.const_mem (by
          rintro _ ⟨e, rfl⟩
          rw [Category.assoc, hb]
          exact (hp.2.2 α).1 e)))) a (by
            have : Mono ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι) :=
              simplicialJoin_map_mono ∂Δ[n + 1].ι (𝟙 (K α))
            refine comp_mem_of_comap ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι) ?_
            rintro e ⟨k, hk⟩
            have h : e = k ≫ boundaryCone n (K α) := by
              rw [← cancel_mono ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι), ← hk,
                Category.assoc, boundaryCone_map_ι]
            rw [h, Category.assoc]
            exact ha k) hab
      exact ⟨l, hl, hl'⟩
  · intro H
    rintro _ _ _ (⟨b, hT, hb⟩ | ⟨b, hT, hb⟩ | ⟨b, hb⟩ | ⟨α, hb⟩ | ⟨n, b, hT, hb⟩ |
      ⟨n, k, h₀, hn, b, hb⟩ | ⟨n, α, b, h, hb⟩) <;>
      refine (hasLiftingProperty_cell_iff _ _ hb).2 fun a ha hab ↦ ?_
    · have hab : a ≫ Z.obj.hom.hom = b := hab.trans (Category.id_comp _)
      exact ⟨a, Category.id_comp _, hab, fun e _ ↦ H.triangle a (hab ▸ hT)
        (fun e ↦ hab ▸ hb e trivial) (ha _ (.inl ⟨horn.ι 1 2 (by decide), horn.ι_ι _ _ _⟩))
          (ha _ (.inl ⟨horn.ι 1 0 (by decide), horn.ι_ι _ _ _⟩)) e⟩
    · have hab : a ≫ Z.obj.hom.hom = b := hab.trans (Category.id_comp _)
      exact ⟨a, Category.id_comp _, hab, fun e _ ↦ H.tetrahedron a
        (fun e ↦ hab ▸ hb e trivial) (fun τ ↦ hab ▸ hT τ) e⟩
    · obtain ⟨l, hm, hl, hl'⟩ := H.edge a b (Category.id_comp b ▸ hb (𝟙 _) trivial) hab
      refine ⟨l, hl, hl', fun k _ ↦ ?_⟩
      obtain rfl | ⟨y, rfl⟩ := edge_of_stdSimplex_one k
      · rwa [Category.id_comp]
      · exact Z.obj.left.const_comp_mem y l
    · obtain ⟨l, hl, hl', hm⟩ := H.cone α a (fun e ↦ ha e trivial) hab
      exact ⟨l, hl, hl', fun e _ ↦ hm e⟩
    · obtain ⟨l, hl, hl'⟩ := H.outerHorn n a b hab hT fun e he ↦ ha e (.inl he)
      refine ⟨l, hl, hl', fun e he ↦ (ofEdgesLift _ Z.obj.left l ?_).map_mem he⟩
      rintro _ rfl
      obtain ⟨e, he⟩ := exists_horn_initialEdge.{u} n
      rw [← he, Category.assoc, hl]
      exact ha e (.inl he)
    · have := H.innerHorn
      have sq : CommSq a (horn n k).ι Z.obj.hom.hom b := ⟨hab⟩
      have : HasLiftingProperty (horn n k).ι Z.obj.hom.hom :=
        mem_innerFibrations _ _ (horn_ι_mem_innerHornInclusions h₀ hn)
      refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact Z.obj.left.const_comp_mem x _
    · obtain ⟨l, hl, hl'⟩ := H.join n α a b hab h fun e ↦ by
        rw [← Category.assoc]
        refine ha _ (.inl ⟨e, ?_⟩)
        exact (congrArg (e ≫ ·) (boundaryCone_map_ι n (K α)).symm).trans (Category.assoc _ _ _).symm
      refine ⟨l, hl, hl', fun e he ↦ (ofEdgesLift _ Z.obj.left l ?_).map_mem he⟩
      rintro _ ⟨e, rfl⟩
      dsimp only
      have h : lastVertexCone (n + 1) (K α) ≫ l = boundaryCone n (K α) ≫ a := by
        rw [← boundaryCone_map_ι, Category.assoc]
        exact congrArg (_ ≫ ·) hl
      rw [Category.assoc, h, ← Category.assoc]
      refine ha _ (.inl ⟨e, ?_⟩)
      exact (congrArg (e ≫ ·) (boundaryCone_map_ι n (K α)).symm).trans (Category.assoc _ _ _).symm

/-! ### Triangles -/

/-- A map from a triangle to a simplicial set that belongs to `T` sends all triangles into `T`. -/
private theorem comp_mem_of_mem (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    {σ : (Δ[2] : SSet.{u}) ⟶ S} (hσ : σ ∈ T) (τ : (Δ[2] : SSet.{u}) ⟶ Δ[2]) : τ ≫ σ ∈ T := by
  by_cases h : SSet.yonedaEquiv τ ∈ (Δ[2] : SSet.{u}).degenerate 2
  · refine hT _ ?_
    rw [SSet.yonedaEquiv_comp]
    exact SSet.degenerate_app_apply h σ
  · have h : Mono (stdSimplex.objEquiv (SSet.yonedaEquiv τ)) :=
      (stdSimplex.mem_nonDegenerate_iff_mono _).1 h
    have h := SimplexCategory.eq_id_of_mono (stdSimplex.objEquiv (SSet.yonedaEquiv τ))
    have : τ = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      exact h
    rwa [this, Category.id_comp]

/-- A triangle that factors through an edge is degenerate. -/
private theorem comp_mem_of_edge (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    (e : (Δ[1] : SSet.{u}) ⟶ S) (τ : (Δ[2] : SSet.{u}) ⟶ Δ[1]) : τ ≫ e ∈ T := by
  refine hT _ ?_
  rw [SSet.yonedaEquiv_comp]
  refine SSet.degenerate_app_apply ?_ e
  rw [SSet.degenerate_eq_univ_of_hasDimensionLT _ 2 2 le_rfl]
  trivial

/-- Let `σ` be a triangle with coCartesian first edge, in the base change along its image. Then the
last edge is locally coCartesian if and only if the long edge is. -/
private theorem isLocallyCocartesianEdge_triangle_iff {X : SSet.{u}} {f : X ⟶ S} [InnerFibration f]
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsCocartesianEdgeOver f (σ ≫ f) (stdSimplex.δ 2 ≫ σ) (stdSimplex.δ 2)) :
    IsLocallyCocartesianEdge f (stdSimplex.δ 0 ≫ σ) ↔
      IsLocallyCocartesianEdge f (stdSimplex.δ 1 ≫ σ) := by
  let τ : Δ[2] ⟶ pullback f (σ ≫ f) := pullback.lift σ (𝟙 _) (Category.id_comp _).symm
  have hτ : τ ≫ pullback.fst f (σ ≫ f) = σ := pullback.lift_fst _ _ _
  have hτ' : τ ≫ pullback.snd f (σ ≫ f) = 𝟙 _ := pullback.lift_snd _ _ _
  have key := isLocallyCocartesianEdge_last_iff_long (pullback.snd f (σ ≫ f)) τ (by
    rw [← isCocartesianEdgeOver_fst_snd_iff, Category.assoc, Category.assoc, hτ, hτ',
      Category.comp_id]
    exact h)
  rwa [isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback f (σ ≫ f)),
    isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback f (σ ≫ f)),
    Category.assoc, Category.assoc, hτ] at key

/-- In an object with a coCartesian marking let `σ` be a triangle over `T` whose first edge is
marked and whose edges lie over `MS`. The last edge is marked if and only if the long edge is. -/
private theorem marked_last_iff_long {X : MarkedSSetOver S} (h : HasCocartesianMarking MS T X)
    (σ : Δ[2] ⟶ X.left.obj) (hT : σ ≫ X.hom.hom ∈ T) (hσ : ∀ e, e ≫ σ ≫ X.hom.hom ∈ MS)
    (h₂ : stdSimplex.δ 2 ≫ σ ∈ X.left.marked) :
    stdSimplex.δ 0 ≫ σ ∈ X.left.marked ↔ stdSimplex.δ 1 ≫ σ ∈ X.left.marked := by
  have := h.1
  have h₂ := h.2.2.2 _ h₂ _ hT (Category.assoc _ _ _)
  rw [h.marked_eq]
  simp only [Set.mem_ofPred_eq, Category.assoc, hσ, true_and]
  exact isLocallyCocartesianEdge_triangle_iff σ h₂

/-- All edges of a triangle are marked if its three sides are. -/
private theorem marked_of_sides {X : MarkedSSet.{u}} (σ : Δ[2] ⟶ X.obj)
    (h : ∀ i : Fin 3, stdSimplex.δ i ≫ σ ∈ X.marked) (e : Δ[1] ⟶ Δ[2]) : e ≫ σ ∈ X.marked := by
  obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := edge_cases e
  · exact X.const_comp_mem x σ
  · exact h i

/-- Let `b : B ⟶ S` send edges into `MS` and triangles into `T`. A map `s` over `b` to an object
with a coCartesian marking sends all edges to marked edges if and only if it sends all edges to
coCartesian edges of the base change along `b`. -/
private theorem forall_marked_iff {X : MarkedSSetOver S} (h : HasCocartesianMarking MS T X)
    {B : SSet.{u}} {b : B ⟶ S} (h₁ : ∀ e, e ≫ b ∈ MS) (h₂ : ∀ σ, σ ≫ b ∈ T)
    {s : B ⟶ X.left.obj} (hs : s ≫ X.hom.hom = b) :
    (∀ e, e ≫ s ∈ X.left.marked) ↔ ∀ e, IsCocartesianEdgeOver X.hom.hom b (e ≫ s) e := by
  refine forall_congr' fun e ↦ ?_
  have he : (e ≫ s) ≫ X.hom.hom = e ≫ b := by rw [Category.assoc, hs]
  rw [h.marked_eq]
  refine ⟨fun he' ↦ .of_isLocallyCocartesianEdge (h.isCocartesianFibration_pullback_snd b h₁ h₂)
    he he'.2, fun he' ↦ ⟨he ▸ h₁ e, he'.isLocallyCocartesianEdge⟩⟩

/-! ### Tetrahedra -/

/-- An inner fibration has a filler for three faces of a tetrahedron that contain the third
vertex. -/
private theorem exists_tetrahedron {X : SSet.{u}} (f : X ⟶ S) [InnerFibration f]
    {σ₀ σ₁ σ₃ : (Δ[2] : SSet.{u}) ⟶ X} (h₀₂ : stdSimplex.δ 2 ≫ σ₁ = stdSimplex.δ 1 ≫ σ₃)
    (h₁₂ : stdSimplex.δ 2 ≫ σ₀ = stdSimplex.δ 0 ≫ σ₃)
    (h₂₃ : stdSimplex.δ 0 ≫ σ₀ = stdSimplex.δ 0 ≫ σ₁) (b : Δ[3] ⟶ S)
    (h₀ : σ₀ ≫ f = stdSimplex.δ 0 ≫ b) (h₁ : σ₁ ≫ f = stdSimplex.δ 1 ≫ b)
    (h₃ : σ₃ ≫ f = stdSimplex.δ 3 ≫ b) :
    ∃ l : Δ[3] ⟶ X, stdSimplex.δ 0 ≫ l = σ₀ ∧ stdSimplex.δ 1 ≫ l = σ₁ ∧
      stdSimplex.δ 3 ≫ l = σ₃ ∧ l ≫ f = b := by
  let d := horn₃₂.desc σ₀ σ₁ σ₃ h₀₂ h₁₂ h₂₃
  have hd₀ : horn₃₂.ι₀ ≫ d = σ₀ := horn₃₂.ι₀_desc _ _ _ _ _ _
  have hd₁ : horn₃₂.ι₁ ≫ d = σ₁ := horn₃₂.ι₁_desc _ _ _ _ _ _
  have hd₃ : horn₃₂.ι₃ ≫ d = σ₃ := horn₃₂.ι₃_desc _ _ _ _ _ _
  have sq : CommSq d (horn 3 2).ι f b := ⟨by
    apply horn.hom_ext'
    intro i hi
    fin_cases i
    · change horn₃₂.ι₀ ≫ d ≫ f = horn₃₂.ι₀ ≫ Λ[3, 2].ι ≫ b
      rw [reassoc_of% hd₀, h₀, horn.ι_ι_assoc]
    · change horn₃₂.ι₁ ≫ d ≫ f = horn₃₂.ι₁ ≫ Λ[3, 2].ι ≫ b
      rw [reassoc_of% hd₁, h₁, horn.ι_ι_assoc]
    · exact absurd rfl hi
    · change horn₃₂.ι₃ ≫ d ≫ f = horn₃₂.ι₃ ≫ Λ[3, 2].ι ≫ b
      rw [reassoc_of% hd₃, h₃, horn.ι_ι_assoc]⟩
  have : HasLiftingProperty (horn 3 2).ι f :=
    mem_innerFibrations _ _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · rw [← hd₀, ← horn.ι_ι (2 : Fin 4) 0 (by decide), Category.assoc, sq.fac_left]
  · rw [← hd₁, ← horn.ι_ι (2 : Fin 4) 1 (by decide), Category.assoc, sq.fac_left]
  · rw [← hd₃, ← horn.ι_ι (2 : Fin 4) 3 (by decide), Category.assoc, sq.fac_left]

/-- The quotient map from the tetrahedron to `collapsedTetrahedron`. -/
private noncomputable def toCollapsed : (Δ[3] : SSet.{u}) ⟶ collapsedTetrahedron :=
  pushout.inr _ _ ≫ pushout.inl _ _

private theorem exists_comp_toCollapsed (e : (Δ[1] : SSet.{u}) ⟶ collapsedTetrahedron) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ Δ[3], e' ≫ toCollapsed = e := by
  have : Epi (toCollapsed.{u}) := by
    have : Epi (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :=
      (SplitEpi.mk (stdSimplex.δ 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)).epi
    exact epi_comp _ _
  obtain ⟨x, hx⟩ := (epi_iff_surjective _).1 (((NatTrans.epi_iff_epi_app _).1 this) (op ⦋1⦌))
    (SSet.yonedaEquiv e)
  refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hx

private theorem edge_toCollapsed :
    (∃ y, SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 3 0 2 (by decide)) ≫ toCollapsed =
      SSet.const y) ∧
    ∃ y, SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 3 1 3 (by decide)) ≫ toCollapsed =
      SSet.const y := by
  have h (x : (Δ[0] : SSet.{u}) ⟶ collapsedTetrahedron) :
      ∃ y, stdSimplex.σ 0 ≫ x = (SSet.const y : Δ[1] ⟶ _) := by
    refine ⟨x.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    rw [show (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.isTerminalObj₀.hom_ext _ _,
      SSet.const_comp]
  constructor
  · obtain ⟨y, hy⟩ := h (pushout.inl _ _ ≫ pushout.inl _ _)
    refine ⟨y, hy ▸ ?_⟩
    exact (pushout.condition_assoc _).symm
  · obtain ⟨y, hy⟩ := h (pushout.inr _ _)
    refine ⟨y, hy ▸ ?_⟩
    exact (Category.assoc _ _ _).symm.trans pushout.condition

/-- The edge of a tetrahedron with two given vertices. -/
private def edge₃ (a b : Fin 4) (h : a ≤ b) : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  SSet.yonedaEquiv.symm (stdSimplex.edge 3 a b h)

private theorem δ_comp_δ_eq_edge₃ (i : Fin 3) (j : Fin 4) (a b : Fin 4) (h : a ≤ b)
    (h₀ : j.succAbove (i.succAbove 0) = a) (h₁ : j.succAbove (i.succAbove 1) = b) :
    stdSimplex.δ i ≫ stdSimplex.δ j = edge₃.{u} a b h := by
  apply SSet.yonedaEquiv.injective
  rw [edge₃, Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro k
  fin_cases k
  · exact h₀
  · exact h₁

/-- In an object with a coCartesian marking let `s` be a tetrahedron with edges over `MS` and
triangles over `T`. If the edges from 0 to 2 and from 1 to 3 are constant, then the edge from 2 to 3
is marked. -/
private theorem marked_edge₂₃ {X : MarkedSSetOver S} (h : HasCocartesianMarking MS T X)
    (s : Δ[3] ⟶ X.left.obj) (hMS : ∀ e, e ≫ s ≫ X.hom.hom ∈ MS)
    (hT : ∀ τ, τ ≫ s ≫ X.hom.hom ∈ T) {y z : X.left.obj _⦋0⦌}
    (hy : edge₃ 0 2 (by decide) ≫ s = SSet.const y)
    (hz : edge₃ 1 3 (by decide) ≫ s = SSet.const z) :
    edge₃ 2 3 (by decide) ≫ s ∈ X.left.marked := by
  have := h.1
  have hq := h.isCocartesianFibration_pullback_snd _ hMS hT
  let q := pullback.snd X.hom.hom (s ≫ X.hom.hom)
  let t : Δ[3] ⟶ pullback X.hom.hom (s ≫ X.hom.hom) :=
    pullback.lift s (𝟙 _) (Category.id_comp _).symm
  have ht : t ≫ pullback.fst _ _ = s := pullback.lift_fst _ _ _
  have ht' : t ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have : (pullback X.hom.hom (s ≫ X.hom.hom)).Quasicategory := quasicategory_of_innerFibration q
  have key (e : (Δ[1] : SSet.{u}) ⟶ Δ[3]) : IsCocartesianEdge q (e ≫ t) ↔
      IsCocartesianEdgeOver X.hom.hom (s ≫ X.hom.hom) (e ≫ s) e := by
    rw [← isCocartesianEdgeOver_fst_snd_iff, Category.assoc, Category.assoc, ht]
    exact iff_of_eq (congrArg _ ((congrArg (e ≫ ·) ht').trans (Category.comp_id e)))
  have hc (e : (Δ[1] : SSet.{u}) ⟶ Δ[3]) {x : X.left.obj _⦋0⦌} (hx : e ≫ s = SSet.const x) :
      IsCocartesianEdge q (e ≫ t) :=
    (key e).2 (.of_isLocallyCocartesianEdge hq (Category.assoc _ _ _)
      (hx ▸ isLocallyCocartesianEdge_const X.hom.hom x))
  have H := isCocartesianEdge_last_of_long_of_long hq (σ := stdSimplex.δ 3 ≫ t)
    (τ := stdSimplex.δ 0 ≫ t) (by
      rw [← Category.assoc, ← Category.assoc, δ_comp_δ_eq_edge₃ 0 3 1 2 (by decide) rfl rfl,
        δ_comp_δ_eq_edge₃ 2 0 1 2 (by decide) rfl rfl])
    (by rw [← Category.assoc, δ_comp_δ_eq_edge₃ 1 3 0 2 (by decide) rfl rfl]; exact hc _ hy)
    (by rw [← Category.assoc, δ_comp_δ_eq_edge₃ 1 0 1 3 (by decide) rfl rfl]; exact hc _ hz)
  rw [← Category.assoc, δ_comp_δ_eq_edge₃ 0 0 2 3 (by decide) rfl rfl, key] at H
  rw [h.marked_eq]
  exact ⟨by rw [Category.assoc]; exact hMS _, H.isLocallyCocartesianEdge⟩

/-- Equalities of maps between simplices can be checked in the simplex category. -/
private theorem stdSimplex_comp_eq {a b c d : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ d}
    {g' : d ⟶ c} (h : f ≫ g = f' ≫ g') : stdSimplex.{u}.map f ≫ stdSimplex.map g =
      stdSimplex.map f' ≫ stdSimplex.map g' := by
  rw [← stdSimplex.map_comp, h, stdSimplex.map_comp]

private theorem stdSimplex_comp_eq_id {a b : SimplexCategory} {f : a ⟶ b} {g : b ⟶ a}
    (h : f ≫ g = 𝟙 a) : stdSimplex.{u}.map f ≫ stdSimplex.map g = 𝟙 _ := by
  rw [← stdSimplex.map_comp, h]
  exact stdSimplex.map_id _

/-- Let `e` be an edge that is coCartesian in the base change along a triangle `b`. Every edge with
the same source over the long edge of `b` is the long edge of a triangle over `b` with first edge
`e`. -/
private theorem exists_triangle {X : SSet.{u}} {f : X ⟶ S} [InnerFibration f]
    {b : (Δ[2] : SSet.{u}) ⟶ S} {e d : (Δ[1] : SSet.{u}) ⟶ X}
    (he : IsCocartesianEdgeOver f b e (stdSimplex.δ 2))
    (h : stdSimplex.δ 1 ≫ e = stdSimplex.δ 1 ≫ d)
    (hd : d ≫ f = stdSimplex.δ 1 ≫ b) :
    ∃ σ : Δ[2] ⟶ X, stdSimplex.δ 2 ≫ σ = e ∧ stdSimplex.δ 1 ≫ σ = d ∧ σ ≫ f = b := by
  have hT : SSet.yonedaEquiv.symm (stdSimplex.triangle (0 : Fin 3) 1 (Fin.last _) (by simp)
      (Fin.le_last _)) = 𝟙 (Δ[2] : SSet.{u}) :=
    SSet.yonedaEquiv.symm_apply_eq.2 (stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl)
  let H := horn₂₀.isPushout.{u}
  let a := H.desc e d h
  have ha : horn₂₀.ι₀₁ ≫ a = e := H.inl_desc _ _ _
  have ha' : horn₂₀.ι₀₂ ≫ a = d := H.inr_desc _ _ _
  obtain ⟨l, hl, hl'⟩ := exists_lift_horn_of_isCocartesianEdgeOver (n := 0) (d := a) (c := b) (by
    apply H.hom_ext
    · rw [reassoc_of% ha, horn.ι_ι_assoc, he.choose]
    · rw [reassoc_of% ha', horn.ι_ι_assoc, hd]) (e := horn₂₀.ι₀₁) (by
      rw [hT, Category.comp_id, horn.ι_ι]) (by rw [hT, Category.id_comp, ha]; exact he)
  refine ⟨l, ?_, ?_, hl'⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hl, ha]
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hl, ha']

/-- In an object with a coCartesian marking let `σ` be a triangle with edges over `MS` and image in
`T`. If its last edge is constant and its long edge is marked, then its first edge is marked. -/
private theorem marked_first_of_long {X : MarkedSSetOver S} (h : HasCocartesianMarking MS T X)
    (hdT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    (σ : Δ[2] ⟶ X.left.obj) (hMS : ∀ e, e ≫ σ ≫ X.hom.hom ∈ MS) (hT : σ ≫ X.hom.hom ∈ T)
    {z : X.left.obj _⦋0⦌} (hz : stdSimplex.δ 0 ≫ σ = SSet.const z)
    (hσ : stdSimplex.δ 1 ≫ σ ∈ X.left.marked) : stdSimplex.δ 2 ≫ σ ∈ X.left.marked := by
  have := h.1
  obtain ⟨e, he, he', hm⟩ := (isCocartesianFibration_pullback_snd_iff X.hom.hom _).1
    (h.2.1 _ (hMS (stdSimplex.δ 2))) (stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ σ)
      (by simp only [Category.assoc])
  have hm : e ∈ X.left.marked := by
    rw [h.marked_eq]
    exact ⟨he' ▸ hMS _, hm⟩
  have i₁ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₂ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₃ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) :=
    stdSimplex_comp_eq (by decide)
  have i₄ : stdSimplex.δ 0 ≫ stdSimplex.δ 2 = stdSimplex.δ 1 ≫ (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) :=
    stdSimplex_comp_eq (by decide)
  have i₅ : stdSimplex.δ 0 ≫ stdSimplex.δ 1 = stdSimplex.δ 0 ≫ (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) :=
    stdSimplex_comp_eq (by decide)
  have i₆ : stdSimplex.σ 1 ≫ stdSimplex.σ 0 = stdSimplex.σ 0 ≫ (stdSimplex.σ 0 : Δ[1] ⟶ Δ[0]) :=
    stdSimplex_comp_eq (by decide)
  have i₇ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) :=
    stdSimplex_comp_eq (by decide)
  have i₈ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[2] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₉ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[2] : SSet.{u}) :=
    stdSimplex_comp_eq_id (by decide)
  have i₁₀ : stdSimplex.δ 3 ≫ stdSimplex.σ 1 = stdSimplex.σ 1 ≫ (stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) :=
    stdSimplex_comp_eq (by decide)
  have i₁₁ : stdSimplex.δ 2 ≫ stdSimplex.δ 2 = stdSimplex.δ 2 ≫ (stdSimplex.δ 3 : Δ[2] ⟶ Δ[3]) :=
    stdSimplex_comp_eq (by decide)
  have i₁₂ : stdSimplex.δ 0 ≫ stdSimplex.δ 2 = stdSimplex.δ 1 ≫ (stdSimplex.δ 0 : Δ[2] ⟶ Δ[3]) :=
    stdSimplex_comp_eq (by decide)
  have i₁₃ : stdSimplex.δ 1 ≫ stdSimplex.δ 2 = stdSimplex.δ 1 ≫ (stdSimplex.δ 1 : Δ[2] ⟶ Δ[3]) :=
    stdSimplex_comp_eq (by decide)
  -- A triangle `θ` with first edge `e` and long edge `δ 2 ≫ σ` over a degenerate triangle.
  obtain ⟨θ, hθ₂, hθ₁, hθ⟩ := exists_triangle (b := stdSimplex.σ 1 ≫ stdSimplex.δ 2 ≫
    σ ≫ X.hom.hom) (e := e) (d := stdSimplex.δ 2 ≫ σ)
    (h.2.2.2 _ hm _ (comp_mem_of_edge hdT _ _) (by rw [he', reassoc_of% i₁])) he (by
      rw [reassoc_of% i₂, Category.assoc])
  have hz' : stdSimplex.δ 0 ≫ σ = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ := by
    rw [hz, SSet.comp_const, SSet.comp_const]
  have hzf : stdSimplex.δ 0 ≫ σ ≫ X.hom.hom =
      stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ ≫ X.hom.hom := by
    simpa only [Category.assoc] using congrArg (· ≫ X.hom.hom) hz'
  obtain ⟨l, hl₀, hl₁, hl₃, hl⟩ := exists_tetrahedron X.hom.hom
    (σ₀ := stdSimplex.σ 1 ≫ stdSimplex.δ 0 ≫ θ) (σ₁ := σ) (σ₃ := θ) hθ₁.symm
    (by rw [reassoc_of% i₁]) (by rw [reassoc_of% i₃, ← reassoc_of% i₅, hθ₁, reassoc_of% i₄, ← hz'])
    (stdSimplex.σ 1 ≫ σ ≫ X.hom.hom)
    (by rw [Category.assoc, Category.assoc, hθ, reassoc_of% i₃, reassoc_of% i₆, reassoc_of% i₄,
      reassoc_of% i₇, ← hzf])
    (by rw [reassoc_of% i₈]) (by rw [hθ, reassoc_of% i₁₀])
  have hv : stdSimplex.δ 0 ≫ θ ∈ X.left.marked := by
    have hlb : (stdSimplex.δ 2 ≫ l) ≫ X.hom.hom = σ ≫ X.hom.hom := by
      rw [Category.assoc, hl, reassoc_of% i₉]
    have h₂ : stdSimplex.δ 2 ≫ stdSimplex.δ 2 ≫ l = e := by rw [reassoc_of% i₁₁, hl₃, hθ₂]
    have h₁ : stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ l = stdSimplex.δ 1 ≫ σ := by
      rw [reassoc_of% i₁₃, hl₁]
    have h₀ : stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ l = stdSimplex.δ 0 ≫ θ := by
      rw [reassoc_of% i₁₂, hl₀, reassoc_of% i₂]
    rw [← h₀]
    exact (marked_last_iff_long h _ (hlb ▸ hT) (hlb ▸ hMS) (h₂ ▸ hm)).2 (h₁ ▸ hσ)
  rw [← hθ₁]
  refine (marked_last_iff_long h θ (hθ ▸ comp_mem_of_edge hdT _ _) (fun k ↦ ?_) (hθ₂ ▸ hm)).1 hv
  rw [hθ, ← Category.assoc, ← Category.assoc]
  exact hMS _

/-- In an object with a coCartesian marking a map from `collapsedTetrahedron` over `MS` and `T`
sends all edges to marked edges. -/
private theorem marked_collapsedTetrahedron {X : MarkedSSetOver S}
    (h : HasCocartesianMarking MS T X)
    (hdT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    (φ : collapsedTetrahedron ⟶ X.left.obj) (hMS : ∀ e, e ≫ φ ≫ X.hom.hom ∈ MS)
    (hT : ∀ τ, τ ≫ φ ≫ X.hom.hom ∈ T) (e : Δ[1] ⟶ collapsedTetrahedron) :
    e ≫ φ ∈ X.left.marked := by
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := edge_toCollapsed.{u}
  let s : Δ[3] ⟶ X.left.obj := toCollapsed ≫ φ
  have hy : edge₃ 0 2 (by decide) ≫ s = SSet.const (φ.app _ y) := by
    rw [← SSet.const_comp, ← hy]; rfl
  have hz : edge₃ 1 3 (by decide) ≫ s = SSet.const (φ.app _ z) := by
    rw [← SSet.const_comp, ← hz]; rfl
  have hMS' (k : Δ[1] ⟶ Δ[3]) : k ≫ s ≫ X.hom.hom ∈ MS := by
    have := hMS (k ≫ toCollapsed)
    simpa only [s, Category.assoc] using this
  have hT' (k : Δ[2] ⟶ Δ[3]) : k ≫ s ≫ X.hom.hom ∈ T := by
    have := hT (k ≫ toCollapsed)
    simpa only [s, Category.assoc] using this
  have face (j : Fin 4) := marked_last_iff_long h (stdSimplex.δ j ≫ s)
    (by rw [Category.assoc]; exact hT' _) (fun k ↦ by
      rw [Category.assoc, ← Category.assoc]; exact hMS' _)
  simp only [← Category.assoc] at face
  have m₀₂ : edge₃ 0 2 (by decide) ≫ s ∈ X.left.marked := hy ▸ X.left.const_mem _
  have m₁₃ : edge₃ 1 3 (by decide) ≫ s ∈ X.left.marked := hz ▸ X.left.const_mem _
  have m₂₃ := marked_edge₂₃ h s hMS' hT' hy hz
  have m₀₃ : edge₃ 0 3 (by decide) ≫ s ∈ X.left.marked := by
    have := face 1
    rw [δ_comp_δ_eq_edge₃ 2 1 0 2 (by decide) rfl rfl,
      δ_comp_δ_eq_edge₃ 0 1 2 3 (by decide) rfl rfl,
      δ_comp_δ_eq_edge₃ 1 1 0 3 (by decide) rfl rfl] at this
    exact (this m₀₂).1 m₂₃
  have m₀₁ : edge₃ 0 1 (by decide) ≫ s ∈ X.left.marked := by
    have := marked_first_of_long h hdT (stdSimplex.δ 2 ≫ s) (fun k ↦ by
      rw [Category.assoc, ← Category.assoc]; exact hMS' _) (by rw [Category.assoc]; exact hT' _)
      (z := φ.app _ z) (by
        rw [← Category.assoc, δ_comp_δ_eq_edge₃ 0 2 1 3 (by decide) rfl rfl, hz]) (by
        rwa [← Category.assoc, δ_comp_δ_eq_edge₃ 1 2 0 3 (by decide) rfl rfl])
    rwa [← Category.assoc, δ_comp_δ_eq_edge₃ 2 2 0 1 (by decide) rfl rfl] at this
  have m₁₂ : edge₃ 1 2 (by decide) ≫ s ∈ X.left.marked := by
    have := face 3
    rw [δ_comp_δ_eq_edge₃ 2 3 0 1 (by decide) rfl rfl,
      δ_comp_δ_eq_edge₃ 0 3 1 2 (by decide) rfl rfl,
      δ_comp_δ_eq_edge₃ 1 3 0 2 (by decide) rfl rfl] at this
    exact (this m₀₁).2 m₀₂
  obtain ⟨e, rfl⟩ := exists_comp_toCollapsed e
  rw [Category.assoc]
  change e ≫ s ∈ _
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_edge e
  obtain rfl | hab' := eq_or_ne a b
  · rw [edge_self]
    exact X.left.const_comp_mem _ s
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
        (a = 2 ∧ b = 3) := by decide +revert
  exacts [m₀₁, m₀₂, m₀₃, m₁₂, m₁₃, m₂₃]

/-! ### Fibered objects are local -/

/-- The extension property for coCartesian sections over the cones of the pattern. -/
private def ExtendsSections (p : ∀ α, simplicialLeftCone (K α) ⟶ S) (X : MarkedSSetOver S) : Prop :=
  ∀ α, ∀ s₀ : K α ⟶ X.left.obj, s₀ ≫ X.hom.hom = simplicialLeftConeDiagram.app (K α) ≫ p α →
    (∀ e, IsCocartesianEdgeOver X.hom.hom (simplicialLeftConeDiagram.app (K α) ≫ p α) (e ≫ s₀) e) →
      ∃ s : simplicialLeftCone (K α) ⟶ X.left.obj, s ≫ X.hom.hom = p α ∧
        (∀ e, IsCocartesianEdgeOver X.hom.hom (p α) (e ≫ s) e) ∧
          simplicialLeftConeDiagram.app (K α) ≫ s = s₀

private theorem hasPatternLifts_of_hasCocartesianMarking (hp : IsCategoricalPattern S MS T K p)
    {X : MarkedSSetOver S} (h : HasCocartesianMarking MS T X)
    (hl : ∀ α, CocartesianSectionsAreLimits X.hom.hom (p α)) (he : ExtendsSections p X) :
    HasPatternLifts MS T p X where
  triangle σ hT hσ h₂ h₀ e := by
    refine marked_of_sides σ (fun i ↦ ?_) e
    fin_cases i
    · exact h₀
    · exact (marked_last_iff_long h σ hT hσ h₂).1 h₀
    · exact h₂
  tetrahedron σ hσ hT e := marked_collapsedTetrahedron h hp.2.1 σ hσ hT e
  edge x e hMS hx := by
    have := h.1
    obtain ⟨e', h₁, h₂, h₃⟩ := (isCocartesianFibration_pullback_snd_iff X.hom.hom e).1
      (h.2.1 e hMS) x hx
    refine ⟨e', ?_, h₁, h₂⟩
    rw [h.marked_eq]
    exact ⟨h₂ ▸ hMS, h₃⟩
  cone α s₀ hs hs' := by
    obtain ⟨s, h₁, h₂, h₃⟩ := he α s₀ hs' ((forall_marked_iff h
      (fun e ↦ by rw [← Category.assoc]; exact (hp.2.2 α).1 _)
      (fun e ↦ by rw [← Category.assoc]; exact (hp.2.2 α).2 _) hs').1 hs)
    exact ⟨s, h₃, h₁, (forall_marked_iff h (hp.2.2 α).1 (hp.2.2 α).2 h₁).2 h₂⟩
  outerHorn n a b hab hT ha := by
    have := h.1
    obtain ⟨e, he⟩ := exists_horn_initialEdge.{u} n
    have hi : stdSimplexInitialEdge (n + 1) = stdSimplex.δ 2 ≫ stdSimplexOuterTriangle.{u} n := by
      rw [stdSimplexInitialEdge_eq, Equiv.symm_apply_eq]
      apply stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    exact exists_lift_horn_of_isCocartesianEdgeOver hab (he.trans hi)
      (h.2.2.2 _ (ha e he) _ hT (by
        rw [Category.assoc, hab, reassoc_of% he, hi, Category.assoc]))
  innerHorn := h.1
  join n α a b hab hb ha := by
    have hs : (boundaryCone n (K α) ≫ a) ≫ X.hom.hom = p α := by
      rw [Category.assoc, hab, ← hb, ← boundaryCone_map_ι, Category.assoc]
    exact (isRelativeLimitDiagram_iff_boundary_join _ _).1 (hl α _ hs
      ((forall_marked_iff h (hp.2.2 α).1 (hp.2.2 α).2 hs).1 ha)) n a b hab rfl

/-! ### Local objects are fibered -/

namespace HasPatternLifts

variable {X : MarkedSSetOver S}

/-- A marked edge is coCartesian in the base change along every map that sends triangles
into `T`. -/
private theorem isCocartesianEdgeOver (H : HasPatternLifts MS T p X) {B : SSet.{u}} {b : B ⟶ S}
    (hb : ∀ τ, τ ≫ b ∈ T) {e : Δ[1] ⟶ X.left.obj} (he : e ∈ X.left.marked) {k : Δ[1] ⟶ B}
    (w : e ≫ X.hom.hom = k ≫ b) : IsCocartesianEdgeOver X.hom.hom b e k := by
  refine ⟨w, (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2 fun n d c sq hd ↦ ?_⟩
  have hi : stdSimplexInitialEdge (0 + n + 1) =
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n ≫
        (horn (0 + n + 2) 0).ι := by
    rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, stdSimplexInitialEdge_eq,
      Equiv.symm_apply_eq]
    apply stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  obtain ⟨l, hl, hl'⟩ := H.outerHorn (0 + n) (d ≫ pullback.fst _ _) (c ≫ b)
    (by rw [Category.assoc, pullback.condition, reassoc_of% sq.w])
    (by rw [← Category.assoc]; exact hb _) (fun e' he' ↦ by
      have : e' = LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n := by
        rw [← cancel_mono (horn (0 + n + 2) 0).ι, ← hi]
        exact he'
      rw [this, reassoc_of% hd, pullback.lift_fst]
      exact he)
  refine ⟨⟨⟨pullback.lift l c hl', ?_, pullback.lift_snd _ _ _⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hl
  · rw [Category.assoc, pullback.lift_snd]
    exact sq.w.symm

/-- A marked edge is locally coCartesian. -/
private theorem isLocallyCocartesianEdge (H : HasPatternLifts MS T p X)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) {e : Δ[1] ⟶ X.left.obj}
    (he : e ∈ X.left.marked) : IsLocallyCocartesianEdge X.hom.hom e :=
  (isCocartesianEdgeOver_id_iff _ _).1
    (H.isCocartesianEdgeOver (comp_mem_of_edge hT _) he (Category.id_comp _).symm)

end HasPatternLifts

/-- The quotient of a tetrahedron that glues the vertices 0 and 2, and the vertices 1 and 3, in the
walking isomorphism. -/
private noncomputable def toCoherentIso : (Δ[3] : SSet.{u}) ⟶ coherentIso :=
  (coherentIso.homEquivVertices _).symm fun x ↦
    if (stdSimplex.obj₀Equiv x).val % 2 = 0 then WalkingIso.zero else WalkingIso.one

private theorem edge₃_toCoherentIso (a b : Fin 4) (h : a ≤ b) (f : (Δ[1] : SSet.{u}) ⟶ coherentIso)
    (h₀ : coherentIso.homEquivVertices _ f (stdSimplex.obj₀Equiv.symm 0) =
      if a.val % 2 = 0 then WalkingIso.zero else WalkingIso.one)
    (h₁ : coherentIso.homEquivVertices _ f (stdSimplex.obj₀Equiv.symm 1) =
      if b.val % 2 = 0 then WalkingIso.zero else WalkingIso.one) :
    edge₃ a b h ≫ toCoherentIso = f := by
  apply (coherentIso.homEquivVertices _).injective
  funext x
  obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  rw [coherentIso.homEquivVertices_comp_apply, toCoherentIso, Equiv.apply_symm_apply]
  fin_cases x
  · exact Eq.trans (by rfl) h₀.symm
  · exact Eq.trans (by rfl) h₁.symm

/-- Every map from the walking isomorphism gives a map from `collapsedTetrahedron` which takes some
edge to the forward edge. -/
private theorem exists_collapsedTetrahedron {P : SSet.{u}} (g : coherentIso ⟶ P) :
    ∃ (φ : collapsedTetrahedron ⟶ P) (e : Δ[1] ⟶ collapsedTetrahedron),
      e ≫ φ = SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g := by
  have hc (y : coherentIso.{u} _⦋0⦌) :
      (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫ SSet.yonedaEquiv.symm y = SSet.const y := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h₀₂ : SSet.yonedaEquiv.symm (stdSimplex.edge 3 0 2 (by decide)) ≫ toCoherentIso.{u} =
      stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm coherentIso.x₀ :=
    edge₃_toCoherentIso _ _ (by decide) _ (by rw [hc]; rfl) (by rw [hc]; rfl)
  have h₁₃ : SSet.yonedaEquiv.symm (stdSimplex.edge 3 1 3 (by decide)) ≫ toCoherentIso.{u} =
      stdSimplex.σ 0 ≫ SSet.yonedaEquiv.symm coherentIso.x₁ :=
    edge₃_toCoherentIso _ _ (by decide) _ (by rw [hc]; rfl) (by rw [hc]; rfl)
  have h₀₁ : edge₃ 0 1 (by decide) ≫ toCoherentIso.{u} =
      SSet.yonedaEquiv.symm coherentIso.hom.edge :=
    edge₃_toCoherentIso _ _ _ _ (by rfl) (by rfl)
  let φ : collapsedTetrahedron.{u} ⟶ coherentIso := pushout.desc
    (pushout.desc (SSet.yonedaEquiv.symm coherentIso.x₀) toCoherentIso h₀₂.symm)
    (SSet.yonedaEquiv.symm coherentIso.x₁) (by
      rw [Category.assoc, pushout.inr_desc]
      exact h₁₃)
  have hφ : toCollapsed ≫ φ = toCoherentIso := by
    rw [toCollapsed, Category.assoc, pushout.inl_desc, pushout.inr_desc]
  refine ⟨φ ≫ g, edge₃ 0 1 (by decide) ≫ toCollapsed, ?_⟩
  rw [Category.assoc, reassoc_of% hφ, reassoc_of% h₀₁]

namespace HasPatternLifts

variable {X : MarkedSSetOver S}

/-- A locally coCartesian edge over a constant edge is marked. -/
private theorem mem_marked_of_comp_eq (H : HasPatternLifts MS T p X)
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) {e : Δ[1] ⟶ X.left.obj}
    {y : Δ[0] ⟶ S} (hy : e ≫ X.hom.hom = stdSimplex.σ 0 ≫ y)
    (he : IsLocallyCocartesianEdge X.hom.hom e) : e ∈ X.left.marked := by
  have := H.innerHorn
  let q := pullback.snd X.hom.hom y
  have : (pullback X.hom.hom y).Quasicategory := quasicategory_of_innerFibration q
  have hq : IsCocartesianFibration q := (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
      stdSimplex.isTerminalObj₀)
  have : (Δ[0] : SSet.{u}).KanComplex := (HigherToposTheory.kanComplex_iff_hornFilling _).2
    fun _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨_, he⟩ := IsCocartesianEdgeOver.of_isLocallyCocartesianEdge hq hy he
  obtain ⟨g, hg⟩ :=
    (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension _).1
      ((isCocartesianEdge_iff_invStruct_of_kanBase q _).1 he)
  obtain ⟨φ, k, hk⟩ := exists_collapsedTetrahedron g
  have hφ : (φ ≫ pullback.fst X.hom.hom y) ≫ X.hom.hom = (φ ≫ q) ≫ y := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have h := H.tetrahedron (φ ≫ pullback.fst X.hom.hom y) (fun j ↦ by
      rw [hφ, ← Category.assoc, show j ≫ φ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
        stdSimplex.isTerminalObj₀.hom_ext _ _, SSet.const_comp]
      exact hMS _) (fun τ ↦ by
      rw [hφ, ← Category.assoc, show τ ≫ φ ≫ q = stdSimplex.σ 0 ≫ stdSimplex.σ 0 from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.assoc]
      exact comp_mem_of_edge hT _ _) k
  rwa [← Category.assoc, hk, hg, pullback.lift_fst] at h

/-- An object with the lifting properties of the pattern has a coCartesian marking. -/
private theorem hasCocartesianMarking (H : HasPatternLifts MS T p X)
    (hMS : ∀ s : S _⦋0⦌, SSet.const s ∈ MS)
    (hT : ∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T)
    (hX : ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS) : HasCocartesianMarking MS T X := by
  have := H.innerHorn
  refine ⟨H.innerHorn, fun e he ↦ (isCocartesianFibration_pullback_snd_iff _ _).2 fun x hx ↦ ?_,
    fun e ↦ ?_, fun e he σ hσ w ↦ H.isCocartesianEdgeOver (comp_mem_of_mem hT hσ) he w⟩
  · obtain ⟨e', h, h₁, h₂⟩ := H.edge x e he hx
    exact ⟨e', h₁, h₂, H.isLocallyCocartesianEdge hT h⟩
  · rw [isCocartesianEdgeOver_id_iff]
    refine ⟨fun he ↦ ⟨hX e he, H.isLocallyCocartesianEdge hT he⟩, fun ⟨he, hloc⟩ ↦ ?_⟩
    have i₁ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
      stdSimplex_comp_eq_id (by decide)
    have i₂ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
      stdSimplex_comp_eq_id (by decide)
    have i₃ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) :=
      stdSimplex_comp_eq (by decide)
    obtain ⟨e', h, h₁, h₂⟩ := H.edge (stdSimplex.δ 1 ≫ e) _ he (Category.assoc _ _ _)
    have hT' (τ : (Δ[2] : SSet.{u}) ⟶ Δ[2]) : τ ≫ stdSimplex.σ 1 ≫ e ≫ X.hom.hom ∈ T :=
      comp_mem_of_mem hT (comp_mem_of_edge hT _ _) τ
    obtain ⟨θ, hθ₂, hθ₁, hθ⟩ := exists_triangle (b := stdSimplex.σ 1 ≫ e ≫ X.hom.hom) (d := e)
      (H.isCocartesianEdgeOver hT' h (by rw [h₂, reassoc_of% i₁])) h₁ (by rw [reassoc_of% i₂])
    have hv := H.mem_marked_of_comp_eq hMS hT (e := stdSimplex.δ 0 ≫ θ)
      (y := stdSimplex.δ 0 ≫ e ≫ X.hom.hom) (by rw [Category.assoc, hθ, reassoc_of% i₃])
      ((isLocallyCocartesianEdge_triangle_iff θ (H.isCocartesianEdgeOver (hθ ▸ hT') (hθ₂ ▸ h)
        (Category.assoc _ _ _))).2 (hθ₁ ▸ hloc))
    rw [← hθ₁]
    refine H.triangle θ (hθ ▸ comp_mem_of_edge hT _ _) (fun k ↦ ?_) (hθ₂ ▸ h) hv _
    rw [hθ, ← Category.assoc]
    obtain hk | ⟨x, hk⟩ := edge_of_stdSimplex_one (k ≫ stdSimplex.σ 1)
    · rw [hk, Category.id_comp]
      exact he
    · rw [← hk, SSet.const_comp]
      exact hMS _

end HasPatternLifts

/-- Let `MS`, `T` and `p` be a categorical pattern on `S`. An object of the marked slice over the
pattern has the right lifting property against all pattern-anodyne maps if and only if it has a
coCartesian marking, the coCartesian sections over the cones of the pattern are relative limits, and
every coCartesian section over the base of such a cone extends to the cone. -/
theorem isLocal_patternAnodyne_iff_hasCocartesianMarking [HasTerminal (MarkedOver MS)]
    (hp : IsCategoricalPattern S MS T K p) (Z : MarkedOver MS) :
    IsLocal (patternAnodyne MS T p) Z ↔
      HasCocartesianMarking MS T Z.obj ∧
      (∀ α, CocartesianSectionsAreLimits Z.obj.hom.hom (p α)) ∧
      ∀ α, ∀ s₀ : K α ⟶ Z.obj.left.obj,
        s₀ ≫ Z.obj.hom.hom = simplicialLeftConeDiagram.app (K α) ≫ p α →
        (∀ e, IsCocartesianEdgeOver Z.obj.hom.hom (simplicialLeftConeDiagram.app (K α) ≫ p α)
          (e ≫ s₀) e) →
        ∃ s : simplicialLeftCone (K α) ⟶ Z.obj.left.obj, s ≫ Z.obj.hom.hom = p α ∧
          (∀ e, IsCocartesianEdgeOver Z.obj.hom.hom (p α) (e ≫ s) e) ∧
            simplicialLeftConeDiagram.app (K α) ≫ s = s₀ := by
  rw [isLocal_patternAnodyne_iff_hasPatternLifts hp]
  refine ⟨fun H ↦ ?_, fun ⟨h, hl, he⟩ ↦ hasPatternLifts_of_hasCocartesianMarking hp h hl he⟩
  have h := H.hasCocartesianMarking hp.const_mem hp.2.1 fun _ he ↦ Z.property _ he
  refine ⟨h, fun α s hs hs' ↦ ?_, fun α s₀ hs hs' ↦ ?_⟩
  · refine (isRelativeLimitDiagram_iff_boundary_join _ _).2 fun n a b hab ha ↦ ?_
    have ha : boundaryCone n (K α) ≫ a = s := ha
    refine H.join n α a b hab ?_ ?_
    · rw [← boundaryCone_map_ι, Category.assoc, ← hab, ← Category.assoc, ha, hs]
    · rw [ha]
      exact (forall_marked_iff h (hp.2.2 α).1 (hp.2.2 α).2 hs).2 hs'
  · obtain ⟨s, h₁, h₂, h₃⟩ := H.cone α s₀ ((forall_marked_iff h
      (fun e ↦ by rw [← Category.assoc]; exact (hp.2.2 α).1 _)
      (fun e ↦ by rw [← Category.assoc]; exact (hp.2.2 α).2 _) hs).2 hs') hs
    exact ⟨s, h₂, (forall_marked_iff h (hp.2.2 α).1 (hp.2.2 α).2 h₂).1 h₃, h₁⟩

end HigherAlgebra
