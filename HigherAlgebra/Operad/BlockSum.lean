module

public import HigherAlgebra.Operad.CoproductDiagramMarking
public import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.Operad.InertEdgeTriangles
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
-- We use the private lemma `component_eq`, which describes components by the evaluation map.
import all HigherAlgebra.Operad.CoproductDiagramAlgebras

/-!
# Block sums

A finite pointed set `M` together with a family of finite pointed sets indexed by its ordinary
elements has a block sum, whose ordinary elements are the pairs of an ordinary element `i` of `M`
and an ordinary element of the `i`-th set. We consider a map `Φ` from the family of diagrams in
`N(Fin⁎)` to `N(Fin⁎)` that is given by block sums, for some choice of bijections (`BlockSum`).

Edges with inert components go to inert edges (`BlockSum.comp_mem_inertEdges`). Cones over the
morphisms `ρ N i` whose legs are inert edges of the family go to decompositions into blocks
(`BlockSum.specifiedCone`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsEquivalenceEdge)
open HigherToposTheory.NerveSimplices (point edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert ρ)
open FinitePointed.ChosenInput
open SmashPattern (SpecifiedCone ordinary shape)

/-- The components of the image of a map under the map of families given by `q` are the images of
the components. -/
theorem component_map {C D K : SSet.{u}} (q : C ⟶ D) (f : K ⟶ (family C).left)
    (g : K ⟶ nerve ChosenInput.{u}) (h : f ≫ (family C).hom = g ≫ nerveMap projection) :
    component (f ≫ (map q).left) g ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (Over.w (map q))).trans h)) = component f g h ≫ q := by
  have hm : classify (family C).hom D (map q) = evaluation C ≫ q :=
    (congrArg (classify _ D) (Category.id_comp (map q)).symm).trans
      (classify_postcomp (k := (family C).hom) (𝟙 (family C)) q)
  refine (component_eq _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ q) (component_eq f g h)).symm)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (pullback.lift f g h ≫ ·)
    hm.symm)).symm
  refine Eq.trans (congrArg (· ≫ evaluation D) (pullback.hom_ext ?_ ?_))
    ((Category.assoc _ _ _).trans
    (congrArg (pullback.lift f g h ≫ ·)
      (classify_eq_restrict (k := (family C).hom) (map q)).symm)) <;> simp [restrict]

/-- If a map to a nerve sends an equivalence to the edge of a morphism, then the morphism is an
isomorphism. -/
private theorem isIso_of_comp_eq_edge {Y : SSet.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
    {e : (Δ[1] : SSet.{u}) ⟶ Y} (h : IsEquivalenceEdge e) {A D : FinitePointed.{u}} {f : A ⟶ D}
    (hf : e ≫ q = edge.{u, u} f) : IsIso f := by
  let E := Edge.mk' (SSet.yonedaEquiv e)
  have : IsIso (HomotopyCategory.homMk E) := h
  have hE : IsIso (HomotopyCategory.homMk (E.map q)) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory q).map (HomotopyCategory.homMk E)))
  have h' := (HigherToposTheory.isIso_homMk_nerve_iff (nerve.edgeMk f)).1
    (HigherToposTheory.isIso_homMk_of_edge_eq (E.map q) _
      ((SSet.yonedaEquiv_comp e q).symm.trans ((congrArg SSet.yonedaEquiv hf).trans
        (Equiv.apply_symm_apply _ _))) hE)
  rwa [nerve.homEquiv_edgeMk] at h'

private theorem exists_eq_edge {A D : FinitePointed.{u}} {e : (Δ[1] : SSet.{u}) ⟶
    FinitePointed.nerve.{u}} (h₁ : stdSimplex.δ 1 ≫ e = point.{u, u} A)
    (h₀ : stdSimplex.δ 0 ≫ e = point.{u, u} D) : ∃ f : A ⟶ D, e = edge.{u, u} f := by
  obtain ⟨A', D', f, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists e
  obtain rfl := HigherToposTheory.NerveSimplices.point_injective.{u, u}
    ((HigherToposTheory.NerveSimplices.edge_source f).symm.trans h₁)
  obtain rfl := HigherToposTheory.NerveSimplices.point_injective.{u, u}
    ((HigherToposTheory.NerveSimplices.edge_target f).symm.trans h₀)
  exact ⟨f, rfl⟩

/-- A map from the family of diagrams in `N(Fin⁎)` to `N(Fin⁎)` that is given by block sums. An
object of the family is a pointed set `M` with pointed sets `A i`, and its image is a pointed set
whose ordinary elements correspond to the pairs of an ordinary element `i` of `M` and an ordinary
element of `A i`. The image of an edge sends the pair `(i, a)` to the pair of the images of `i` and
`a` if both of them are ordinary elements, and to the basepoint otherwise. -/
structure BlockSum (Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}) where
  /-- The block sum of a family of pointed sets. -/
  obj (M : FinitePointed.{u}) (A : ordinary M → FinitePointed.{u}) : FinitePointed.{u}
  /-- The ordinary elements of a block sum are pairs. -/
  equiv (M : FinitePointed.{u}) (A : ordinary M → FinitePointed.{u}) :
    (Σ i, ordinary (A i)) ≃ ordinary (obj M A)
  /-- The image of an object is its block sum. -/
  comp_eq_point {M : FinitePointed.{u}} {A : ordinary M → FinitePointed.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ (family FinitePointed.nerve.{u}).left)
    (hx : x ≫ (family FinitePointed.nerve.{u}).hom = point.{u, u} M)
    (hA : ∀ i, component x (vertex M i) (hx.trans (vertex_projection M i).symm) =
      point.{u, u} (A i)) : x ≫ Φ = point.{u, u} (obj M A)
  /-- The image of an edge is the map of block sums given by its components. -/
  exists_comp_eq_edge {M N : FinitePointed.{u}} {α : M ⟶ N} {A : ordinary M → FinitePointed.{u}}
    {D : ordinary N → FinitePointed.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (family FinitePointed.nerve.{u}).left)
    (he : e ≫ (family FinitePointed.nerve.{u}).hom = edge.{u, u} α)
    (f : ∀ i j, α.toFun (some i) = some j → (A i ⟶ D j))
    (hA : ∀ i h, component (stdSimplex.δ 1 ≫ e) (vertex M i) h = point.{u, u} (A i))
    (hD : ∀ j h, component (stdSimplex.δ 0 ≫ e) (vertex N j) h = point.{u, u} (D j))
    (hf : ∀ i j h, component e (inputEdge α h) (he.trans (inputEdge_projection α h).symm) =
      edge.{u, u} (f i j h)) :
    ∃ g : obj M A ⟶ obj N D, e ≫ Φ = edge.{u, u} g ∧ ∀ s t,
      g.toFun (some (equiv M A s)) = some (equiv N D t) ↔
        ∃ h, (f s.1 t.1 h).toFun (some s.2) = some t.2

namespace BlockSum

variable {Φ : (family FinitePointed.nerve.{u}).left ⟶ FinitePointed.nerve.{u}} (S : BlockSum Φ)
  {Y : SSet.{u}} (q : Y ⟶ FinitePointed.nerve.{u})

/-- The image of an edge of the family of diagrams in `Y` under a block sum, if the images of its
source and target in the family of diagrams in `N(Fin⁎)` are given. -/
theorem exists_edge {M N : FinitePointed.{u}} {α : M ⟶ N} {A : ordinary M → FinitePointed.{u}}
    {D : ordinary N → FinitePointed.{u}} (e : (Δ[1] : SSet.{u}) ⟶ (family Y).left)
    (he : e ≫ (family Y).hom = edge.{u, u} α)
    (hA : ∀ i h, component (stdSimplex.δ 1 ≫ e) (vertex M i) h ≫ q = point.{u, u} (A i))
    (hD : ∀ j h, component (stdSimplex.δ 0 ≫ e) (vertex N j) h ≫ q = point.{u, u} (D j)) :
    ∃ (f : ∀ i j, α.toFun (some i) = some j → (A i ⟶ D j)) (g : S.obj M A ⟶ S.obj N D),
      (∀ i j h, component e (inputEdge α h) (he.trans (inputEdge_projection α h).symm) ≫ q =
        edge.{u, u} (f i j h)) ∧ e ≫ (map q).left ≫ Φ = edge.{u, u} g ∧ ∀ s t,
          g.toFun (some (S.equiv M A s)) = some (S.equiv N D t) ↔
            ∃ h, (f s.1 t.1 h).toFun (some s.2) = some t.2 := by
  have he' : (e ≫ (map q).left) ≫ (family FinitePointed.nerve.{u}).hom = edge.{u, u} α :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (Over.w (map q))).trans he)
  have H i j (h : α.toFun (some i) = some j) : ∃ f : A i ⟶ D j,
      component e (inputEdge α h) (he.trans (inputEdge_projection α h).symm) ≫ q =
        edge.{u, u} f := by
    refine exists_eq_edge ?_ ?_
    · rw [← Category.assoc, comp_component, component_congr rfl (δ_one_inputEdge α h)]
      exact hA i _
    · rw [← Category.assoc, comp_component, component_congr rfl (δ_zero_inputEdge α h)]
      exact hD j _
  choose f hf using H
  have hA' i h : component (stdSimplex.δ 1 ≫ e ≫ (map q).left) (vertex M i) h =
      point.{u, u} (A i) := by
    have h' : (stdSimplex.δ 1 ≫ e) ≫ (family Y).hom = vertex M i ≫ nerveMap projection := by
      rw [Category.assoc, he, HigherToposTheory.NerveSimplices.edge_source, vertex_projection]
    exact (component_congr (Category.assoc _ _ _).symm rfl _).trans
      ((component_map q (stdSimplex.δ 1 ≫ e) _ h').trans (hA i _))
  have hD' j h : component (stdSimplex.δ 0 ≫ e ≫ (map q).left) (vertex N j) h =
      point.{u, u} (D j) := by
    have h' : (stdSimplex.δ 0 ≫ e) ≫ (family Y).hom = vertex N j ≫ nerveMap projection := by
      rw [Category.assoc, he, HigherToposTheory.NerveSimplices.edge_target, vertex_projection]
    exact (component_congr (Category.assoc _ _ _).symm rfl _).trans
      ((component_map q (stdSimplex.δ 0 ≫ e) _ h').trans (hD j _))
  obtain ⟨g, hg, hg'⟩ := S.exists_comp_eq_edge (A := A) (D := D) (e ≫ (map q).left) he' f hA' hD'
    fun i j h ↦ (component_map q e _ _).trans (hf i j h)
  exact ⟨f, g, hf, (Category.assoc _ _ _).symm.trans hg, hg'⟩

private theorem exists_objects {M : FinitePointed.{u}} (x : (Δ[0] : SSet.{u}) ⟶ (family Y).left) :
    ∃ A : ordinary M → FinitePointed.{u}, ∀ i h, component x (vertex M i) h ≫ q =
      point.{u, u} (A i) := by
  by_cases hx : x ≫ (family Y).hom = point.{u, u} M
  · choose A hA using fun i ↦ HigherToposTheory.NerveSimplices.point_surjective.{u, u}
      (component x (vertex M i) (hx.trans (vertex_projection M i).symm) ≫ q)
    exact ⟨A, fun i h ↦ (hA i).symm⟩
  · exact ⟨fun _ ↦ M, fun i h ↦ absurd (h.trans (vertex_projection M i)) hx⟩

/-- The map of block sums given by inert maps over an inert map is inert. -/
private theorem isInert_of_rule {M N : FinitePointed.{u}} {α : M ⟶ N}
    {A : ordinary M → FinitePointed.{u}} {D : ordinary N → FinitePointed.{u}} (hα : IsInert α)
    {f : ∀ i j, α.toFun (some i) = some j → (A i ⟶ D j)} (hf : ∀ i j h, IsInert (f i j h))
    {g : S.obj M A ⟶ S.obj N D} (hg : ∀ s t, g.toFun (some (S.equiv M A s)) =
      some (S.equiv N D t) ↔ ∃ h, (f s.1 t.1 h).toFun (some s.2) = some t.2) : IsInert g := by
  intro k
  obtain ⟨⟨j, b⟩, rfl⟩ := (S.equiv N D).surjective k
  obtain ⟨x, hx, ux⟩ := hα j
  obtain ⟨i, rfl⟩ := FinitePointed.exists_eq_some α hx
  obtain ⟨y, hy, uy⟩ := hf i j hx b
  obtain ⟨a, rfl⟩ := FinitePointed.exists_eq_some _ hy
  refine ⟨some (S.equiv M A ⟨i, a⟩), (hg _ _).2 ⟨hx, hy⟩, fun z hz ↦ ?_⟩
  obtain ⟨z, rfl⟩ := FinitePointed.exists_eq_some g hz
  obtain ⟨⟨i', a'⟩, rfl⟩ := (S.equiv M A).surjective z
  obtain ⟨h, h'⟩ := (hg _ _).1 hz
  obtain rfl : i' = i := Option.some.inj (ux _ h)
  obtain rfl : a' = a := Option.some.inj (uy _ h')
  rfl

include S in
/-- A block sum sends edges with inert components to inert edges. -/
theorem comp_mem_inertEdges {e : (Δ[1] : SSet.{u}) ⟶ (family Y).left}
    (he : HasInertComponents q e) : e ≫ (map q).left ≫ Φ ∈ inertEdges.{u} := by
  obtain ⟨M, N, α, hα, hi⟩ := he.1
  obtain ⟨A, hA⟩ := exists_objects (M := M) q (stdSimplex.δ 1 ≫ e)
  obtain ⟨D, hD⟩ := exists_objects (M := N) q (stdSimplex.δ 0 ≫ e)
  obtain ⟨f, g, hf, hg, hg'⟩ := S.exists_edge q e hα hA hD
  refine ⟨_, _, g, hg, S.isInert_of_rule hi (fun i j h ↦ ?_) hg'⟩
  refine edge_mem_inertEdges_iff.1 (hf i j h ▸ ?_)
  exact (he.2 _ _).1

include S in
/-- A block sum sends a cone over the morphisms `ρ N i` to a decomposition into blocks if the legs
are inert edges of the family of diagrams. -/
theorem specifiedCone [Y.Quasicategory] (N : FinitePointed.{u})
    (c : shape (ordinary N) ⟶ (family Y).left) (hc : c ≫ (family Y).hom = inertCone N)
    (h : ∀ i, IsInertEdge (family Y).hom (discreteConeLeg i ≫ c)) :
    SpecifiedCone (c ≫ (map q).left ≫ Φ) := by
  let e i := discreteConeLeg i ≫ c
  let x := HigherToposTheory.simplicialLeftConePoint.app _ ≫ c
  have he i : e i ≫ (family Y).hom = edge.{u, u} (ρ N i) := by
    rw [Category.assoc, hc, leg_inertCone]
    rfl
  have hx i : stdSimplex.δ 1 ≫ e i = x :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (δ_one_discreteConeLeg i))
  obtain ⟨A, hA⟩ := exists_objects (M := N) q x
  choose D hD using fun i ↦ exists_objects (M := FinitePointed.obj 1) q (stdSimplex.δ 0 ≫ e i)
  choose f g hf hg hg' using fun i ↦ S.exists_edge q (e i) (he i)
    (fun j h ↦ (congrArg (· ≫ q) (component_congr (hx i) rfl h)).trans (hA j _)) (hD i)
  have hi i : IsInert (g i) := by
    have h' := S.comp_mem_inertEdges q (hasInertComponents_of_isInertEdge (q := q) (h i))
    exact edge_mem_inertEdges_iff.1 (hg i ▸ h')
  have hx₀ : x ≫ (family Y).hom = point.{u, u} N := by
    rw [Category.assoc, hc, point_inertCone]
    exact (SSet.yonedaEquiv_symm_zero (X := nerve FinitePointed.{u}) _).symm
  refine ⟨_, _, g, ⟨hi, ?_⟩, ?_, fun i ↦ (Category.assoc _ _ _).symm.trans (hg i)⟩
  · -- Each ordinary element of a target has a unique preimage, and all elements are preimages.
    have H (s : Σ i, ordinary (S.obj (FinitePointed.obj 1) (D i))) :
        ∃ a, (g s.1).toFun (some a) = some s.2 ∧
          ∀ b, (g s.1).toFun (some b) = some s.2 → b = a := by
      obtain ⟨y, hy, uy⟩ := hi s.1 s.2
      obtain ⟨a, rfl⟩ := FinitePointed.exists_eq_some _ hy
      exact ⟨a, hy, fun b hb ↦ Option.some.inj (uy _ hb)⟩
    choose φ hφ uφ using H
    have hφ₁ (s) : ((S.equiv N A).symm (φ s)).1 = s.1 := by
      obtain ⟨t, ht⟩ := (S.equiv (FinitePointed.obj 1) (D s.1)).surjective s.2
      have h₁ := hφ s
      rw [← ht, ← (S.equiv N A).apply_symm_apply (φ s)] at h₁
      obtain ⟨h₂, -⟩ := (hg' s.1 _ t).1 h₁
      rw [FinitePointed.ρ_toFun] at h₂
      exact Option.some.inj (by_contra fun h₃ ↦ absurd (h₂.symm.trans (ite_eq_right h₃)) (by simp))
    refine ⟨Equiv.ofBijective φ ⟨fun s s' hs ↦ ?_, fun a ↦ ?_⟩, hφ⟩
    · obtain ⟨i, t⟩ := s
      obtain ⟨i', t'⟩ := s'
      obtain rfl : i = i' := (hφ₁ ⟨i, t⟩).symm.trans ((congrArg (fun a ↦ ((S.equiv N A).symm a).1)
        hs).trans (hφ₁ ⟨i', t'⟩))
      have := (hφ ⟨i, t⟩).symm.trans ((congrArg (fun a ↦ (g i).toFun (some a)) hs).trans
        (hφ ⟨i, t'⟩))
      exact congrArg (Sigma.mk i) (Option.some.inj this)
    · obtain ⟨⟨i, a⟩, rfl⟩ := (S.equiv N A).surjective a
      have hr : (ρ N i).toFun (some i) = some ⟨0⟩ := by rw [FinitePointed.ρ_toFun, ite_eq_left rfl]
      have hE := isEquivalenceEdge_component_of_isInertEdge (h i) (inputEdge (ρ N i) hr)
        ((he i).trans (inputEdge_projection _ hr).symm)
      have hE' : IsIso (f i i ⟨0⟩ hr) := isIso_of_comp_eq_edge hE (hf i i ⟨0⟩ hr)
      obtain ⟨b, hb⟩ : ∃ b, (f i i ⟨0⟩ hr).toFun (some a) = some b := by
        refine Option.ne_none_iff_exists'.1 fun h₀ ↦ ?_
        have := congrFun (congrArg Pointed.Hom.toFun (IsIso.hom_inv_id (f i i ⟨0⟩ hr))) (some a)
        exact absurd (((congrArg (inv (f i i ⟨0⟩ hr)).toFun h₀).symm.trans this).symm.trans
          (inv (f i i ⟨0⟩ hr)).map_point) (Option.some_ne_none _)
      have hga := (hg' i ⟨i, a⟩ ⟨⟨0⟩, b⟩).2 ⟨hr, hb⟩
      exact ⟨⟨i, _⟩, (uφ ⟨i, _⟩ _ hga).symm⟩
  · have hx' : (x ≫ (map q).left) ≫ (family FinitePointed.nerve.{u}).hom = point.{u, u} N :=
      (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Over.w (map q))).trans hx₀)
    have := S.comp_eq_point (x ≫ (map q).left) hx' fun i ↦
      (component_map q x (vertex N i) (hx₀.trans (vertex_projection N i).symm)).trans (hA i _)
    refine ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans this)).trans ?_
    exact SSet.yonedaEquiv_symm_zero (X := nerve FinitePointed.{u}) _

end BlockSum

end HigherAlgebra.Operad.CoproductDiagrams
