module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Fibrations.InvertedCocartesianEdges
import HigherAlgebra.Quasicategory.EdgeTransportIdentity
import HigherAlgebra.Quasicategory.RelativeNerveCylinder
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

/-!
# Fiber equivalences for classified coCartesian fibrations

Let `q : W ⟶ B` be a coCartesian fibration classified by a functor `χ` from `B` to `Cat_∞`. The
fiber of `q` over `b` is equivalent to the value of `χ` at `b`. The main result,
`exists_canonicalFiberEquivalences`, chooses these equivalences simultaneously for all vertices such
that transport in `q` along any edge corresponds to the functor that `χ` assigns to the edge.

For the proof, let `G` be the category with an object for each vertex and each edge of `B` and two
morphisms to each edge, from its source and from its target. The last-vertex map sends the nerve of
`G` to `B`. Its composite with `χ` is the nerve of a strict diagram of quasicategories, since a
chain of morphisms in `G` contains at most one that is not an identity. This diagram classifies its
relative nerve, whose fibers and transport are known. By the uniqueness of the classified fibration,
the relative nerve is equivalent to the base change of `q`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.RelativeNerve
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

/-- A diagram is unchanged by precomposition with a monotone map `φ ≥ id` if the maps of the
diagram from `i` to `φ i` are identities. -/
private theorem functor_eq_precomp {C : Type*} [Category* C] {n : ℕ} (x : ComposableArrows C n)
    (φ : Fin (n + 1) →o Fin (n + 1)) (h : ∀ i, i ≤ φ i)
    (hx : ∀ i, ∃ e : x.obj i = x.obj (φ i), x.map (homOfLE (h i)) = eqToHom e) :
    x = φ.monotone.functor ⋙ x :=
  CategoryTheory.Functor.ext (fun i ↦ (hx i).1) fun i j f ↦ by
    rw [← cancel_mono (eqToHom (hx j).1), ← (hx j).2, ← Functor.map_comp, Category.assoc,
      Category.assoc, (hx j).2, eqToHom_trans, eqToHom_refl, Category.comp_id, ← (hx i).2,
      Functor.comp_map, ← Functor.map_comp]
    rfl

/-- Two maps out of a nerve agree if they agree on edges, provided that one of every two composable
morphisms is an identity. -/
private theorem nerve_hom_ext {C : Type u} [SmallCategory C]
    (hC : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      (∃ h : x = y, f = eqToHom h) ∨ ∃ h : y = z, g = eqToHom h)
    {Y : SSet.{u + 1}} {a b : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ Y}
    (h : ∀ {x y : C} (f : x ⟶ y), a.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
      b.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))) : a = b := by
  have key (n : ℕ) (x : ComposableArrows C n) :
      a.app (op ⦋n⦌) (ULift.up x) = b.app (op ⦋n⦌) (ULift.up x) := by
    have step {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (y : ComposableArrows C k)
        (hy : a.app (op ⦋k⦌) (ULift.up y) = b.app (op ⦋k⦌) (ULift.up y)) :
        a.app (op ⦋m⦌) (ULift.up ((nerve C).map θ.op y)) =
          b.app (op ⦋m⦌) (ULift.up ((nerve C).map θ.op y)) := by
      let y' : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)).obj (op ⦋k⦌) := ULift.up y
      have ha := NatTrans.naturality_apply a θ.op y'
      have hb := NatTrans.naturality_apply b θ.op y'
      exact ha.trans ((congrArg _ hy).trans hb.symm)
    induction n with
    | zero =>
      have hx : x = (nerve C).map (SimplexCategory.δ (1 : Fin 2)).op
          (ComposableArrows.mk₁ (𝟙 (x.obj 0))) := ComposableArrows.ext₀ rfl
      rw [hx]
      exact step _ _ (h _)
    | succ n ih =>
      cases n with
      | zero =>
        obtain ⟨_, _, f, rfl⟩ := ComposableArrows.mk₁_surjective x
        exact h f
      | succ n =>
        have red (i : Fin (n + 2)) (hi : ∃ e : x.obj i.castSucc = x.obj i.succ,
            x.map (homOfLE i.castSucc_le_succ) = eqToHom e) :
            x = (nerve C).map (SimplexCategory.σ i).op
              ((nerve C).map (SimplexCategory.δ i.castSucc).op x) := by
          let φ := (SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc).toOrderHom
          have h₀ : φ i.castSucc = i.succ := by
            change i.castSucc.succAbove (i.predAbove i.castSucc) = _
            rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
          have h₁ (j) (hj : j ≠ i.castSucc) : φ j = j := Fin.succAbove_predAbove hj
          refine functor_eq_precomp x φ (fun j ↦ ?_) fun j ↦ ?_
          · by_cases hj : j = i.castSucc
            · rw [hj, h₀]
              exact i.castSucc_le_succ
            · rw [h₁ j hj]
          · have aux {k l : Fin (n + 3)} (hl : l = k) (hle : j ≤ l)
                (hk : ∃ hjk : j ≤ k, ∃ e : x.obj j = x.obj k, x.map (homOfLE hjk) = eqToHom e) :
                ∃ e : x.obj j = x.obj l, x.map (homOfLE hle) = eqToHom e := by
              subst hl
              exact hk.choose_spec
            by_cases hj : j = i.castSucc
            · subst hj
              exact aux h₀ _ ⟨_, hi⟩
            · exact aux (h₁ j hj) _ ⟨le_rfl, rfl, x.map_id j⟩
        rcases hC (x.map' 0 1) (x.map' 1 2) with hi | hi
        · rw [red 0 hi]
          exact step _ _ (ih _)
        · rw [red 1 hi]
          exact step _ _ (ih _)
  ext ⟨n⟩ ⟨x⟩
  exact key n.len x


section Graph

variable {B : SSet.{u}}

/-- The shape with an object for each vertex and each edge of `B`, and with two morphisms to each
edge, from its source and from its target. -/
private abbrev graph (B : SSet.{u}) : MulticospanShape where
  L := B _⦋0⦌
  R := B _⦋1⦌
  fst := B.δ 1
  snd := B.δ 0

/-- The inclusion of the vertices and edges of `B` in its category of simplices. -/
private noncomputable def graphToSimplices (B : SSet.{u}) :
    WalkingMulticospan (graph B) ⥤ CategoryOfSimplices B :=
  MulticospanIndex.multicospan (J := graph B)
    { left b := CategoryOfSimplices.mk (SSet.yonedaEquiv.symm b)
      right e := CategoryOfSimplices.mk (SSet.yonedaEquiv.symm e)
      fst _ := CategoryOfSimplices.homMk (stdSimplex.δ 1) (stdSimplex.δ_comp_yonedaEquiv_symm _ _)
      snd _ := CategoryOfSimplices.homMk (stdSimplex.δ 0) (stdSimplex.δ_comp_yonedaEquiv_symm _ _) }

/-- The map from the nerve of the graph of `B` to `B` that sends an object to its last vertex. -/
private noncomputable def graphMap (B : SSet.{u}) : nerve (WalkingMulticospan (graph B)) ⟶ B :=
  nerveMap (graphToSimplices B) ≫ categoryOfSimplicesLastVertex B

/-- The last-vertex map sends the edge of a face map `θ : Δ[0] ⟶ Δ[1]` over `e` to the restriction
of `e` to the edge from `θ 0` to `1`. -/
private theorem lastVertex_edge (e : B _⦋1⦌) (f : WalkingMulticospan (graph B))
    (k : f ⟶ .right e) (θ : ⦋1⦌ ⟶ ⦋1⦌) (h₁ : θ.toOrderHom 1 = 1)
    (h₀ : θ.toOrderHom 0 = CategoryOfSimplices.lastVertexImage
      ((graphToSimplices B).map k).hom.left) :
    (graphMap B).app (op ⦋1⦌) (ComposableArrows.mk₁ k) = B.map θ.op e := by
  have h : SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices
      (ComposableArrows.mk₁ ((graphToSimplices B).map k))) = θ := by
    ext i : 3
    match i with
    | 0 => exact h₀.symm
    | 1 =>
      refine Eq.trans ?_ h₁.symm
      change CategoryOfSimplices.lastVertexImage (𝟙 (Δ[1] : SSet.{u})) = 1
      simp [CategoryOfSimplices.lastVertexImage]
  have h' : (nerveMap (graphToSimplices B)).app (op ⦋1⦌) (ComposableArrows.mk₁ k) =
      ComposableArrows.mk₁ ((graphToSimplices B).map k) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  change (categoryOfSimplicesLastVertex B).app _
    ((nerveMap (graphToSimplices B)).app (op ⦋1⦌) (ComposableArrows.mk₁ k)) = _
  rw [h', categoryOfSimplicesLastVertex_app, CategoryOfSimplices.lastVertexSimplex, h]
  change SSet.yonedaEquiv (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm e) = _
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

private theorem graphMap_fst (e : B _⦋1⦌) :
    (graphMap B).app (op ⦋1⦌) (ComposableArrows.mk₁ (WalkingMulticospan.Hom.fst e)) = e := by
  refine (lastVertex_edge e _ _ (𝟙 _) rfl ?_).trans (by simp)
  change _ = CategoryOfSimplices.lastVertexImage (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
  simp [CategoryOfSimplices.lastVertexImage]
  rfl

private theorem graphMap_snd (e : B _⦋1⦌) :
    (graphMap B).app (op ⦋1⦌) (ComposableArrows.mk₁ (WalkingMulticospan.Hom.snd e)) =
      B.σ 0 (B.δ 0 e) := by
  refine (lastVertex_edge e _ _ (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) rfl ?_).trans (by
    rw [op_comp, Functor.map_comp]; rfl)
  change _ = CategoryOfSimplices.lastVertexImage (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
  simp [CategoryOfSimplices.lastVertexImage]
  rfl

private theorem graphMap_right (e : B _⦋1⦌) :
    (graphMap B).app (op ⦋0⦌) (nerveEquiv.symm (WalkingMulticospan.right e)) = B.δ 0 e := by
  have h := δ_naturality_apply (graphMap B) (0 : Fin 2)
    (ComposableArrows.mk₁ (WalkingMulticospan.Hom.fst e))
  rw [graphMap_fst] at h
  refine Eq.trans (congrArg _ ?_) h
  exact ComposableArrows.ext₀ rfl

private theorem graphMap_left (b : B _⦋0⦌) :
    (graphMap B).app (op ⦋0⦌) (nerveEquiv.symm (WalkingMulticospan.left b)) = b := by
  have hb : B.δ 1 (B.σ 0 b) = b := δ_comp_σ_succ_apply (0 : Fin 1) b
  have h := δ_naturality_apply (graphMap B) (1 : Fin 2)
    (ComposableArrows.mk₁ (WalkingMulticospan.Hom.fst (J := graph B) (B.σ 0 b)))
  rw [graphMap_fst] at h
  refine Eq.trans (congrArg _ ?_) (h.trans hb)
  exact ComposableArrows.ext₀ (congrArg WalkingMulticospan.left hb.symm)

/-- Identities of objects are sent to degenerate edges. -/
private theorem graphMap_id (x : WalkingMulticospan (graph B)) :
    (graphMap B).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x)) =
      B.σ 0 ((graphMap B).app (op ⦋0⦌) (nerveEquiv.symm x)) := by
  refine Eq.trans (congrArg _ ?_) (σ_naturality_apply (graphMap B) (0 : Fin 1) (nerveEquiv.symm x))
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

end Graph

/-- The edge of `Cat_∞` given by an identity functor is degenerate. -/
private theorem edgeOf_id (x : catInfinity.{u} _⦋0⦌) :
    SSet.yonedaEquiv (catInfinityEdgeOf (𝟙 (catInfinity.vertexEquiv x).1)) =
      catInfinity.{u}.σ 0 x := by
  rw [catInfinityEdgeOf, ← LeftExactInfinityCategories.edgeFunctor_id,
    LeftExactInfinityCategories.edgeFunctor, Equiv.symm_apply_apply]
  exact Equiv.apply_symm_apply _ _

/-- The classifying functor of a relative nerve sends `f` to the functor `D(f)`. -/
private theorem diagramNerve_edge {C : Type u} [SmallCategory C] (D : C ⥤ SSet.{u})
    (hD : ∀ c, (D.obj c).Quasicategory) {x y : C} (f : x ⟶ y) :
    (strictQuasicategoryDiagramNerve D hD).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
      SSet.yonedaEquiv (catInfinityEdgeOf (C := ⟨_, hD x⟩) (D := ⟨_, hD y⟩) (D.map f)) := by
  rw [catInfinityEdgeOf, ← strictQuasicategoryDiagramNerve_edge, Equiv.symm_apply_apply]
  refine Eq.trans (congrArg _ ?_) (SSet.yonedaEquiv_comp _ _).symm
  exact (Equiv.apply_symm_apply _ _).symm

section Diagram

variable {B : SSet.{u}} {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}}
  (c : B _⦋0⦌ → SmallQuasicategory.{u}) (F : ∀ e : B _⦋1⦌, (c (B.δ 1 e)).1 ⟶ (c (B.δ 0 e)).1)

/-- The diagram of simplicial sets on the graph of `B` given by the values of a functor to `Cat_∞`
at vertices and edges. -/
private def graphDiagram : WalkingMulticospan (graph B) ⥤ SSet.{u} :=
  MulticospanIndex.multicospan (J := graph B)
    { left b := (c b).1
      right e := (c (B.δ 0 e)).1
      fst e := F e
      snd _ := 𝟙 _ }

private theorem quasicategory_graphDiagram (x) : ((graphDiagram c F).obj x).Quasicategory :=
  match x with
  | .left b => (c b).2
  | .right e => (c (B.δ 0 e)).2

private theorem graphMap_comp_classifier
    (hc : ∀ b, catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up b)) = c b)
    (hF : ∀ e, χ.app (op ⦋1⦌) (ULift.up e) = SSet.yonedaEquiv (catInfinityEdgeOf (F e))) :
    (SSet.uliftFunctor.{u + 1, u}).map (graphMap B) ≫ χ =
      strictQuasicategoryDiagramNerve (graphDiagram c F) (quasicategory_graphDiagram c F) := by
  refine nerve_hom_ext ?_ ?_
  · intro _ _ _ f (g : WalkingMulticospan.Hom _ _)
    rcases (f : WalkingMulticospan.Hom _ _) with _ | _ | _
    · exact .inl ⟨rfl, rfl⟩
    · cases g
      exact .inr ⟨rfl, rfl⟩
    · cases g
      exact .inr ⟨rfl, rfl⟩
  · intro x y f
    rw [diagramNerve_edge]
    have deg (b : B _⦋0⦌) : χ.app (op ⦋1⦌) (ULift.up (B.σ 0 b)) =
        SSet.yonedaEquiv (catInfinityEdgeOf (𝟙 (c b).1)) := by
      rw [← hc b, edgeOf_id]
      exact (σ_naturality_apply χ (0 : Fin 1) (ULift.up b : ULift.{u + 1} (B _⦋0⦌)))
    have ap {a a' : B _⦋1⦌} (h : a = a') := congrArg (fun z ↦ χ.app (op ⦋1⦌) (ULift.up z)) h
    rcases (f : WalkingMulticospan.Hom _ _) with b | e | e
    · refine (ap (graphMap_id x)).trans ?_
      cases x with
      | left b => rw [graphMap_left, deg]; rfl
      | right e => rw [graphMap_right, deg]; rfl
    · refine (ap (graphMap_fst e)).trans ?_
      rw [hF]
      rfl
    · refine (ap (graphMap_snd e)).trans ?_
      rw [deg]
      rfl

end Diagram

/-- Let `χ` classify the coCartesian fibration `q`, and suppose that the restriction of `χ` along
`g : N(C) ⟶ B` is the nerve of a diagram `D` of quasicategories. The fibers of `q` are equivalent to
the values of `D`, and transport along the image of a morphism `k` corresponds to `D(k)`. -/
private theorem exists_fiberEquivalences_of_diagram {W B : SSet.{u}} [B.Quasicategory] {q : W ⟶ B}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) {C : Type u} [SmallCategory C] (D : C ⥤ SSet.{u})
    (hD : ∀ x, (D.obj x).Quasicategory) (g : nerve C ⟶ B)
    (hg : (SSet.uliftFunctor.{u + 1, u}).map g ≫ χ = strictQuasicategoryDiagramNerve D hD) :
    ∃ Φ : ∀ (x : C) (b : B _⦋0⦌), g.app (op ⦋0⦌) (nerveEquiv.symm x) = b →
        (D.obj x ⟶ strictFiber q b),
      (∀ x b h, categoricalEquivalences (Φ x b h)) ∧
      ∀ {x y : C} (k : x ⟶ y) {b₀ b₁ : B _⦋0⦌} (e : Edge b₀ b₁)
        (_ : g.app (op ⦋1⦌) (ComposableArrows.mk₁ k) = e.edge) {T H} (_ : IsEdgeTransport q e T H)
        (h₀ h₁), AreHomotopic (Φ x b₀ h₀ ≫ T) (D.map k ≫ Φ y b₁ h₁) := by
  have hr := classifiesCocartesianFibration_relativeNerveProjection D hD
  have pb := IsPullback.of_hasPullback q g
  have hpb := hχ.of_isPullback pb
  rw [hg] at hpb
  obtain ⟨f, hf, hfe, hfc⟩ :=
    exists_equivalence_over_of_op (hr.cartesianFibrationsEquivalent_op hpb)
  have w : (f ≫ pullback.fst q g) ≫ q = relativeNerveProjection D ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf]
  refine ⟨fun x b h ↦ (relativeNerveFiberIso D x).inv ≫ fiberMapOfEq w h, fun x b h ↦ ?_,
    fun {x y} k b₀ b₁ e he T H hT h₀ h₁ ↦ ?_⟩
  · exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (categoricalEquivalences_fiberMapOfEq hf hfe hpb.1 hr.1 pb rfl w h)
  · have := (areHomotopic_fiberMapOfEq hχ.1 w (fun e he ↦ by
      rw [← Category.assoc]
      exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hχ.1 pb _).1
        (hfc e he)) (k := nerve.edgeMk k) he
          (isEdgeTransport_relativeNerveProjection D k hD) hT h₀ h₁).comp_left
          (relativeNerveFiberIso D x).inv
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using this.symm

/-- Canonical fiber equivalences for given values `c` and `F` of the classifying functor at the
vertices and the edges. -/
private theorem exists_fiberEquivalences_of_values {W B : SSet.{u}} [B.Quasicategory] {q : W ⟶ B}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) (c : B _⦋0⦌ → SmallQuasicategory.{u})
    (hc : ∀ b, catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up b)) = c b)
    (F : ∀ e : B _⦋1⦌, (c (B.δ 1 e)).1 ⟶ (c (B.δ 0 e)).1)
    (hF : ∀ e, χ.app (op ⦋1⦌) (ULift.up e) = SSet.yonedaEquiv (catInfinityEdgeOf (F e))) :
    ∃ Ψ : ∀ b : B _⦋0⦌, (c b).1 ⟶ strictFiber q b, (∀ b, categoricalEquivalences (Ψ b)) ∧
      ∀ (e : B _⦋1⦌) {T H} (_ : IsEdgeTransport q (Edge.mk' e) T H),
        AreHomotopic (Ψ (B.δ 1 e) ≫ T) (F e ≫ Ψ (B.δ 0 e)) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_fiberEquivalences_of_diagram hχ _ _ _
    (graphMap_comp_classifier c F hc hF)
  refine ⟨fun b ↦ Φ (.left b) b (graphMap_left b), fun b ↦ hΦ _ _ _, fun e T H hT ↦ ?_⟩
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hχ.1).1
  have h₁ := h (WalkingMulticospan.Hom.fst (J := graph B) e) (Edge.mk' e) (graphMap_fst e) hT
    (graphMap_left _) (graphMap_right e)
  have h₂ := h (WalkingMulticospan.Hom.snd (J := graph B) e) (Edge.id (B.δ 0 e)) (graphMap_snd e)
    (isEdgeTransport_id q _) (graphMap_left _) (graphMap_right e)
  rw [Category.comp_id] at h₂
  exact h₁.trans (h₂.symm.comp_left (F e))

/-- If `χ` sends an edge to the edge given by a functor `F`, then it sends the ends of the edge to
the source and the target of `F`. -/
theorem vertexEquiv_of_edge {B : SSet.{u}}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}} {b₀ b₁ : B _⦋0⦌}
    (e : Edge b₀ b₁) {C D : SmallQuasicategory.{u}} {F : C.1 ⟶ D.1}
    (h : χ.app (op ⦋1⦌) (ULift.up e.edge) = SSet.yonedaEquiv (catInfinityEdgeOf F)) :
    catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up b₀)) = C ∧
      catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up b₁)) = D := by
  obtain ⟨e, rfl, rfl⟩ := e
  have hδ (i : Fin 2) : catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up (B.δ i e))) =
      catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ catInfinityEdgeOf F)) := by
    rw [stdSimplex.yonedaEquiv_δ_comp, ← h]
    exact congrArg _ (δ_naturality_apply χ i (ULift.up e : ULift.{u + 1} (B _⦋1⦌)))
  exact ⟨(hδ 1).trans ((catInfinity.edgeEquiv C D).symm F).2.1,
    (hδ 0).trans ((catInfinity.edgeEquiv C D).symm F).2.2⟩

/-- **Canonical fiber equivalences.** Let `χ` classify the coCartesian fibration `q`. There are
equivalences from the fibers of `q` to the values of `χ`, one for each vertex, such that transport
along every edge corresponds to the functor that `χ` assigns to this edge. -/
theorem exists_canonicalFiberEquivalences {W B : SSet.{u}} [B.Quasicategory] {q : W ⟶ B}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration q χ) :
    ∃ Ψ : ∀ (b : B _⦋0⦌) (C : SmallQuasicategory.{u}),
        catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up b)) = C → (C.1 ⟶ strictFiber q b),
      (∀ b C hC, categoricalEquivalences (Ψ b C hC)) ∧
      ∀ {b₀ b₁ : B _⦋0⦌} (e : Edge b₀ b₁) {T H} (_ : IsEdgeTransport q e T H)
        {C D : SmallQuasicategory.{u}} (F : C.1 ⟶ D.1)
        (_ : χ.app (op ⦋1⦌) (ULift.up e.edge) = SSet.yonedaEquiv (catInfinityEdgeOf F)) (hC hD),
        AreHomotopic (Ψ b₀ C hC ≫ T) (F ≫ Ψ b₁ D hD) := by
  have hδ (i : Fin 2) (e : B _⦋1⦌) : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm (χ.app (op ⦋1⦌) (ULift.up e)))) =
        catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up (B.δ i e))) := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact congrArg _ (δ_naturality_apply χ i (ULift.up e : ULift.{u + 1} (B _⦋1⦌))).symm
  choose F hF using fun e ↦ exists_eq_catInfinityEdgeOf _ (hδ 1 e) (hδ 0 e)
  have hF' (e) : χ.app (op ⦋1⦌) (ULift.up e) = SSet.yonedaEquiv (catInfinityEdgeOf (F e)) :=
    (Equiv.symm_apply_eq _).1 (hF e)
  obtain ⟨Ψ, hΨ, h⟩ := exists_fiberEquivalences_of_values hχ _ (fun _ ↦ rfl) F hF'
  refine ⟨fun b C hC ↦ eqToHom (by rw [← hC]) ≫ Ψ b, fun b C hC ↦ ?_, ?_⟩
  · subst hC
    exact hΨ _
  · rintro _ _ ⟨e, rfl, rfl⟩ T H hT _ _ F' hF'' rfl rfl
    have : F e = F' := (catInfinity.edgeEquiv _ _).symm.injective
      (Subtype.ext (SSet.yonedaEquiv.injective ((hF' e).symm.trans hF'')))
    subst this
    exact h e hT

end HigherAlgebra.Fibrations
