module

public import HigherAlgebra.Pointed.SuspensionGrid
public import HigherAlgebra.SimplexCategory.Faces
import HigherAlgebra.Limits.PosetKanExtensions
import HigherAlgebra.Nerve.Cones
import HigherToposTheory.Chapter7.PosetColimitTransitivity

/-!
# Suspension grids as colimits over the faces of a simplex

We compare the faces of the `n`-simplex with the vertices of `Δ[n] ⊗ Δ[n]`. A nonempty face goes to
`(i, j)`, where `i` is its least vertex and `j` is the greatest vertex that is not in the face, or
`0` for the whole simplex. The empty face goes to `(n, n)`. There is exactly one map from the right
cone on the opposite of the category of nonempty faces to `Δ[n] ⊗ Δ[n]` with these values
(`existsUnique_isFaceMap`). It sends the proper nonempty faces to vertices with `i ≠ j`
(`least_ne_of_ne_whole`).

Let `H` be a diagram on `Δ[n] ⊗ Δ[n]` for which the squares on the vertices `k, k + 1` in both
directions are pushouts. We prove that its restriction along this map is a colimit cone
(`IsFaceMap.isColimitDiagram_comp`). The proof has two steps.

* The value of `H` at `(i, i)` is the colimit over the vertices `(a, b) ≤ (i, i)` with `a ≠ b` or
  `a = 0`. This follows by induction on `i` from the pushout squares.
* The map from the nonempty faces to these vertices of `Δ[n] ⊗ Δ[n]` is cofinal. By Quillen's
  Theorem A one has to consider, for a vertex `(p, q)`, the faces with all vertices `≥ p` that, if
  `q ≠ 0`, omit a vertex `≥ q`. For `p < q` the union with the face on `p, ..., q - 1` contracts
  them to a point. For `p ≥ q` there is a greatest such face, on all vertices `≥ p`.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.SimplexCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

variable {n : ℕ}

/-! ### Diagrams on the grid -/

/-- The vertices of `Δ[n] ⊗ Δ[n]` with the reversed order. -/
private abbrev Vertex (n : ℕ) : Type u := (ULift.{u} (Fin (n + 1) × Fin (n + 1)))ᵒᵈ

private abbrev mk (i j : Fin (n + 1)) : Vertex.{u} n := OrderDual.toDual ⟨(i, j)⟩

private abbrev fst (a : Vertex.{u} n) : Fin (n + 1) := (OrderDual.ofDual a).down.1

private abbrev snd (a : Vertex.{u} n) : Fin (n + 1) := (OrderDual.ofDual a).down.2

private theorem le_iff {a b : Vertex.{u} n} : a ≤ b ↔ fst b ≤ fst a ∧ snd b ≤ snd a := Iff.rfl

private def unreverse (n : ℕ) : (Vertex.{u} n)ᵒᵖ ⥤ ULift.{u} (Fin (n + 1) × Fin (n + 1)) where
  obj a := OrderDual.ofDual a.unop
  map h := homOfLE (leOfHom h.unop)

private instance : (unreverse.{u} n).Full := ⟨fun h ↦ ⟨Quiver.Hom.op (homOfLE (leOfHom h)),
  Subsingleton.elim _ _⟩⟩

private instance : (unreverse.{u} n).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩

private instance : IsIso (nerveMap (unreverse.{u} n)) :=
  isIso_nerveMap _ ⟨fun _ _ h ↦ Opposite.unop_injective h, fun a ↦ ⟨op (OrderDual.toDual a), rfl⟩⟩

private noncomputable def gridIso (n : ℕ) :
    nerve (Vertex.{u} n)ᵒᵖ ≅ (Δ[n] : SSet.{u}) ⊗ Δ[n] :=
  asIso (nerveMap (unreverse n)) ≪≫ (prodStdSimplex.isoNerve n n).symm

private theorem gridIso_inv_app (i j : Fin (n + 1)) :
    (gridIso.{u} n).inv.app _ (gridVertex i j) = posetOpVertex (mk i j) := by
  have h : (gridIso.{u} n).hom.app _ (posetOpVertex (mk i j)) = gridVertex i j :=
    ((prodStdSimplex.isoNerve n n).app (op ⦋0⦌)).toEquiv.symm_apply_eq.2
      (ComposableArrows.ext₀ rfl)
  rw [← h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (gridIso n).hom_inv_id (op ⦋0⦌)) _

private theorem gridIso_hom_app (i j : Fin (n + 1)) :
    (gridIso.{u} n).hom.app _ (posetOpVertex (mk i j)) = gridVertex i j := by
  rw [← gridIso_inv_app]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (gridIso n).inv_hom_id (op ⦋0⦌)) _

private theorem hom_ext_vertices {K : SSet.{u}} {f g : K ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[n]}
    (h : ∀ x : K _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  rw [← cancel_mono (prodStdSimplex.isoNerve n n).hom]
  exact HigherToposTheory.nerve_poset_hom_ext fun x ↦
    congrArg ((prodStdSimplex.isoNerve n n).hom.app (op ⦋0⦌)) (h x)

private theorem gridSquare_app (k : Fin n) (i j : Fin 2) :
    (gridSquare.{u} k).app _ (squareShapeVertex i j) = gridVertex
      ((SimplexCategory.mkOfSucc k).toOrderHom i) ((SimplexCategory.mkOfSucc k).toOrderHom j) := by
  refine Prod.ext ?_ ?_ <;> exact stdSimplex.ext _ _ fun _ ↦ rfl

/-- The vertices off the diagonal and the vertices with first coordinate `0`. -/
private abbrev IsInitialVertex (a : Vertex.{u} n) : Prop := fst a ≠ snd a ∨ fst a = 0

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isColimitDiagram_diagonal {H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C}
    (hH : ∀ k : Fin n, IsPushoutSquare (gridSquare k ≫ H)) (i : Fin (n + 1)) :
    IsColimitDiagram (posetCocone IsInitialVertex (mk i i) ≫ (gridIso n).hom ≫ H) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  induction i using Fin.cases with
  | zero => exact isColimitDiagram_posetCocone_of_prop _ (Or.inr rfl)
  | succ k =>
    have hk := k.castSucc_lt_succ.le
    have hk' := k.castSucc_lt_succ.ne
    have h₀ (a : Vertex.{u} n) : a ≠ mk k.succ k.succ ↔ fst a ≠ k.succ ∨ snd a ≠ k.succ := by
      rw [← not_and_or]
      exact not_congr ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun h ↦ ULift.ext (Prod.ext h.1 h.2)⟩
    refine (isColimitDiagram_posetCocone_iff_of_middle _
      (Q₁ := (· ≠ mk.{u} k.succ k.succ)) (fun a _ ha ↦ ?_) fun a ha ha' ↦ ?_).1 ?_
    · rw [h₀]
      by_contra h
      push Not at h
      rcases ha with ha | ha
      · exact ha (h.1.trans h.2.symm)
      · exact Fin.succ_ne_zero k (h.1.symm.trans ha)
    · by_cases h : fst a = snd a
      · have h' : a = mk (fst a) (fst a) := ULift.ext (Prod.ext rfl h.symm)
        rw [h']
        refine ih _ (lt_of_le_of_ne ha.1 fun h'' ↦ ha' ?_)
        rw [h', h'']
      · exact isColimitDiagram_posetCocone_of_prop _ (Or.inl h)
    · refine (isColimitDiagram_posetCocone_iff_isPushoutSquare _
        (σ := gridSquare k ≫ (gridIso n).inv) (t := mk k.castSucc k.castSucc)
        (x := mk k.succ k.castSucc) (y := mk k.castSucc k.succ) (w := mk k.succ k.succ) ?_ ?_ ?_ ?_
        ⟨hk, le_rfl⟩ ⟨le_rfl, hk⟩ ⟨le_rfl, hk⟩ ⟨hk, le_rfl⟩
        ((h₀ (mk _ _)).2 (.inr hk')) ((h₀ (mk _ _)).2 (.inl hk')) ((h₀ (mk _ _)).2 (.inl hk'))
        (fun x hx hx' ↦ ?_) fun x _ h₁ h₂ ↦ ⟨h₂.1, h₁.2⟩).2 ?_
      iterate 4
        exact (congrArg ((gridIso n).inv.app _) (gridSquare_app k _ _)).trans (gridIso_inv_app _ _)
      · have h₁ : (fst x).1 ≤ k + 1 := hx.1
        have h₂ : (snd x).1 ≤ k + 1 := hx.2
        have h₃ := (h₀ x).1 hx'
        change (fst x ≤ k.succ ∧ snd x ≤ k.castSucc) ∨ (fst x ≤ k.castSucc ∧ snd x ≤ k.succ)
        simp only [ne_eq, Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h₃ ⊢
        omega
      · rw [Category.assoc, Iso.inv_hom_id_assoc]
        exact hH k

/-! ### The map from the faces -/

/-- The least vertex of a nonempty face. -/
private abbrev least (f : (isInjective n).FullSubcategory) : Fin (n + 1) :=
  f.obj.hom.hom.toOrderHom 0

/-- The greatest vertex that is not in a nonempty face, or `0` for the whole simplex. -/
private abbrev gap (f : (isInjective n).FullSubcategory) : Fin (n + 1) :=
  (Finset.univ.image f.obj.hom.hom.toOrderHom)ᶜ.sup id

private abbrev vertexOf (f : (isInjective n).FullSubcategory) : Vertex.{u} n := mk (least f) (gap f)

private theorem vertexOf_le_iff {f : (isInjective n).FullSubcategory} {a : Vertex.{u} n} :
    vertexOf f ≤ a ↔ (∀ t ∈ Face.vertices (.of f), fst a ≤ t) ∧
      (snd a = 0 ∨ ∃ t ∉ Face.vertices (.of f), snd a ≤ t) := by
  refine and_congr ⟨fun h t ht ↦ ?_, fun h ↦ h _ (Face.mem_vertices_of.2 ⟨0, rfl⟩)⟩ ?_
  · obtain ⟨s, rfl⟩ := Face.mem_vertices_of.1 ht
    exact h.trans (f.obj.hom.hom.toOrderHom.monotone (Fin.zero_le s))
  · by_cases h : snd a = 0
    · exact iff_of_true (h.le.trans (Fin.zero_le _)) (Or.inl h)
    · refine (Finset.le_sup_iff (Fin.pos_of_ne_zero h)).trans ?_
      simp only [h, false_or, Finset.mem_compl, id, Face.vertices]

private theorem least_ne_gap {f : (isInjective n).FullSubcategory}
    (h : ∃ t, t ∉ Face.vertices (.of f)) : least f ≠ gap f := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs, hs'⟩ := Finset.exists_mem_eq_sup _ ⟨t, Finset.mem_compl.2 ht⟩ id
  exact fun e ↦ Finset.mem_compl.1 hs (Face.mem_vertices_of.2 ⟨0, e.trans hs'⟩)

/-- For a proper nonempty face, the least vertex of the face is not equal to the greatest vertex
that is not in the face. -/
theorem least_ne_of_ne_whole {f : (isInjective n).FullSubcategory}
    (hf : (.of f : Face n) ≠ Face.whole n) : f.obj.hom.hom.toOrderHom 0 ≠
      (Finset.univ.image f.obj.hom.hom.toOrderHom)ᶜ.sup id := by
  refine least_ne_gap (not_forall.1 fun h ↦ hf (Face.vertices_injective ?_))
  exact (Finset.eq_univ_of_forall h).trans
    (Finset.eq_univ_of_forall fun i ↦ Face.mem_vertices_of.2 ⟨i, rfl⟩).symm

private theorem isInitialVertex_vertexOf (f : (isInjective n).FullSubcategory) :
    IsInitialVertex (vertexOf.{u} f) := by
  by_cases h : ∃ t, t ∉ Face.vertices (.of f)
  · exact Or.inl (least_ne_gap h)
  · push Not at h
    obtain ⟨s, hs⟩ := Face.mem_vertices_of.1 (h 0)
    exact Or.inr (Fin.le_zero_iff.1
      ((f.obj.hom.hom.toOrderHom.monotone (Fin.zero_le s)).trans hs.le))

private theorem vertexOf_mono {f g : (isInjective n).FullSubcategory} (h : f ⟶ g) :
    vertexOf.{u} f ≤ vertexOf g := by
  have h' := (Face.nonempty_hom_iff _ _).1 ⟨WithInitial.incl.map h⟩
  have hg := vertexOf_le_iff.1 (le_refl (vertexOf.{u} g))
  exact vertexOf_le_iff.2 ⟨fun t ht ↦ hg.1 t (h' ht),
    hg.2.imp_right fun ⟨t, ht, ht'⟩ ↦ ⟨t, fun h ↦ ht (h' h), ht'⟩⟩

private abbrev corner (n : ℕ) : Vertex.{u} n := mk (Fin.last n) (Fin.last n)

/-- The functor from the nonempty faces to the vertices of the grid. -/
private def toVertices (n : ℕ) : AsSmall.{u} (isInjective n).FullSubcategory ⥤
    posetSubAbove (P := Vertex.{u} n) IsInitialVertex (corner n) where
  obj x := ⟨vertexOf (ULift.down x), ⟨Fin.le_last _, Fin.le_last _⟩, isInitialVertex_vertexOf _⟩
  map h := homOfLE (vertexOf_mono h.down)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A comma category of a functor `G` to a partially ordered set is contractible if there are an
object `c` and a monotone operation `f` on the objects with `a ≤ f a` and `c ≤ f a` for all `a`. -/
private theorem isWeaklyContractible_nerve_comma {A B : Type u} [SmallCategory A]
    [Quiver.IsThin A] [PartialOrder B] (G : A ⥤ B) {b : B} {c : A} (hc : G.obj c ≤ b) (f : A → A)
    (hf : ∀ a a', (a ⟶ a') → Nonempty (f a ⟶ f a')) (h₁ : ∀ a, G.obj a ≤ b → G.obj (f a) ≤ b)
    (h₂ : ∀ a, G.obj a ≤ b → Nonempty (a ⟶ f a)) (h₃ : ∀ a, Nonempty (c ⟶ f a)) :
    IsWeaklyContractible (nerve (StructuredArrow (op b) G.op)) := by
  have hX (X : StructuredArrow (op b) G.op) : G.obj X.right.unop ≤ b := leOfHom X.hom.unop
  have thin {X Y : StructuredArrow (op b) G.op} (p q : X ⟶ Y) : p = q :=
    StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  let ob (a : A) (h : G.obj a ≤ b) : StructuredArrow (op b) G.op :=
    StructuredArrow.mk (Y := op a) (T := G.op) (homOfLE h).op
  let ho {X Y : StructuredArrow (op b) G.op} (h : Nonempty (Y.right.unop ⟶ X.right.unop)) :
      X ⟶ Y := StructuredArrow.homMk h.some.op (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  let F : StructuredArrow (op b) G.op ⥤ StructuredArrow (op b) G.op :=
    { obj X := ob (f X.right.unop) (h₁ _ (hX X))
      map p := ho (hf _ _ p.right.unop)
      map_id _ := thin _ _
      map_comp _ _ := thin _ _ }
  let α : F ⟶ 𝟭 _ := { app X := ho (h₂ _ (hX X)), naturality _ _ _ := thin _ _ }
  let β : F ⟶ (CategoryTheory.Functor.const _).obj (ob c hc) :=
    { app X := ho (h₃ _), naturality _ _ _ := thin _ _ }
  exact isWeaklyContractible_nerve_of_zigzag_const (ob c hc)
    ((Zigzag.of_inv α).trans (Zigzag.of_hom β))

private instance : Quiver.IsThin (AsSmall.{u} (isInjective n).FullSubcategory) := fun _ _ ↦
  ⟨fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩

private theorem nonempty_hom_iff {f g : AsSmall.{u} (isInjective n).FullSubcategory} :
    Nonempty (f ⟶ g) ↔
      Face.vertices (.of (ULift.down f)) ⊆ Face.vertices (.of (ULift.down g)) :=
  Iff.trans ⟨fun ⟨h⟩ ↦ ⟨WithInitial.incl.map h.down⟩, fun ⟨h⟩ ↦ ⟨⟨WithInitial.down h⟩⟩⟩
    (Face.nonempty_hom_iff _ _)

private theorem exists_vertices_eq (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    ∃ f : AsSmall.{u} (isInjective n).FullSubcategory,
      Face.vertices (.of (ULift.down f)) = S := by
  obtain ⟨x, rfl⟩ := Face.vertices_surjective S
  cases x with
  | star => exact absurd hS Finset.not_nonempty_empty
  | of f => exact ⟨⟨f⟩, rfl⟩

private theorem isCofinal_toVertices : IsCofinal (nerveMap (toVertices.{u} n).op) := by
  refine (isCofinal_nerveMap_iff _).2 fun ⟨⟨a, _, ha⟩⟩ ↦ ?_
  have key (f : AsSmall.{u} (isInjective n).FullSubcategory) :
      (toVertices n).obj f ≤ ⟨a, by assumption, ha⟩ ↔ _ := vertexOf_le_iff
  by_cases h : fst a < snd a
  · -- the union with the vertices from `fst a` to `snd a - 1`
    choose F hF using fun f : AsSmall.{u} (isInjective n).FullSubcategory ↦
      exists_vertices_eq (Face.vertices (.of (ULift.down f)) ∪ Finset.Ico (fst a) (snd a))
        ((Finset.nonempty_Ico.2 h).mono Finset.subset_union_right)
    obtain ⟨c, hc⟩ := exists_vertices_eq.{u} _ (Finset.nonempty_Ico.2 h)
    refine isWeaklyContractible_nerve_comma _ (c := c) ((key c).2 ?_) F (fun f g hfg ↦ ?_)
      (fun f hf ↦ (key _).2 ?_) (fun f _ ↦ ?_) fun f ↦ ?_
    · rw [hc]
      exact ⟨fun t ht ↦ (Finset.mem_Ico.1 ht).1, Or.inr ⟨snd a, Finset.right_notMem_Ico, le_rfl⟩⟩
    · rw [nonempty_hom_iff, hF, hF]
      exact Finset.union_subset_union_left (nonempty_hom_iff.1 ⟨hfg⟩)
    · obtain ⟨h₁, h₂⟩ := (key f).1 hf
      obtain ⟨t, ht, ht'⟩ := h₂.resolve_left (Fin.pos_iff_ne_zero.1 ((Fin.zero_le _).trans_lt h))
      rw [hF]
      refine ⟨fun s hs ↦ ?_, Or.inr ⟨t, fun hs ↦ ?_, ht'⟩⟩
      · exact (Finset.mem_union.1 hs).elim (h₁ s) fun hs ↦ (Finset.mem_Ico.1 hs).1
      · exact (Finset.mem_union.1 hs).elim ht fun hs ↦ (Finset.mem_Ico.1 hs).2.not_ge ht'
    · rw [nonempty_hom_iff, hF]
      exact Finset.subset_union_left
    · rw [nonempty_hom_iff, hF, hc]
      exact Finset.subset_union_right
  · -- the greatest face, on the vertices from `fst a`
    obtain ⟨c, hc⟩ := exists_vertices_eq.{u} (Finset.Ici (fst a)) ⟨_, Finset.mem_Ici.2 le_rfl⟩
    have hc' : (toVertices n).obj c ≤ ⟨a, by assumption, ha⟩ := by
      rw [key, hc]
      refine ⟨fun t ht ↦ Finset.mem_Ici.1 ht, or_iff_not_imp_left.2 fun h₀ ↦
        ⟨snd a, fun hs ↦ ?_, le_rfl⟩⟩
      have h' : fst a = snd a := le_antisymm (Finset.mem_Ici.1 hs) (not_lt.1 h)
      exact ha.elim (fun ha ↦ ha h') fun ha ↦ h₀ (h'.symm.trans ha)
    refine isWeaklyContractible_nerve_comma _ hc' (fun _ ↦ c) (fun _ _ _ ↦ ⟨𝟙 _⟩)
      (fun _ _ ↦ hc') (fun f hf ↦ ?_) fun _ ↦ ⟨𝟙 _⟩
    rw [nonempty_hom_iff, hc]
    exact fun t ht ↦ Finset.mem_Ici.2 (((key f).1 hf).1 t ht)

/-- A condition on a map to `Δ[n] ⊗ Δ[n]` from the right cone on the opposite of the category of
nonempty faces of the `n`-simplex. It sends a face to `(i, j)`, where `i` is its least vertex and
`j` is the greatest vertex that is not in the face, or `0` for the whole simplex. It sends the cone
point to `(n, n)`. There is exactly one such map, see `existsUnique_isFaceMap`. -/
structure IsFaceMap (ψ : simplicialJoin (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ)
    (Δ[0] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) ⊗ Δ[n]) : Prop where
  app_face (f : (isInjective n).FullSubcategory) :
    ψ.app _ ((simplicialJoinInl _ _).app _ (nerveVertex (op ⟨f⟩))) =
      gridVertex (f.obj.hom.hom.toOrderHom 0)
        ((Finset.univ.image f.obj.hom.hom.toOrderHom)ᶜ.sup id)
  app_conePoint : ψ.app _ (SSet.yonedaEquiv (simplicialJoinInr _ _)) =
    gridVertex (Fin.last n) (Fin.last n)

private noncomputable def faceMap (n : ℕ) :
    simplicialJoin (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) (Δ[0] : SSet.{u}) ⟶
      (Δ[n] : SSet.{u}) ⊗ Δ[n] :=
  simplicialJoinBifunctor.map (nerveMap (toVertices n).op ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    posetCocone IsInitialVertex (corner n) ≫ (gridIso n).hom

private theorem isFaceMap_faceMap (n : ℕ) : IsFaceMap (faceMap.{u} n) := by
  constructor
  · intro f
    have h : simplicialJoinInl _ _ ≫ faceMap.{u} n = nerveMap (toVertices n).op ≫
        nerveMap (posetSubAboveIncl IsInitialVertex (corner n)) ≫ (gridIso n).hom := by
      rw [faceMap, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        posetCocone_inl_assoc]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans ?_
    refine Eq.trans ?_ (gridIso_hom_app (least f) (gap f))
    exact congrArg ((gridIso n).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · have h : simplicialJoinInr _ _ ≫ faceMap.{u} n =
        SSet.const (gridVertex (Fin.last n) (Fin.last n)) := by
      rw [faceMap, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        posetCocone_inr_assoc, SSet.const_comp, gridIso_hom_app]
    rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]

private theorem IsFaceMap.eq {ψ ψ' : simplicialJoin
    (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) (Δ[0] : SSet.{u}) ⟶ _}
    (h : IsFaceMap ψ) (h' : IsFaceMap ψ') : ψ = ψ' := by
  refine hom_ext_vertices fun z ↦ ?_
  rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨⟨⟨x⟩⟩, rfl⟩ := nerveVertex_surjective x
    exact (h.app_face x).trans (h'.app_face x).symm
  · have hx : (simplicialJoinInr _ _).app _ x = SSet.yonedaEquiv (simplicialJoinInr
        (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) (Δ[0] : SSet.{u})) :=
      congrArg ((simplicialJoinInr _ _).app _)
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    rw [hx, h.app_conePoint, h'.app_conePoint]

/-- There is exactly one map from the faces to the grid with the given values. -/
theorem existsUnique_isFaceMap (n : ℕ) : ∃! ψ : simplicialJoin
    (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) (Δ[0] : SSet.{u}) ⟶ _,
      IsFaceMap ψ :=
  ⟨faceMap n, isFaceMap_faceMap n, fun _ h ↦ h.eq (isFaceMap_faceMap n)⟩

/-- Let `H` be a diagram on `Δ[n] ⊗ Δ[n]` for which the squares on the vertices `k, k + 1` in both
directions are pushouts. Then its restriction to the faces of the `n`-simplex is a colimit cone. -/
theorem IsFaceMap.isColimitDiagram_comp {ψ : simplicialJoin
    (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) (Δ[0] : SSet.{u}) ⟶ _}
    (hψ : IsFaceMap ψ) {H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C}
    (hH : ∀ k : Fin n, IsPushoutSquare (gridSquare k ≫ H)) : IsColimitDiagram (ψ ≫ H) := by
  rw [hψ.eq (isFaceMap_faceMap n), faceMap, Category.assoc, Category.assoc]
  exact (isColimitDiagram_restrict_iff isCofinal_toVertices _).1
    (isColimitDiagram_diagonal hH (Fin.last n))

end HigherAlgebra.Pointed
