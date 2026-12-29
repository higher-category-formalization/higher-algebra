module

public import HigherToposTheory.Chapter3.CatInfinityOpposite
public import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Subcategories of quasicategories and opposites

A replete subcategory of the quasicategory of small quasicategories is given by a condition on
objects and a condition on functors that are invariant under equivalence. We show that a diagram
lies in such a subcategory exactly when a homotopic diagram does. The endpoints of an edge change
by equivalences, and these belong to every replete subcategory.

The functor `catInfinityOpposite` sends a quasicategory to its opposite. On edges it agrees with the
opposite functor only up to homotopy. By the first result it still carries the subcategory
`oppositeSubcategory D` to `D`, and a diagram lies in `oppositeSubcategory D` exactly when its image
lies in `D`.
-/

public section

open CategoryTheory Opposite HigherToposTheory SSet
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Conjugating an edge by isomorphisms of the homotopy category keeps membership. -/
private theorem edge_mem_of_conjugate (D : CatInfinitySubcategory.{u})
    {x y x' y' : catInfinity.{u} _⦋0⦌}
    (e : catInfinity.{u}.Edge x y) (e' : catInfinity.{u}.Edge x' y')
    (a : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (b : HomotopyCategory.mk y ≅ HomotopyCategory.mk y')
    (h : HomotopyCategory.homMk e ≫ b.hom = a.hom ≫ HomotopyCategory.homMk e')
    (he : e.edge ∈ D.subcomplex.obj (op ⦋1⦌)) : e'.edge ∈ D.subcomplex.obj (op ⦋1⦌) := by
  have key : ∀ {s t : catInfinity.{u} _⦋0⦌} (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk t),
      ∃ f : catInfinity.{u}.Edge s t, HomotopyCategory.homMk f = i.hom ∧
        SSet.categoricalEquivalences (edgeFunctor f) := by
    intro s t i
    obtain ⟨f, hf⟩ : ∃ f : catInfinity.{u}.Edge s t, HomotopyCategory.homMk f = i.hom :=
      exists_edge_of_homotopyCategory_hom i.hom
    obtain ⟨g, hg⟩ : ∃ g : catInfinity.{u}.Edge t s, HomotopyCategory.homMk g = i.inv :=
      exists_edge_of_homotopyCategory_hom i.inv
    have : (catInfinity.vertexEquiv s).1.Quasicategory := (catInfinity.vertexEquiv s).2
    have : (catInfinity.vertexEquiv t).1.Quasicategory := (catInfinity.vertexEquiv t).2
    have h1 : AreHomotopic (edgeFunctor f ≫ edgeFunctor g) (𝟙 _) := by
      have := areHomotopic_of_homMk_eq (e₁ := edgeOfFunctor (edgeFunctor f ≫ edgeFunctor g))
        (e₂ := Edge.id s) (by
          rw [← homMk_edgeOfFunctor_comp, edgeOfFunctor_edgeFunctor, edgeOfFunctor_edgeFunctor,
            hf, hg, i.hom_inv_id, HomotopyCategory.homMk_id])
      rwa [edgeFunctor_edgeOfFunctor, edgeFunctor_id] at this
    have h2 : AreHomotopic (edgeFunctor g ≫ edgeFunctor f) (𝟙 _) := by
      have := areHomotopic_of_homMk_eq (e₁ := edgeOfFunctor (edgeFunctor g ≫ edgeFunctor f))
        (e₂ := Edge.id t) (by
          rw [← homMk_edgeOfFunctor_comp, edgeOfFunctor_edgeFunctor, edgeOfFunctor_edgeFunctor,
            hf, hg, i.inv_hom_id, HomotopyCategory.homMk_id])
      rwa [edgeFunctor_edgeOfFunctor, edgeFunctor_id] at this
    exact ⟨f, hf, (categoricalEquivalences_iff_exists_inverse _).2
      ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩⟩
  obtain ⟨hx, hy, hF⟩ := (D.mem_subcomplex_edge_iff e).1 he
  have : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
  have : (catInfinity.vertexEquiv y).1.Quasicategory := (catInfinity.vertexEquiv y).2
  have : (catInfinity.vertexEquiv x').1.Quasicategory := (catInfinity.vertexEquiv x').2
  have : (catInfinity.vertexEquiv y').1.Quasicategory := (catInfinity.vertexEquiv y').2
  obtain ⟨f, hf, hf'⟩ := key a.symm
  obtain ⟨g, hg, hg'⟩ := key b
  obtain ⟨-, -, hf''⟩ := key a
  have hx' : D.obj (catInfinity.vertexEquiv x').1 :=
    (D.obj_iff_of_categoricalEquivalence hf').2 hx
  have hy' : D.obj (catInfinity.vertexEquiv y').1 := D.obj_of_categoricalEquivalence hg' hy
  refine (D.mem_subcomplex_edge_iff e').2 ⟨hx', hy', ?_⟩
  have h3 := areHomotopic_of_homMk_eq
    (e₁ := edgeOfFunctor (edgeFunctor f ≫ edgeFunctor e ≫ edgeFunctor g)) (e₂ := e') (by
      rw [← homMk_edgeOfFunctor_comp, ← homMk_edgeOfFunctor_comp, edgeOfFunctor_edgeFunctor,
        edgeOfFunctor_edgeFunctor, edgeOfFunctor_edgeFunctor, hf, hg, h, Iso.symm_hom,
        Iso.inv_hom_id_assoc])
  rw [edgeFunctor_edgeOfFunctor] at h3
  exact D.hom_of_areHomotopic hx' hy' h3 (D.hom_comp hx' hx hy'
    (D.hom_of_categoricalEquivalence hx' hx hf')
    (D.hom_comp hx hy hy' hF (D.hom_of_categoricalEquivalence hy hy' hg')))

private theorem range_le_iff_edges (D : CatInfinitySubcategory.{u}) {A : SSet.{u + 1}}
    (p : A ⟶ catInfinity.{u}) : Subcomplex.range p ≤ D.subcomplex ↔
      ∀ e : A _⦋1⦌, p.app _ e ∈ D.subcomplex.obj (op ⦋1⦌) := by
  constructor
  · intro h e
    exact h _ ⟨e, rfl⟩
  · rintro h n _ ⟨x, rfl⟩
    refine (D.mem_subcomplex_iff_edges _).2 fun e => ?_
    have := h (A.map e.op x)
    rwa [NatTrans.naturality_apply] at this

/-- A replete subcategory that contains the image of a diagram of quasicategories contains the image
of every homotopic diagram. -/
theorem range_le_subcomplex_of_areHomotopic (D : CatInfinitySubcategory.{u}) {A : SSet.{u + 1}}
    {p q : A ⟶ catInfinity.{u}} (h : AreHomotopic p q)
    (hp : Subcomplex.range p ≤ D.subcomplex) : Subcomplex.range q ≤ D.subcomplex := by
  rw [range_le_iff_edges] at hp ⊢
  intro e
  obtain ⟨i⟩ := h.nonempty_mapHomotopyCategory_iso
  let E := Edge.mk' e
  exact edge_mem_of_conjugate D (E.map p) (E.map q) (i.app (HomotopyCategory.mk _))
    (i.app (HomotopyCategory.mk _))
    (i.hom.naturality (HomotopyCategory.homMk E)) (hp e)

/-- The quasicategories and functors whose opposites lie in a given subcategory. -/
@[expose] def oppositeSubcategory (D : CatInfinitySubcategory.{u}) :
    CatInfinitySubcategory.{u} where
  obj C := D.obj C.op
  hom F := D.hom (opFunctor.map F)
  obj_of_categoricalEquivalence {A B} _ _ _ h := by
    have : A.op.Quasicategory := quasicategory_op
    have : B.op.Quasicategory := quasicategory_op
    exact D.obj_of_categoricalEquivalence ((categoricalEquivalences_op_iff _).2 h)
  hom_id C _ h := by
    have : C.op.Quasicategory := quasicategory_op
    have := D.hom_id C.op h
    rwa [← opFunctor.map_id] at this
  hom_comp {A B E} _ _ _ f g h1 h2 h3 h4 h5 := by
    have : A.op.Quasicategory := quasicategory_op
    have : B.op.Quasicategory := quasicategory_op
    have : E.op.Quasicategory := quasicategory_op
    rw [Functor.map_comp]
    exact D.hom_comp h1 h2 h3 h4 h5
  hom_of_areHomotopic {A B} _ _ _ _ h1 h2 h := by
    have : A.op.Quasicategory := quasicategory_op
    have : B.op.Quasicategory := quasicategory_op
    exact D.hom_of_areHomotopic h1 h2 h.opFunctor_map
  hom_of_categoricalEquivalence {A B} _ _ _ h1 h2 h := by
    have : A.op.Quasicategory := quasicategory_op
    have : B.op.Quasicategory := quasicategory_op
    exact D.hom_of_categoricalEquivalence h1 h2 ((categoricalEquivalences_op_iff _).2 h)

/-- The edge that represents a functor lies in a subcategory exactly when the functor and its two
quasicategories do. -/
theorem range_edge_le_subcomplex_iff (D : CatInfinitySubcategory.{u}) {A B : SmallQuasicategory.{u}}
    (F : A.1 ⟶ B.1) : Subcomplex.range ((catInfinity.edgeEquiv A B).symm F).val ≤ D.subcomplex ↔
      D.obj A.1 ∧ D.obj B.1 ∧ D.hom F := by
  obtain ⟨x, rfl⟩ := catInfinity.vertexEquiv.surjective A
  obtain ⟨y, rfl⟩ := catInfinity.vertexEquiv.surjective B
  have h := D.mem_subcomplex_edge_iff (edgeOfFunctor F)
  rw [edgeFunctor_edgeOfFunctor] at h
  rw [← h]
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  rfl

/-- A diagram of quasicategories lies in `oppositeSubcategory D` exactly when the diagram of
opposite quasicategories lies in `D`. -/
theorem range_le_oppositeSubcategory_iff (D : CatInfinitySubcategory.{u})
    {A : SSet.{u + 1}} (p : A ⟶ catInfinity.{u}) :
    Subcomplex.range p ≤ (oppositeSubcategory D).subcomplex ↔
      Subcomplex.range (p ≫ catInfinityOpposite) ≤ D.subcomplex := by
  rw [range_le_iff_edges, range_le_iff_edges]
  refine forall_congr' fun e => ?_
  let E : catInfinity.{u}.Edge _ _ := Edge.mk' (p.app _ e)
  let F := edgeFunctor E
  have hE : ((catInfinity.edgeEquiv _ _).symm F).val = SSet.yonedaEquiv.symm (p.app _ e) :=
    congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply (coherentNerveEdgeOfEdge E))
  have h1 := range_edge_le_subcomplex_iff (oppositeSubcategory D) F
  have h2 := range_edge_le_subcomplex_iff D (A := oppositeQuasicategory _)
    (B := oppositeQuasicategory _)
    (opFunctor.map F)
  have h3 := areHomotopic_edge_catInfinityOpposite F
  have h4 : Subcomplex.range (((catInfinity.edgeEquiv _ _).symm F).val ≫ catInfinityOpposite) ≤
      D.subcomplex ↔ _ :=
    ⟨range_le_subcomplex_of_areHomotopic D h3,
      range_le_subcomplex_of_areHomotopic D h3.symm⟩
  have h5 := h1.trans (h2.symm.trans h4.symm)
  rw [hE] at h5
  have aux : ∀ (D' : CatInfinitySubcategory.{u}) (x : catInfinity.{u} _⦋1⦌)
      (r : catInfinity.{u} ⟶ catInfinity.{u}),
      Subcomplex.range (SSet.yonedaEquiv.symm x ≫ r) ≤ D'.subcomplex ↔
        r.app _ x ∈ D'.subcomplex.obj (op ⦋1⦌) := by
    intro D' x r
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  have h6 := aux (oppositeSubcategory D) (p.app _ e) (𝟙 _)
  rw [Category.comp_id] at h6
  exact h6.symm.trans (h5.trans (aux D _ _))

end HigherAlgebra.Quasicategory
