module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CatInfinity
-- The library describes the colimit through the opposite model of the quasicategory of
-- quasicategories. Its lemmas that compare the two models are private.
import all HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits

/-!
# Finite diagrams in a filtered colimit of quasicategories

Let a quasicategory be the colimit of a small filtered diagram of quasicategories. We show that a
functor to it from a finite simplicial set factors, up to homotopy, through one of the
quasicategories in the diagram.

The library HigherToposTheory proves this for diagrams on filtered posets and reduces the general
case to them. The proofs there use a model of the opposite of the quasicategory of quasicategories.
We translate the statement to the quasicategory of quasicategories itself.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

/-- The functor of an edge does not depend on the names of the endpoints. -/
private theorem underlying_mk {x y : ambientOppositeCatInfinity.{u} _⦋0⦌} (E : Edge x y)
    (s : ambientOppositeCatInfinity.{u} _⦋1⦌) (h : s = E.edge) :
    ∃ (h1 : catInfinityUnderlying y = catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 0 s))
      (h2 : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 1 s) = catInfinityUnderlying x),
      catInfinityUnderlyingMap E = eqToHom h1 ≫
        catInfinityUnderlyingMap (Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 s)
          (x₁ := ambientOppositeCatInfinity.{u}.δ 0 s) s rfl rfl) ≫ eqToHom h2 := by
  subst h
  obtain ⟨s, rfl, rfl⟩ := E
  exact ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The functor of an edge of quasicategories agrees with the functor that the opposite model
assigns to the opposite edge. -/
private theorem edge_out (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    let s' := SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫
      catInfinity.oppositeIso.{u}.hom)
    ∃ (M N : SmallQuasicategory.{u}) (F : M.1 ⟶ N.1)
      (hSrc : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 0 s') = M.1)
      (hTgt : catInfinityUnderlying (ambientOppositeCatInfinity.{u}.δ 1 s') = N.1),
      catInfinityUnderlyingMap (Edge.mk (x₀ := ambientOppositeCatInfinity.{u}.δ 1 s')
          (x₁ := ambientOppositeCatInfinity.{u}.δ 0 s') s' rfl rfl) =
        eqToHom hSrc ≫ F ≫ eqToHom hTgt.symm ∧
      ((catInfinity.edgeEquiv M N).symm F).val = e := by
  obtain ⟨hSrc, hTgt, hFun⟩ := catInfinityEdgeFunctor_eq_underlyingMap e
  exact ⟨_, _, _, hSrc, hTgt, hFun, by rw [Equiv.symm_apply_apply]; rfl⟩

/-- A functor from a finite simplicial set to the colimit of a small filtered diagram of
quasicategories factors, up to homotopy, through one of the quasicategories in the diagram. The
functor `F` from this quasicategory to the colimit is represented by an edge of the cocone. -/
theorem exists_factorization_of_isColimitDiagram {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K Cardinal.aleph0.{u}) (c : simplicialRightCone K ⟶ catInfinity.{u})
    (hc : IsColimitDiagram c) (A : SSet.{u}) [A.Finite]
    (f : A ⟶ (catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1) :
    ∃ (M : SmallQuasicategory.{u})
      (F : M.1 ⟶ (catInfinity.vertexEquiv
        (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).1) (g : A ⟶ M.1),
      AreHomotopic (g ≫ F) f ∧
      Subcomplex.range ((catInfinity.edgeEquiv M _).symm F).val ≤ Subcomplex.range c ∧
      ∃ k : K _⦋0⦌, M = catInfinity.vertexEquiv
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
  generalize hN : catInfinity.vertexEquiv
    (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) = N at f ⊢
  have : filteredColimitCatInfinity.{u}.Quasicategory := by
    let : ambientOppositeCatInfinity.{u}.Quasicategory :=
      @CategoryTheory.SimplicialNerve.quasicategory
        (ForgetEnrichment SSet.{u + 1} ambientOppositeQuasicategories.{u}) _ _
        ambientOppositeQuasicategories_kanComplex
    exact quasicategory_op
  let cO := catInfinityOppositeCocone (c ≫ forwardCatInfinityIso.hom)
  have hcO : CatInfinityCoconeComponents A cO :=
    catInfinityCoconeComponents_of_smallFilteredPosets A
      (fun P _ _ d hd => EndpointChain.catInfinityCoconeComponents_liftedFilteredPoset P d hd A)
      hK _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso forwardCatInfinityIso.hom) c).2 hc)
  have hNO : catInfinityUnderlying (catInfinityCoconeApex cO) = N.1 := by
    rw [← hN]; exact forwardCatInfinityCocone_apex c
  obtain ⟨j, g, hg⟩ := hcO (f ≫ eqToHom hNO.symm)
  -- The leg of the cocone at `j`, as an edge `e` of the quasicategory of quasicategories.
  let E := catInfinityCoconeEdge cO j
  let t : catInfinity.{u} _⦋1⦌ :=
    SSet.opObjEquiv (catInfinity.oppositeIso.{u}.inv.app (op ⦋1⦌) E.edge)
  let e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} := SSet.yonedaEquiv.symm t
  have hs : SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫
      catInfinity.oppositeIso.{u}.hom) = E.edge := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    have h1 : SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e) =
        catInfinity.oppositeIso.{u}.inv.app (op ⦋1⦌) E.edge := by
      apply SSet.opObjEquiv.injective
      rw [opObjEquiv_yonedaEquiv_opIso_inv_comp]
      exact Equiv.apply_symm_apply _ _
    rw [h1]
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app catInfinity.oppositeIso.{u} (op ⦋1⦌)) _
  obtain ⟨M, N', F, hSrc, hTgt, hFun, hF⟩ := edge_out e
  obtain ⟨k1, k2, hk⟩ := underlying_mk E _ hs
  -- This edge is the image of an edge of the cone.
  have hte : Subcomplex.range e ≤ Subcomplex.range c := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
    let q : (Δ[1] : SSet.{u + 1}) ⟶ simplicialLeftCone K.op :=
      (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ yonedaEquiv.symm j)
    let w : (simplicialRightCone K).op _⦋1⦌ :=
      SSet.yonedaEquiv
        (q ≫ (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
    have hE : E.edge = catInfinity.oppositeIso.{u}.hom.app (op ⦋1⦌)
        ((SSet.opFunctor.map c).app (op ⦋1⦌) w) := by
      have h1 : E.edge = SSet.yonedaEquiv (q ≫ cO) := rfl
      have h2 : cO =
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
            SSet.opFunctor.map c ≫ catInfinity.oppositeIso.{u}.hom :=
        opposite_forwardCatInfinityCocone c
      exact h1.trans ((congrArg (fun z => SSet.yonedaEquiv (q ≫ z)) h2).trans rfl)
    have ht : t = c.app (op ⦋1⦌) (SSet.opObjEquiv w) := by
      have h3 : catInfinity.oppositeIso.{u}.inv.app (op ⦋1⦌) E.edge =
          (SSet.opFunctor.map c).app (op ⦋1⦌) w := by
        rw [hE]
        exact ConcreteCategory.congr_hom
          (Iso.hom_inv_id_app catInfinity.oppositeIso.{u} (op ⦋1⦌)) _
      exact congrArg SSet.opObjEquiv h3
    rw [ht]
    exact ⟨_, rfl⟩
  have hN' : N' = N := Subtype.ext (hTgt.symm.trans (k2.trans hNO))
  subst hN'
  refine ⟨M, F, g ≫ eqToHom (k1.trans hSrc), ?_, hF ▸ hte, SSet.opObjEquiv j, ?_⟩
  · have : N'.1.Quasicategory := N'.2
    have h1 : AreHomotopic (g ≫ catInfinityUnderlyingMap E) (f ≫ eqToHom hNO.symm) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
    have h2 := h1.comp_right (eqToHom hNO)
    rw [hk, hFun] at h2
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc] using h2
  · exact Subtype.ext ((k1.trans hSrc).symm.trans (forwardCatInfinityCocone_stage c j))

end HigherAlgebra.Quasicategory
