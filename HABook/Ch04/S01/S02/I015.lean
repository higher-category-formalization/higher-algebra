module

public import HASpec.Ch04.S01.S02.I015
import HABook.Ch02.S03.S03.I010
import HABook.Ch02.S04.S02.I011
-- Reuse the cone comparison, labeled replacement and restricted Cut construction.
import all HABook.Ch04.S01.S02.I010
import all HABook.Ch04.S01.S02.I011
import all HABook.Ch04.S01.S02.I014
import HigherAlgebra.Operad.Associative
import HigherAlgebra.Operad.Approximation
import HigherAlgebra.Operad.Generalized.Families

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherAlgebra
open HigherAlgebra.Operad HigherToposTheory HigherToposTheory.NerveSimplices
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open Ch04S08S04I001Helpers (AssocOperators)
open SemiSimplexCategory (toSimplexCategory)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

private abbrev nuObj (n : ℕ) : Nu.{u} := ⟨PUnit.unit, pt n⟩
private abbrev semi (n : ℕ) : SemiOp.{u} := op (AsSmall.up.obj ⦋n⦌ₛ)
private abbrev semiBase := restrictedCut.{u} ⋙ nuProjection

/-- Forgetting surjectivity is faithful and preserves the projection legs. -/
private theorem nuProjections (b : ∀ n, Ar.{u} n → (nuObj n ⟶ nuObj 1))
    (hb : ∀ n i, nuProjection.map (b n i) = FinitePointed.ρ (pt n) i) :
    Projections nuProjection nuObj b := by
  refine ⟨fun _ ↦ rfl, ?_, fun n i ↦ (edge_map nuProjection _).trans
    (congrArg (fun f : pt n ⟶ pt 1 ↦ edge f) (hb n i)), ?_⟩
  · rintro ⟨⟨⟩, M⟩
    rfl
  intro n i f hf
  let G := nuInclusion.{u} ⋙ tag
  have h := taggedProjections (fun n j ↦ G.map (b n j)) hb
  exact nuInclusion.map_injective (h.only n i (G.map f) hf)

/-- An adjacent inclusion is determined by its underlying simplex map. -/
private theorem semiProjections (b : ∀ n, Ar.{u} n → (semi n ⟶ semi 1))
    (hb : ∀ n i, toSimplexCategory.map (AsSmall.down.map (b n i).unop) = adjacent i.down) :
    Projections semiBase semi b := by
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rintro ⟨⟨⟨n⟩⟩⟩
    rfl
  · intro n i
    rw [edge_map]
    apply congrArg (fun f : pt.{u} n ⟶ pt 1 ↦ edge f)
    change Ch04S08S04I010Helpers.cutMapFun
      (toSimplexCategory.map (AsSmall.down.map (b n i).unop)) = _
    rw [hb]
    exact cutAdjacent i.down
  · intro n i f hf
    have eq := eq_adjacent_of_cut_eq i.down (toSimplexCategory.map (AsSmall.down.map f.unop))
      (eq_of_edge_eq hf)
    exact congrArg (fun g : ⦋1⦌ₛ ⟶ ⦋n⦌ₛ ↦ (AsSmall.up.map g).op)
      (toSimplexCategory.map_injective (eq.trans (hb n i).symm))

private abbrev nuLabeled := replacementProjection restrictedCut.{u} ⋙ nuProjection

/-- The only possible label at arity one is the identity. -/
private theorem nuLabeled_one (a : Replacement restrictedCut.{u})
    (h : nuLabeled.obj a = pt 1) : a = (replacementInclusion restrictedCut).obj (semi 1) := by
  rcases a with ⟨⟨⟨⟨n⟩⟩⟩, ⟨⟨⟩, M⟩, l⟩
  change M = pt 1 at h
  subst M
  have hn : n = 1 := pointedIso_arity (nuProjection.mapIso l)
  subst n
  have hl : l = Iso.refl _ := by
    apply Iso.ext
    apply nuInclusion.map_injective
    exact congrArg Iso.hom (assocIso_one (nuInclusion.mapIso l))
  subst l
  rfl

private theorem localSemi {b : ∀ n, Ar.{u} n → (semi n ⟶ semi 1)}
    (h : Projections semiBase semi b) (n : ℕ) (i : Ar.{u} n) :
    IsLocallyCocartesianEdge (nerveMap (replacementProjection restrictedCut.{u}) ≫
      nerveMap nuProjection) (edge (b n i) ≫ nerveMap (replacementInclusion restrictedCut)) := by
  let I := replacementInclusion restrictedCut.{u}
  have w : nerveMap (replacementProjection restrictedCut.{u}) ≫ nerveMap nuProjection =
      nerveMap nuLabeled :=
    (nerveFunctor.map_comp (replacementProjection restrictedCut).toCatHom
      nuProjection.toCatHom).symm
  rw [w, edge_map]
  have hm {m k : ℕ} (f : semi.{u} m ⟶ semi k) :
      nuLabeled.map (I.map f) = semiBase.map f := by
    change nuProjection.map (𝟙 _ ≫ restrictedCut.map f ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id]
    rfl
  refine nerveLocallyCocartesian_of_unique nuLabeled (I.map (b n i)) nuLabeled_one ?_ ?_
  · intro g hg
    have unique (f : semi.{u} 1 ⟶ semi 1) (hf : nuLabeled.map (I.map f) = 𝟙 _) :
        f = b 1 ⟨0⟩ := by
      apply h.only
      rw [← hm, hf]
      exact congrArg (fun k : pt.{u} 1 ⟶ pt 1 ↦ edge k) rhoOne.symm
    exact (unique g hg).trans (unique (𝟙 _) ((congrArg nuLabeled.map (I.map_id _)).trans
      (nuLabeled.map_id _))).symm
  · intro g hg
    apply h.only n i (show semi n ⟶ semi 1 from g)
    rw [← hm, show nuLabeled.map (I.map (show semi n ⟶ semi 1 from g)) =
      nuLabeled.map (I.map (b n i)) from hg, hm]
    exact (edge_map semiBase _).symm.trans (h.over n i)

private theorem unarySemi {b : ∀ n, Ar.{u} n → (semi n ⟶ semi 1)}
    {r : ∀ n, Ar.{u} n → (nuObj n ⟶ nuObj 1)}
    (hs : Projections semiBase semi b) (ha : Projections nuProjection nuObj r) :
    IsCategoricalEquivalence (pullback.lift
      (pullback.fst (nerveMap restrictedCut.{u} ≫ nerveMap nuProjection) one ≫
        nerveMap restrictedCut)
      (pullback.snd (nerveMap restrictedCut.{u} ≫ nerveMap nuProjection) one)
      (by rw [Category.assoc, pullback.condition]) :
      _ ⟶ pullback (nerveMap nuProjection.{u}) one) := by
  have w : nerveMap restrictedCut.{u} ≫ nerveMap nuProjection = nerveMap semiBase :=
    (nerveFunctor.map_comp restrictedCut.toCatHom nuProjection.toCatHom).symm
  have : IsIso (pullback.snd (nerveMap restrictedCut.{u} ≫ nerveMap nuProjection) one) := by
    exact (congrArg (fun f : nerve SemiOp.{u} ⟶ FinitePointed.nerve.{u} ↦
      IsIso (pullback.snd f one)) w).mpr hs.unary
  have := ha.unary
  apply IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.of_postcomp _ (pullback.snd _ _) (categoricalEquivalences.of_isIso _)
  rw [pullback.lift_snd]
  exact categoricalEquivalences.of_isIso _

private theorem inertNu (hop : IsInfinityOperad (nerveMap.{u,u} nuProjection.{u}))
    {b : ∀ n, Ar.{u} n → (nuObj n ⟶ nuObj 1)} (h : Projections nuProjection nuObj b)
    (n : ℕ) (i : Ar.{u} n) :
    HASpec.Ch04S05S01.isInertEdge (nerveMap.{u,u} nuProjection.{u}) (edge (b n i)) := by
  obtain ⟨y, e, he, hc⟩ := hop.1 (pt n) (pt 1) _ (FinitePointed.isInert_ρ _ i)
    (ComposableArrows.mk₀ (nuObj n)) (nerveMap_app_mk₀.{u,u} nuProjection (nuObj n))
  have eq := h.edge_eq n i (SSet.yonedaEquiv.symm e.edge)
    ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm he))
  exact ⟨⟨_, _, _, h.over n i, FinitePointed.isInert_ρ _ i⟩, eq ▸ hc⟩

set_option maxHeartbeats 2000000 in
/-- HA 4.1.2.15 (p. 465). Restrict monoid objects along semisimplex Cut. -/
public theorem nonunitalAssocMonoidEquiv : HASpec.nonunitalAssocMonoidEquiv.{u} := by
  unfold HASpec.nonunitalAssocMonoidEquiv
  intro rho A mkA hom rel idRel relId assocRel delta ND NA obj edgeIncl rhoA isCut
    product finite assocMon mon MonA Mon
  let : SmallCategory A := (show SmallCategory Nu.{u} from inferInstance)
  have cutExists : ∃ G : SemiOp.{u} ⥤ Nu.{u}, isCut G ∧
      BundledApprox.{u} (nerveMap.{u,u} nuProjection.{u}) (nerveMap.{u,u} G) := cutSemiSimplexIsApproximation.{u}
  obtain ⟨G, hG, approx⟩ := cutExists
  refine ⟨G, hG, ?_⟩
  -- The two clauses of 4.1.2.14 determine both the pointed map and the fiber order.
  have same : G = restrictedCut.{u} := by
    obtain ⟨ho, hm⟩ := hG
    have h (x : delta) : G.obj x = restrictedCut.obj x := by
      rcases x with ⟨⟨⟨n⟩⟩⟩
      exact ho n
    refine CategoryTheory.Functor.ext h ?_
    rintro ⟨⟨⟨m⟩⟩⟩ ⟨⟨⟨n⟩⟩⟩ f
    obtain ⟨α, rfl⟩ : ∃ α : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ, (AsSmall.up.map α).op = f :=
      ⟨AsSmall.down.map f.unop, rfl⟩
    let a : hom (mkA (pt m)) (mkA (pt n)) :=
      eqToHom (ho m).symm ≫ G.map (AsSmall.up.map α).op ≫ eqToHom (ho n)
    let g : hom (mkA (pt m)) (mkA (pt n)) := restrictedCut.map (AsSmall.up.map α).op
    have hp : a.1.1 = g.1.1 := by
      refine Pointed.Hom.ext (funext fun x ↦ ?_)
      cases x with
      | none => exact a.1.1.map_point.trans g.1.1.map_point.symm
      | some i => exact Option.ext fun j ↦
          ((hm α).1 i j).trans ((restrictedCut_map.{u} α).1 i j).symm
    have hr : a.1.2 = g.1.2 := by
      funext x y
      apply propext
      refine ((hm α).2 x y).trans (Iff.trans ?_ ((restrictedCut_map.{u} α).2 x y).symm)
      exact hp ▸ Iff.rfl
    have eq : a = g := Subtype.ext (Prod.ext hp hr)
    change G.map (AsSmall.up.map α).op = eqToHom (ho m) ≫ g ≫ eqToHom (ho n).symm
    rw [← eq]
    have cancel {X Y X' Y' : Nu.{u}} (f : X ⟶ Y) (p : X = X') (q : Y = Y') :
        f = eqToHom p ≫ (eqToHom p.symm ≫ f ≫ eqToHom q) ≫ eqToHom q.symm := by
      subst X' Y'
      change f = 𝟙 _ ≫ (𝟙 _ ≫ f ≫ 𝟙 _) ≫ 𝟙 _
      rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
    exact cancel (G.map (AsSmall.up.map α).op) (ho m) (ho n)
  subst G
  let iso : nerve AssocOperators.{u} ≅ nerve AssociativeOperators.{u} :=
    nerveFunctor.mapIso
      { hom := assocToSigma.toCatHom
        inv := assocFromSigma.toCatHom
        hom_inv_id := rfl
        inv_hom_id := congrArg Functor.toCatHom assocSigma_inv }
  have over : iso.hom ≫ nerveMap.{u,u} AssociativeOperators.projection =
      nerveMap.{u,u} AssocOperators.projection :=
    (nerveFunctor.map_comp assocToSigma.toCatHom AssociativeOperators.projection.toCatHom).symm
  have hop := nuIsOperad (isInfinityOperad_associative.of_isIso iso.hom over).2
  have hw : HASpec.Ch02S03S03.isWeakApproximation (nerveMap.{u,u} nuProjection.{u})
      (nerveMap restrictedCut) := by
    apply approximationImpliesWeakApproximation _ _ hop
    exact (bundledApprox_iff _ _).1 approx
  have hA := nuProjections.{u} rhoA (fun _ _ ↦ rfl)
  have hD := semiProjections.{u} edgeIncl (by
    intro n i
    apply SimplexCategory.Hom.ext
    ext k
    change Fin 2 at k
    fin_cases k <;> rfl)
  have fac : nerveMap (replacementInclusion restrictedCut.{u}) ≫
      nerveMap (replacementProjection restrictedCut) = nerveMap restrictedCut := by
    exact (nerveFunctor.map_comp (replacementInclusion restrictedCut).toCatHom
      (replacementProjection restrictedCut).toCatHom).symm.trans
      (congrArg nerveMap (replacementInclusion_comp_projection restrictedCut))
  intro C hC hp
  have res := monoidsOfWeakApproximation _ _ _ _ hop hw (unarySemi hD hA) _ _ _ fac
    (replacementInclusion_nerveEquivalence _) (replacementProjection_nerveFibration _) C
    (allProducts hp)
  let span {X : SSet.{u}} (P : (X ⟶ C) → Prop) := fullSubcategory ((ihom X).obj C) fun v ↦
    P ((functionSpaceVertexEquiv X C).symm (HomotopyCategory.objEquiv v))
  let source := span (Tests (nerveMap.{u,u} nuProjection.{u})
    (HASpec.Ch04S05S01.isInertEdge (nerveMap nuProjection)))
  let eligible (e : (Δ[1] : SSet.{u}) ⟶ ND) :=
    IsLocallyCocartesianEdge (nerveMap (replacementProjection restrictedCut.{u}) ≫
      nerveMap nuProjection) (e ≫ nerveMap (replacementInclusion restrictedCut))
  let target := span (Tests (nerveMap restrictedCut.{u} ≫ nerveMap nuProjection) eligible)
  -- Uniqueness identifies the cones themselves, including the nullary cones.
  have src : source = MonA C := by
    apply congrArg (@span NA)
    funext M
    exact propext (hA.tests (inertNu hop hA) M)
  have dst : target = Mon C := by
    apply congrArg (@span ND)
    funext X
    have w : nerveMap restrictedCut.{u} ≫ nerveMap nuProjection = nerveMap semiBase :=
      (nerveFunctor.map_comp restrictedCut.toCatHom nuProjection.toCatHom).symm
    rw [w]
    exact propext (hD.tests (P := eligible) (localSemi hD) X)
  change ∃ θ : (source : SSet.{u}) ⟶ (target : SSet.{u}),
    θ ≫ target.ι = source.ι ≫ (pre (nerveMap restrictedCut.{u})).app C ∧
      IsCategoricalEquivalence θ at res
  rw [src, dst] at res
  exact res

end

end HABook
