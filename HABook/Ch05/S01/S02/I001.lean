module

public import HASpec.Ch05.S01.S02.I001
import HigherAlgebra.SimplicialCategory.TopologicalNerve
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

open CategoryTheory EnrichedCategory HigherAlgebra HigherAlgebra.CoherentNerve
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory HigherToposTheory Limits
open MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HASpec.LittleCubesBifunctorSpec
open scoped Simplicial

universe u

namespace HABook.LittleCubesBifunctorAux

noncomputable section

/-! ### Part 1: Universal product property of `tEProd k k'` -/

set_option backward.isDefEq.respectTransparency false in
private def pairFunctor {k k' : ℕ} {D : TopologicalCategory.{u, u}}
    (F : D ⟶ tE.{u} k) (G : D ⟶ tE.{u} k') : D ⟶ tEProd.{u} k k' :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} D := D.enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE.{u} k) := (tE.{u} k).enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE.{u} k') := (tE.{u} k').enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tEProd.{u} k k') :=
    (tEProd.{u} k k').enrichment
  { obj := fun x ↦ (F.obj x, G.obj x)
    map := fun x y ↦ lift (F.map x y) (G.map x y)
    map_id := fun x ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact (F.map_id x).trans (CartesianMonoidalCategory.lift_fst _ _).symm
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact (G.map_id x).trans (CartesianMonoidalCategory.lift_snd _ _).symm
    map_comp := fun x y z ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · change (eComp CompactlyGeneratedWeakHausdorff.{u} x y z ≫ lift (F.map x z) (G.map x z)) ≫
            fst _ _ =
          (lift (F.map x y) (G.map x y) ⊗ₘ lift (F.map y z) (G.map y z)) ≫
            prodHomComp k k' (F.obj x, G.obj x) (F.obj y, G.obj y) (F.obj z, G.obj z) ≫ fst _ _
        dsimp only [prodHomComp]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
        have h1 : (lift (F.map x y) (G.map x y) ⊗ₘ lift (F.map y z) (G.map y z)) ≫
            lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) =
            F.map x y ⊗ₘ F.map y z := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        exact (F.map_comp x y z).trans
          ((congrArg (· ≫ compHom k (F.obj x) (F.obj y) (F.obj z)) h1.symm).trans
            (Category.assoc _ _ _))
      · change (eComp CompactlyGeneratedWeakHausdorff.{u} x y z ≫ lift (F.map x z) (G.map x z)) ≫
            snd _ _ =
          (lift (F.map x y) (G.map x y) ⊗ₘ lift (F.map y z) (G.map y z)) ≫
            prodHomComp k k' (F.obj x, G.obj x) (F.obj y, G.obj y) (F.obj z, G.obj z) ≫ snd _ _
        dsimp only [prodHomComp]
        rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        have h2 : (lift (F.map x y) (G.map x y) ⊗ₘ lift (F.map y z) (G.map y z)) ≫
            lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
            G.map x y ⊗ₘ G.map y z := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        exact (G.map_comp x y z).trans
          ((congrArg (· ≫ compHom k' (G.obj x) (G.obj y) (G.obj z)) h2.symm).trans
            (Category.assoc _ _ _)) }

set_option backward.isDefEq.respectTransparency false in
private theorem pairFunctor_comp_tProj₁ {k k' : ℕ} {D : TopologicalCategory.{u, u}}
    (F : D ⟶ tE.{u} k) (G : D ⟶ tE.{u} k') :
    pairFunctor F G ≫ tProj₁.{u} k k' = F := by
  let : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} D := D.enrichment
  let : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE.{u} k) := (tE.{u} k).enrichment
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  exact CartesianMonoidalCategory.lift_fst (F.map x y) (G.map x y)

set_option backward.isDefEq.respectTransparency false in
private theorem pairFunctor_comp_tProj₂ {k k' : ℕ} {D : TopologicalCategory.{u, u}}
    (F : D ⟶ tE.{u} k) (G : D ⟶ tE.{u} k') :
    pairFunctor F G ≫ tProj₂.{u} k k' = G := by
  let : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} D := D.enrichment
  let : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE.{u} k') := (tE.{u} k').enrichment
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  exact CartesianMonoidalCategory.lift_snd (F.map x y) (G.map x y)

set_option backward.isDefEq.respectTransparency false in
private theorem tEProd_hom_ext {k k' : ℕ} {D : TopologicalCategory.{u, u}}
    {H₁ H₂ : D ⟶ tEProd.{u} k k'}
    (h₁ : H₁ ≫ tProj₁.{u} k k' = H₂ ≫ tProj₁.{u} k k')
    (h₂ : H₁ ≫ tProj₂.{u} k k' = H₂ ≫ tProj₂.{u} k k') : H₁ = H₂ := by
  let : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} D := D.enrichment
  let : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tEProd.{u} k k') :=
    (tEProd.{u} k k').enrichment
  have hobj : ∀ x, H₁.obj x = H₂.obj x := fun x ↦
    Prod.ext (congrArg (fun K : D ⟶ tE.{u} k ↦ K.obj x) h₁)
      (congrArg (fun K : D ⟶ tE.{u} k' ↦ K.obj x) h₂)
  have hmap : ∀ {C' : TopologicalCategory.{u, u}} (L₁ L₂ : D ⟶ C'),
      L₁ = L₂ → ∀ x y, HEq (L₁.map x y) (L₂.map x y) := by
    rintro C' L _ rfl _ _; exact HEq.rfl
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} hobj fun x y ↦ ?_
  have haux : ∀ {p q p' q' : FinitePointed.{u} × FinitePointed.{u}} (hp : p = p') (hq : q = q')
      (f : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ⟶
        (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2))
      (g : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) ⟶
        (HomSpace k p'.1 q'.1 ⊗ HomSpace k' p'.2 q'.2)),
      HEq (f ≫ fst _ _) (g ≫ fst _ _) →
      HEq (f ≫ snd _ _) (g ≫ snd _ _) →
      f ≫ eqToHom (by rw [hp, hq]) = g := by
    rintro p q _ _ rfl rfl f g hf hg
    rw [eqToHom_refl, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · exact eq_of_heq hf
    · exact eq_of_heq hg
  exact haux (hobj x) (hobj y) (H₁.map x y) (H₂.map x y)
    (hmap (H₁ ≫ tProj₁.{u} k k') (H₂ ≫ tProj₁.{u} k k') h₁ x y)
    (hmap (H₁ ≫ tProj₂.{u} k k') (H₂ ≫ tProj₂.{u} k k') h₂ x y)

/-! ### Part 2: Compatibility of `tRho` with `smashFin` -/

set_option backward.isDefEq.respectTransparency false in
private theorem smashFin_nerveMap_prod' {M N M' N' : FinitePointed.{u}}
    (f : M ⟶ M') (g : N ⟶ N') :
    (nerveMap smashFin.{u}).app (op ⦋1⦌)
      ((ComposableArrows.mk₁ f).prod' (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (smashMap f g) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rho_comm_base (k k' : ℕ) :
    topologicalNerveMap (tRho.{u} k k') ≫ proj.{u} (k + k') =
      lift (topologicalNerveMap (tProj₁.{u} k k')) (topologicalNerveMap (tProj₂.{u} k k')) ≫
        (proj.{u} k ⊗ₘ proj.{u} k') ≫
          nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFin.{u} := by
  let P := tEProd.{u} k k'
  let F₁₂ : P ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u} :=
    tRho.{u} k k' ≫ tForget.{u} (k + k')
  let F₁ : P ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u} :=
    tProj₁.{u} k k' ≫ tForget.{u} k
  let F₂ : P ⟶ TopologicalCategory.discreteTopologicalCategory FinitePointed.{u} :=
    tProj₂.{u} k k' ≫ tForget.{u} k'
  have hLHS : topologicalNerveMap (tRho.{u} k k') ≫ proj.{u} (k + k') =
      toNerve (singularToDiscrete F₁₂) := by
    change (topologicalNerveFunctor.map (tRho.{u} k k') ≫
        (topologicalNerveFunctor.map (tForget.{u} (k + k')) ≫
          (discreteTopologicalNerveIso FinitePointed.{u}).inv)) = _
    rw [← Category.assoc, ← topologicalNerveFunctor.map_comp]
    exact topologicalToNerve_eq_toNerve F₁₂
  have hP₁ : topologicalNerveMap (tProj₁.{u} k k') ≫ proj.{u} k =
      toNerve (singularToDiscrete F₁) := by
    change (topologicalNerveFunctor.map (tProj₁.{u} k k') ≫
        (topologicalNerveFunctor.map (tForget.{u} k) ≫
          (discreteTopologicalNerveIso FinitePointed.{u}).inv)) = _
    rw [← Category.assoc, ← topologicalNerveFunctor.map_comp]
    exact topologicalToNerve_eq_toNerve F₁
  have hP₂ : topologicalNerveMap (tProj₂.{u} k k') ≫ proj.{u} k' =
      toNerve (singularToDiscrete F₂) := by
    change (topologicalNerveFunctor.map (tProj₂.{u} k k') ≫
        (topologicalNerveFunctor.map (tForget.{u} k') ≫
          (discreteTopologicalNerveIso FinitePointed.{u}).inv)) = _
    rw [← Category.assoc, ← topologicalNerveFunctor.map_comp]
    exact topologicalToNerve_eq_toNerve F₂
  have hLift : lift (topologicalNerveMap (tProj₁.{u} k k')) (topologicalNerveMap (tProj₂.{u} k k')) ≫
      (proj.{u} k ⊗ₘ proj.{u} k') =
      lift (toNerve (singularToDiscrete F₁)) (toNerve (singularToDiscrete F₂)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, hP₁]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd, hP₂]
  rw [hLHS, ← Category.assoc (lift _ _), hLift]
  refine nerve_hom_ext_of_edges fun s ↦ ?_
  let SC := cgSingularEnrichmentFunctor.{u}.obj P
  let s' : (simplicialNerveFunctor.obj SC) _⦋1⦌ := s
  let m := arrow (C := SC) s' 0 1 (by decide)
  have hL : (toNerve (singularToDiscrete F₁₂)).app (op ⦋1⦌) s' =
      ComposableArrows.mk₁ (baseMap (singularToDiscrete F₁₂) m) :=
    toNerve_app_one (singularToDiscrete F₁₂) s'
  have h1 : (toNerve (singularToDiscrete F₁)).app (op ⦋1⦌) s' =
      ComposableArrows.mk₁ (baseMap (singularToDiscrete F₁) m) :=
    toNerve_app_one (singularToDiscrete F₁) s'
  have h2 : (toNerve (singularToDiscrete F₂)).app (op ⦋1⦌) s' =
      ComposableArrows.mk₁ (baseMap (singularToDiscrete F₂) m) :=
    toNerve_app_one (singularToDiscrete F₂) s'
  have hpair : (lift (toNerve (singularToDiscrete F₁))
      (toNerve (singularToDiscrete F₂))).app (op ⦋1⦌) s' =
      ((toNerve (singularToDiscrete F₁)).app (op ⦋1⦌) s',
        (toNerve (singularToDiscrete F₂)).app (op ⦋1⦌) s') := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (toNerve (singularToDiscrete F₁))
          (toNerve (singularToDiscrete F₂))) (op ⦋1⦌)) s'
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (toNerve (singularToDiscrete F₁))
          (toNerve (singularToDiscrete F₂))) (op ⦋1⦌)) s'
  change (toNerve (singularToDiscrete F₁₂)).app (op ⦋1⦌) s' =
    (nerveMap smashFin.{u}).app (op ⦋1⦌)
      ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app (op ⦋1⦌)
        ((lift (toNerve (singularToDiscrete F₁))
          (toNerve (singularToDiscrete F₂))).app (op ⦋1⦌) s'))
  rw [hpair, nerveProdComparison_app, hL, h1, h2]
  have hm12 := (singularToDiscrete_baseMap_apply F₁₂ m (simplexBasepoint ⦋0⦌)).symm
  have hm1 := (singularToDiscrete_baseMap_apply F₁ m (simplexBasepoint ⦋0⦌)).symm
  have hm2 := (singularToDiscrete_baseMap_apply F₂ m (simplexBasepoint ⦋0⦌)).symm
  rw [hm12, hm1, hm2]
  exact (smashFin_nerveMap_prod' _ _).symm

/-! ### Part 3: Inert maps and coCartesian edges in `E m` -/

private abbrev IsInertMap {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

private theorem inert_smashMap {M N M' N' : FinitePointed.{u}}
    {f : M ⟶ M'} {g : N ⟶ N'} (hf : IsInertMap f) (hg : IsInertMap g) :
    IsInertMap (smashMap f g) := by
  intro c
  obtain ⟨x, hx, hux⟩ := hf ⟨(finProdFinEquiv.symm c.down).1⟩
  obtain ⟨y, hy, huy⟩ := hg ⟨(finProdFinEquiv.symm c.down).2⟩
  cases x with
  | none => exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none _).symm
  | some a =>
    cases y with
    | none => exact absurd (g.map_point.symm.trans hy) (Option.some_ne_none _).symm
    | some b =>
      refine ⟨some (HASpec.LittleCubesBifunctorSpec.pair a b), ?_, ?_⟩
      · change ((f.toFun (some ⟨(finProdFinEquiv.symm
            (HASpec.LittleCubesBifunctorSpec.pair a b).down).1⟩)).bind fun u ↦
          (g.toFun (some ⟨(finProdFinEquiv.symm
            (HASpec.LittleCubesBifunctorSpec.pair a b).down).2⟩)).map
              (HASpec.LittleCubesBifunctorSpec.pair u)) = some c
        dsimp only [HASpec.LittleCubesBifunctorSpec.pair]
        rw [Equiv.symm_apply_apply]
        change (f.toFun (some a)).bind
          (fun u ↦ (g.toFun (some b)).map (HASpec.LittleCubesBifunctorSpec.pair u)) = some c
        rw [hx, hy]
        change some (HASpec.LittleCubesBifunctorSpec.pair ⟨(finProdFinEquiv.symm c.down).1⟩
          ⟨(finProdFinEquiv.symm c.down).2⟩) = some c
        congr 1; apply ULift.ext; exact finProdFinEquiv.apply_symm_apply c.down
      · intro z hz
        cases z with
        | none => cases hz
        | some p =>
          let hsp := splitFiber f g c ⟨p, hz⟩
          have hp1 : some hsp.1.1 = some a := hux _ hsp.1.2
          have hp2 : some hsp.2.1 = some b := huy _ hsp.2.2
          congr 1; apply ULift.ext; apply finProdFinEquiv.symm.injective
          apply Prod.ext
          · have h1 := Option.some.inj hp1
            rw [← splitFiber_fst_val f g c ⟨p, hz⟩, h1]
            change a.down = (finProdFinEquiv.symm (finProdFinEquiv (a.down, b.down))).1
            rw [Equiv.symm_apply_apply]
          · have h2 := Option.some.inj hp2
            rw [← splitFiber_snd_val f g c ⟨p, hz⟩, h2]
            change b.down = (finProdFinEquiv.symm (finProdFinEquiv (a.down, b.down))).2
            rw [Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem lift_rho_proj_eq_nerveEdge {k k' : ℕ}
    {ρ : E.{u} k ⊗ E.{u} k' ⟶ E.{u} (k + k')}
    (hρ : ρ ≫ proj.{u} (k + k') =
      (proj.{u} k ⊗ₘ proj.{u} k') ≫
        nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFin.{u})
    {α : (Δ[1] : SSet.{u}) ⟶ E.{u} k} {β : (Δ[1] : SSet.{u}) ⟶ E.{u} k'}
    {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {g : M' ⟶ N'}
    (hα : α ≫ proj.{u} k = nerveEdge f) (hβ : β ≫ proj.{u} k' = nerveEdge g) :
    (lift α β ≫ ρ) ≫ proj.{u} (k + k') = nerveEdge (smashMap f g) := by
  rw [Category.assoc, hρ, ← Category.assoc (lift α β)]
  have h1 : lift α β ≫ (proj.{u} k ⊗ₘ proj.{u} k') = lift (nerveEdge f) (nerveEdge g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, hα]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd, hβ]
  rw [h1]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have hpair : SSet.yonedaEquiv (lift (nerveEdge f) (nerveEdge g)) =
      (SSet.yonedaEquiv (nerveEdge f), SSet.yonedaEquiv (nerveEdge g)) := by
    apply Prod.ext
    · have hf1 := congrArg SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift_fst (nerveEdge f) (nerveEdge g))
      rw [SSet.yonedaEquiv_comp] at hf1
      exact hf1
    · have hg1 := congrArg SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift_snd (nerveEdge f) (nerveEdge g))
      rw [SSet.yonedaEquiv_comp] at hg1
      exact hg1
  change (nerveMap smashFin.{u}).app (op ⦋1⦌)
      ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (nerveEdge f) (nerveEdge g)))) =
    SSet.yonedaEquiv (nerveEdge (smashMap f g))
  rw [hpair]
  have hpc : (nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app (op ⦋1⦌)
      ((SSet.yonedaEquiv (nerveEdge f), SSet.yonedaEquiv (nerveEdge g)) :
        (nerve FinitePointed.{u} ⊗ nerve FinitePointed.{u}) _⦋1⦌) =
      (SSet.yonedaEquiv (nerveEdge f)).prod' (SSet.yonedaEquiv (nerveEdge g)) :=
    nerveProdComparison_app FinitePointed.{u} FinitePointed.{u} (op ⦋1⦌) _
  have hf_y : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve FinitePointed.{u})) (ComposableArrows.mk₁ f)
  have hg_y : SSet.yonedaEquiv (nerveEdge g) = ComposableArrows.mk₁ g :=
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve FinitePointed.{u})) (ComposableArrows.mk₁ g)
  have hfg_y : SSet.yonedaEquiv (nerveEdge (smashMap f g)) = ComposableArrows.mk₁ (smashMap f g) :=
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve FinitePointed.{u}))
      (ComposableArrows.mk₁ (smashMap f g))
  rw [hpc, hf_y, hg_y, hfg_y]
  exact smashFin_nerveMap_prod' f g

open Classical in
private def projCoord {m : ℕ} {A D : FinitePointed.{u}} (α₀ : A ⟶ D)
    (r : ULift.{u} (Fin D.arity)) (a : fiber α₀ r) (d : Fin m) (x : HomType m A D) : ℝ × ℝ :=
  if h : x.1 = α₀ then (x.2 r).1 ⟨a.1, h.symm ▸ a.2⟩ d else (0, 0)

private theorem continuous_projCoord {m : ℕ} {A D : FinitePointed.{u}} (α₀ : A ⟶ D)
    (r : ULift.{u} (Fin D.arity)) (a : fiber α₀ r) (d : Fin m) :
    Continuous (projCoord (m := m) α₀ r a d) := by
  refine continuous_sigma fun α ↦ ?_
  by_cases h : α = α₀
  · subst h
    dsimp only [projCoord]
    simp only [↓reduceDIte]
    exact (continuous_apply d).comp ((continuous_apply a).comp
      (continuous_subtype_val.comp (continuous_apply r)))
  · dsimp only [projCoord]
    simp only [h, ↓reduceDIte]
    exact continuous_const

private def inertPreimage {A B : FinitePointed.{u}} {h : A ⟶ B} (hh : IsInertMap h)
    (q : ULift.{u} (Fin B.arity)) : fiber h q :=
  match hmatch : Classical.choose (hh q) with
  | none => False.elim (by
      have hx : h.toFun (Classical.choose (hh q)) = some q := (Classical.choose_spec (hh q)).1
      rw [hmatch, h.map_point] at hx; cases hx)
  | some a => ⟨a, by
      have hx : h.toFun (Classical.choose (hh q)) = some q := (Classical.choose_spec (hh q)).1
      rwa [hmatch] at hx⟩

private theorem inert_fiber_subsingleton {A B : FinitePointed.{u}} {h : A ⟶ B} (hh : IsInertMap h)
    (q : ULift.{u} (Fin B.arity)) (a₁ a₂ : fiber h q) : a₁ = a₂ :=
  Subtype.ext (Option.some.inj ((hh q).unique a₁.2 a₂.2))

private def idInertRect (m : ℕ) {A B : FinitePointed.{u}} (h : A ⟶ B) (hh : IsInertMap h) :
    HomType m A B :=
  ⟨h, fun q ↦ ⟨fun _ _ ↦ (1, 0),
    ⟨fun _ _ ↦ by norm_num, fun q₁ q₂ hq ↦ by
      apply Prod.ext
      · funext d; apply Subtype.ext; have hd := congrFun hq d; linarith
      · exact inert_fiber_subsingleton hh q q₁.2 q₂.2⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isDegreewiseCocartesian_idInertRect (m : ℕ) {A B : FinitePointed.{u}}
    (h : A ⟶ B) (hh : IsInertMap h) :
    IsDegreewiseCocartesian (singularToDiscrete (tForget.{u} m)) (A := A) (B := B)
      (singMk (X := HomSpace m A B) (n := op ⦋0⦌) (ContinuousMap.const _ (idInertRect m h hh))) := by
  intro D n g ψ hψ
  let m₁ : (cgSingular.obj (HomSpace m A B)) _⦋0⦌ :=
    singMk (ContinuousMap.const _ (idInertRect m h hh))
  have hm₁_base : baseMap (singularToDiscrete (tForget.{u} m)) (A := A) (B := B) m₁ = h := by
    rw [← singularToDiscrete_baseMap_apply (tForget.{u} m) m₁ (simplexBasepoint ⦋0⦌)]
    change (singEval m₁ (simplexBasepoint ⦋0⦌)).1 = h
    rw [singEval_singMk]; rfl
  have hψ_eq : ∀ t : SimplexCategory.toTop.{u}.obj n.unop, (singEval ψ t).1 = h ≫ g := by
    intro t
    have h1 := singularToDiscrete_baseMap_apply (tForget.{u} m) (x := A) (y := D) ψ t
    exact h1.trans (hψ.trans (congrArg (· ≫ g) hm₁_base))
  let liftFib (r : ULift.{u} (Fin D.arity)) (q : fiber g r) : fiber (h ≫ g) r :=
    ⟨(inertPreimage hh q.1).1, (congrArg g.toFun (inertPreimage hh q.1).2).trans q.2⟩
  have liftFib_inj (r : ULift.{u} (Fin D.arity)) : Function.Injective (liftFib r) := by
    intro q₁ q₂ hq
    have h1 : (inertPreimage hh q₁.1).1 = (inertPreimage hh q₂.1).1 := congrArg Subtype.val hq
    apply Subtype.ext
    exact Option.some.inj ((inertPreimage hh q₁.1).2.symm.trans
      ((congrArg (fun z ↦ h.toFun (some z)) h1).trans (inertPreimage hh q₂.1).2))
  let χ_fun (t : SimplexCategory.toTop.{u}.obj n.unop) : HomType m B D :=
    ⟨g, fun r ↦ ⟨fun q d ↦ projCoord (h ≫ g) r (liftFib r q) d (singEval ψ t),
      ⟨fun q d ↦ by
        dsimp only [projCoord]
        simp only [hψ_eq t, ↓reduceDIte]
        exact ((singEval ψ t).2 r).2.1 _ d,
      fun p₁ p₂ hp ↦ by
        have h2 : (p₁.1, (⟨(liftFib r p₁.2).1, (hψ_eq t).symm ▸ (liftFib r p₁.2).2⟩ :
              fiber (singEval ψ t).1 r)) =
            (p₂.1, (⟨(liftFib r p₂.2).1, (hψ_eq t).symm ▸ (liftFib r p₂.2).2⟩ :
              fiber (singEval ψ t).1 r)) :=
          ((singEval ψ t).2 r).2.2 (by
            funext d
            have hd := congrFun hp d
            dsimp only [projCoord] at hd
            simp only [hψ_eq t, ↓reduceDIte] at hd
            exact hd)
        apply Prod.ext
        · exact congrArg (Prod.fst : Cube m × fiber (singEval ψ t).1 r → Cube m) h2
        · apply liftFib_inj r
          apply Subtype.ext
          exact congrArg (fun z : fiber (singEval ψ t).1 r ↦ z.1)
            (congrArg (Prod.snd : Cube m × fiber (singEval ψ t).1 r → fiber (singEval ψ t).1 r) h2)⟩⟩⟩
  have hχ_cont : Continuous χ_fun := by
    refine continuous_sigmaMk.comp ?_
    refine continuous_pi fun r ↦ Continuous.subtype_mk ?_ _
    refine continuous_pi fun q ↦ continuous_pi fun d ↦ ?_
    exact (continuous_projCoord (h ≫ g) r (liftFib r q) d).comp (singEval_continuous ψ)
  let χ : (cgSingular.obj (HomSpace m B D)).obj n := singMk ⟨χ_fun, hχ_cont⟩
  have hχ_base : baseMap (singularToDiscrete (tForget.{u} m)) (A := B) (B := D) χ = g := by
    rw [← singularToDiscrete_baseMap_apply (tForget.{u} m) χ (simplexBasepoint n.unop)]
    change (singEval χ (simplexBasepoint n.unop)).1 = g
    rw [singEval_singMk]; rfl
  have hχ_comp : comp (C := cgSingularEnrichmentFunctor.{u}.obj (tE.{u} m))
      (constSimplex m₁ n) χ = ψ := by
    apply singEval_ext
    intro t
    rw [singEval_comp (C := tE.{u} m), singEval_constSimplex, singEval_singMk, singEval_singMk]
    refine homType_ext (hψ_eq t).symm fun r a d ↦ ?_
    have ha_hg : (h ≫ g).toFun (some a.1) = some r :=
      (congrArg (fun α : A ⟶ D ↦ α.toFun (some a.1)) (hψ_eq t)).symm.trans a.2
    change ((compRect m (idInertRect m h hh, χ_fun t)).2 r).1 ⟨a.1, ha_hg⟩ d =
      ((singEval ψ t).2 r).1 a d
    dsimp only [compRect, idInertRect, χ_fun, projCoord]
    let md := mid h g ⟨a.1, ha_hg⟩
    have ha_eq : liftFib r md.1 = ⟨a.1, ha_hg⟩ := by
      apply Subtype.ext
      have hmd : h.toFun (some md.2.1) = some md.1.1 := md.2.2
      have hmd_val : md.2.1 = a.1 := by
        dsimp only [md, mid]
        split
        · rename_i hnone
          have ha := ha_hg
          change g.toFun (h.toFun (some a.1)) = some r at ha
          rw [hnone, g.map_point] at ha; cases ha
        · rfl
      rw [hmd_val] at hmd
      exact Option.some.inj ((hh md.1.1).unique (inertPreimage hh md.1.1).2 hmd)
    simp only [hψ_eq t, ↓reduceDIte]
    have hrec : ∀ (b₁ b₂ : fiber (h ≫ g) r), b₁ = b₂ →
        ((singEval ψ t).2 r).1 ⟨b₁.1, (hψ_eq t).symm ▸ b₁.2⟩ d =
          ((singEval ψ t).2 r).1 ⟨b₂.1, (hψ_eq t).symm ▸ b₂.2⟩ d := by
      rintro _ _ rfl; rfl
    have hval := hrec (liftFib r md.1) ⟨a.1, ha_hg⟩ ha_eq
    apply Prod.ext
    · dsimp only; rw [mul_one]; exact congrArg Prod.fst hval
    · dsimp only; rw [mul_zero, zero_add]; exact congrArg Prod.snd hval
  refine ⟨χ, ⟨hχ_base, hχ_comp⟩, fun χ' ⟨hχ'_base, hχ'_comp⟩ ↦ ?_⟩
  apply singEval_ext
  intro t
  have hχ'_1 : (singEval χ' t).1 = g := by
    have h1 := singularToDiscrete_baseMap_apply (tForget.{u} m) (x := B) (y := D) χ' t
    exact h1.trans hχ'_base
  have hcomp_t : compRect m (idInertRect m h hh, singEval χ' t) = singEval ψ t := by
    have hc := congrArg (fun z ↦ singEval z t) hχ'_comp
    rw [singEval_comp (C := tE.{u} m), singEval_constSimplex, singEval_singMk] at hc
    exact hc
  dsimp only [χ]
  rw [singEval_singMk]
  refine homType_ext hχ'_1 fun r q d ↦ ?_
  dsimp only [χ_fun, projCoord]
  simp only [hψ_eq t, ↓reduceDIte]
  have hq_comp : (compRect m (idInertRect m h hh, singEval χ' t)).1.toFun
      (some (liftFib r q).1) = some r :=
    (congrArg (fun x : HomType m A D ↦ x.1.toFun (some (liftFib r q).1)) hcomp_t).trans
      ((congrArg (fun α : A ⟶ D ↦ α.toFun (some (liftFib r q).1)) (hψ_eq t)).trans
        (liftFib r q).2)
  have hcomp_coord : ((compRect m (idInertRect m h hh, singEval χ' t)).2 r).1
      ⟨(liftFib r q).1, hq_comp⟩ d =
      ((singEval ψ t).2 r).1 ⟨(liftFib r q).1, (hψ_eq t).symm ▸ (liftFib r q).2⟩ d := by
    have hgen : ∀ {x y : HomType m A D} (hxy : x = y)
        (hx : x.1.toFun (some (liftFib r q).1) = some r)
        (hy : y.1.toFun (some (liftFib r q).1) = some r),
        (x.2 r).1 ⟨(liftFib r q).1, hx⟩ d = (y.2 r).1 ⟨(liftFib r q).1, hy⟩ d := by
      rintro x _ rfl _ _; rfl
    exact hgen hcomp_t hq_comp _
  rw [← hcomp_coord]
  dsimp only [compRect, idInertRect]
  have hmid : mid h (singEval χ' t).1 ⟨(liftFib r q).1, hq_comp⟩ =
      ⟨⟨q.1, hχ'_1.symm ▸ q.2⟩, ⟨(liftFib r q).1, (inertPreimage hh q.1).2⟩⟩ :=
    mid_eq h (singEval χ' t).1 ⟨(liftFib r q).1, hq_comp⟩ q.1 (inertPreimage hh q.1).2
  rw [hmid]
  apply Prod.ext <;> dsimp only
  · rw [mul_one]; rfl
  · rw [mul_zero, zero_add]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_path_to_idInertRect (m : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ E.{u} m)
    {M N : FinitePointed.{u}} {h : M ⟶ N} (he : e ≫ proj.{u} m = nerveEdge h)
    (hh : IsInertMap h) :
    let SC := cgSingularEnrichmentFunctor.{u}.obj (tE.{u} m)
    let e_s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj SC := e
    let x := (simplicialNerveFunctor.obj SC).δ (1 : Fin 2) (SSet.yonedaEquiv e_s)
    let y := (simplicialNerveFunctor.obj SC).δ (0 : Fin 2) (SSet.yonedaEquiv e_s)
    let e' : SSet.Edge x y := SSet.Edge.mk' (SSet.yonedaEquiv e_s)
    let A : SC := coherentNerveVertexEquiv SC x
    let B : SC := coherentNerveVertexEquiv SC y
    ∃ (m₁ : (A ⟶[SSet.{u}] B) _⦋0⦌) (γ : (A ⟶[SSet.{u}] B) _⦋1⦌),
      (A ⟶[SSet.{u}] B).δ 1 γ = m₁ ∧
      (A ⟶[SSet.{u}] B).δ 0 γ = edgeMap e' ∧
      IsDegreewiseCocartesian (singularToDiscrete (tForget.{u} m)) m₁ := by
  let SC := cgSingularEnrichmentFunctor.{u}.obj (tE.{u} m)
  let e_s : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj SC := e
  let x := (simplicialNerveFunctor.obj SC).δ (1 : Fin 2) (SSet.yonedaEquiv e_s)
  let y := (simplicialNerveFunctor.obj SC).δ (0 : Fin 2) (SSet.yonedaEquiv e_s)
  let e' : SSet.Edge x y := SSet.Edge.mk' (SSet.yonedaEquiv e_s)
  let A : FinitePointed.{u} := coherentNerveVertexEquiv SC x
  let B : FinitePointed.{u} := coherentNerveVertexEquiv SC y
  let f₀ : HomType m A B := singEval (X := HomSpace m A B) (edgeMap e') (simplexBasepoint ⦋0⦌)
  have hf₀_inert : IsInertMap f₀.1 := by
    have h1 : (toNerve (singularToDiscrete (tForget.{u} m))).app (op ⦋1⦌) e'.edge =
        ComposableArrows.mk₁ h := by
      have hy := congrArg SSet.yonedaEquiv he
      rw [SSet.yonedaEquiv_comp] at hy
      dsimp only [proj] at hy
      rw [topologicalToNerve_eq_toNerve (tForget.{u} m)] at hy
      exact hy
    have h2 : ComposableArrows.mk₁ (baseMap (singularToDiscrete (tForget.{u} m)) (edgeMap e')) =
        ComposableArrows.mk₁ h := by
      have h3 := toNerve_app_yonedaEquiv (singularToDiscrete (tForget.{u} m)) e'.toCoherentNerveEdge
      have h4 : SSet.yonedaEquiv e'.toCoherentNerveEdge.val = e'.edge := Equiv.apply_symm_apply _ _
      rw [h4] at h3
      exact h3.symm.trans h1
    have hf₀_1 : f₀.1 = baseMap (singularToDiscrete (tForget.{u} m)) (edgeMap e') :=
      singularToDiscrete_baseMap_apply (tForget.{u} m) (edgeMap e') (simplexBasepoint ⦋0⦌)
    rw [hf₀_1]
    have hgen : ∀ {A' B' : FinitePointed.{u}} (f' : A' ⟶ B'),
        ComposableArrows.mk₁ f' = ComposableArrows.mk₁ h → IsInertMap f' := by
      intro A' B' f' hmk
      obtain rfl : A' = M := congrArg (fun c : ComposableArrows FinitePointed.{u} 1 ↦ c.obj 0) hmk
      obtain rfl : B' = N := congrArg (fun c : ComposableArrows FinitePointed.{u} 1 ↦ c.obj 1) hmk
      rw [mk₁_injective hmk]
      exact hh
    exact hgen _ h2
  let m₁ : (cgSingular.obj (HomSpace m A B)) _⦋0⦌ :=
    singMk (ContinuousMap.const _ (idInertRect m f₀.1 hf₀_inert))
  let w (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) : ℝ := (Convexity.StdSimplex.homeomorphI t.down).1
  have hw_cont : Continuous w :=
    continuous_subtype_val.comp (Convexity.StdSimplex.homeomorphI.continuous.comp continuous_uliftDown)
  have hw_mem (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) : 0 ≤ w t ∧ w t ≤ 1 :=
    (Convexity.StdSimplex.homeomorphI t.down).2
  let γ_fun (t : SimplexCategory.toTop.{u}.obj ⦋1⦌) : HomType m A B :=
    ⟨f₀.1, fun q ↦ ⟨fun a d ↦
      ((1 - w t) * 1 + w t * ((f₀.2 q).1 a d).1, w t * ((f₀.2 q).1 a d).2),
      ⟨fun a d ↦ by
        have ⟨hw0, hw1⟩ := hw_mem t
        have hf := (f₀.2 q).2.1 a d
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩,
      fun p₁ p₂ hp ↦ by
        have ⟨hw0, hw1⟩ := hw_mem t
        have hsub : p₁.2 = p₂.2 := inert_fiber_subsingleton hf₀_inert q p₁.2 p₂.2
        apply Prod.ext
        · funext d
          apply Subtype.ext
          have hd := congrFun hp d
          dsimp only at hd
          rw [hsub] at hd
          have hf := (f₀.2 q).2.1 p₂.2 d
          have hpos : 0 < (1 - w t) * 1 + w t * ((f₀.2 q).1 p₂.2 d).1 := by nlinarith
          nlinarith
        · exact hsub⟩⟩⟩
  have hγ_cont : Continuous γ_fun := by
    refine continuous_sigmaMk.comp ?_
    refine continuous_pi fun q ↦ Continuous.subtype_mk ?_ _
    refine continuous_pi fun a ↦ continuous_pi fun d ↦ ?_
    exact (((continuous_const.sub hw_cont).mul continuous_const).add
      (hw_cont.mul continuous_const)).prodMk (hw_cont.mul continuous_const)
  let γ : (cgSingular.obj (HomSpace m A B)) _⦋1⦌ := singMk ⟨γ_fun, hγ_cont⟩
  have hw_δ1 (t : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
      w (SimplexCategory.toTop.{u}.map (SimplexCategory.δ (1 : Fin 2)) t) = 0 := by
    rw [simplexZero_eq_basepoint t]
    change (Convexity.StdSimplex.homeomorphI
      (Convexity.StdSimplex.map (R := ℝ) (SimplexCategory.δ (1 : Fin 2))
        (Convexity.StdSimplex.single 0))).1 = 0
    rw [Convexity.StdSimplex.map_single]
    change (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.single 0)).1 = 0
    rw [Convexity.StdSimplex.homeomorphI_single_zero]; rfl
  have hw_δ0 (t : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
      w (SimplexCategory.toTop.{u}.map (SimplexCategory.δ (0 : Fin 2)) t) = 1 := by
    rw [simplexZero_eq_basepoint t]
    change (Convexity.StdSimplex.homeomorphI
      (Convexity.StdSimplex.map (R := ℝ) (SimplexCategory.δ (0 : Fin 2))
        (Convexity.StdSimplex.single 0))).1 = 1
    rw [Convexity.StdSimplex.map_single]
    change (Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.single 1)).1 = 1
    rw [Convexity.StdSimplex.homeomorphI_single_one]; rfl
  refine ⟨m₁, γ, ?_, ?_, isDegreewiseCocartesian_idInertRect m f₀.1 hf₀_inert⟩
  · apply singEval_ext; intro t
    change singEval ((cgSingular.obj (HomSpace m A B)).map (SimplexCategory.δ (1 : Fin 2)).op γ) t =
      singEval m₁ t
    rw [singEval_simplicialMap, singEval_singMk, singEval_singMk]
    refine homType_ext rfl fun q a d ↦ ?_
    dsimp only [γ_fun, idInertRect, ContinuousMap.const_apply, Quiver.Hom.unop_op]
    rw [hw_δ1 t]; apply Prod.ext <;> ring
  · apply singEval_ext; intro t
    change singEval ((cgSingular.obj (HomSpace m A B)).map (SimplexCategory.δ (0 : Fin 2)).op γ) t =
      singEval (edgeMap e') t
    rw [singEval_simplicialMap, singEval_singMk, simplexZero_eq_basepoint t]
    refine homType_ext rfl fun q a d ↦ ?_
    dsimp only [γ_fun, Quiver.Hom.unop_op]
    rw [hw_δ0 (simplexBasepoint ⦋0⦌)]
    apply Prod.ext <;> (dsimp only; simp only [sub_self, zero_mul, zero_add, one_mul]; rfl)

end

end HABook.LittleCubesBifunctorAux

open HABook.LittleCubesBifunctorAux

set_option backward.isDefEq.respectTransparency false in
/-- Higher Algebra, Construction 5.1.2.1 (p. 768). For nonnegative integers `k, k'`, the
topological functor `tRho : ^t E_k^⊗ × ^t E_{k'}^⊗ ⟶ ^t E_{k+k'}^⊗` induces a bifunctor of
∞-operads `ρ : E_k^⊗ × E_{k'}^⊗ ⟶ E_{k+k'}^⊗` commuting over the lexicographic smash functor
`N(Fin_*) × N(Fin_*) ⟶ N(Fin_*)`. -/
public theorem HABook.littleCubesBifunctor : HASpec.littleCubesBifunctor.{u} := by
  intro k k'
  let prodComp : topologicalNerve (tEProd.{u} k k') ⟶ E.{u} k ⊗ E.{u} k' :=
    lift (topologicalNerveMap (tProj₁.{u} k k')) (topologicalNerveMap (tProj₂.{u} k k'))
  have hIso : IsIso prodComp :=
    isIso_topologicalNerve_prodComparison (tProj₁.{u} k k') (tProj₂.{u} k k')
      pairFunctor pairFunctor_comp_tProj₁ pairFunctor_comp_tProj₂ tEProd_hom_ext
  let ρ : E.{u} k ⊗ E.{u} k' ⟶ E.{u} (k + k') :=
    @inv _ _ _ _ prodComp hIso ≫ topologicalNerveMap (tRho.{u} k k')
  have hρ_comp : prodComp ≫ ρ = topologicalNerveMap (tRho.{u} k k') :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ topologicalNerveMap (tRho.{u} k k'))
        (@IsIso.hom_inv_id _ _ _ _ prodComp hIso)).trans (Category.id_comp _))
  have hρ_base : ρ ≫ proj.{u} (k + k') =
      (proj.{u} k ⊗ₘ proj.{u} k') ≫
        nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFin.{u} := by
    calc
      ρ ≫ proj.{u} (k + k') = @inv _ _ _ _ prodComp hIso ≫
          (topologicalNerveMap (tRho.{u} k k') ≫ proj.{u} (k + k')) :=
        Category.assoc _ _ _
      _ = @inv _ _ _ _ prodComp hIso ≫ prodComp ≫
          (proj.{u} k ⊗ₘ proj.{u} k') ≫
            nerveProdComparison FinitePointed.{u} FinitePointed.{u} ≫ nerveMap smashFin.{u} :=
        congrArg (@inv _ _ _ _ prodComp hIso ≫ ·) (rho_comm_base k k')
      _ = _ := by
        rw [← Category.assoc, @IsIso.inv_hom_id _ _ _ _ prodComp hIso, Category.id_comp]
  refine ⟨hIso, ρ, hρ_comp, hρ_base, ?_⟩
  intro α β ⟨⟨M, N, f, hα, hf⟩, _⟩ ⟨⟨M', N', g, hβ, hg⟩, _⟩
  have hedge := lift_rho_proj_eq_nerveEdge hρ_base hα hβ
  have hinert := inert_smashMap hf hg
  refine ⟨⟨_, _, smashMap f g, hedge, hinert⟩, ?_⟩
  exact isCocartesianEdge_topologicalNerve_of_path (tForget.{u} (k + k')) _
    (exists_path_to_idInertRect (k + k') _ hedge hinert)
