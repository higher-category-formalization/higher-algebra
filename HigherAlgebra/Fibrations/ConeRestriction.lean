module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherAlgebra.SimplicialSet.LeftConeOnTargets
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Fibrations.ConeSections
import HigherAlgebra.Quasicategory.MapsOverFamilies

/-!
# Restriction of maps over a left cone

Let `L` be the left cone on a discrete simplicial set and let `p : X ⟶ L` and `q : Y ⟶ L` be
coCartesian fibrations such that transports along the edges of the cone form an equivalence from the
fiber of `q` over the cone point to the product of the other fibers. Then restriction to the base of
the cone is a trivial Kan fibration from the maps `X ⟶ Y` over `L` that preserve coCartesian edges
to all maps over the base (`exists_trivialKanFibrations_restriction`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {X Y L : SSet.{u}} {p : X ⟶ L} {q : Y ⟶ L} {v : L _⦋0⦌}

/-- Let `L` be the left cone on the image of the discrete simplicial set `I`, with edges `g s`.
Suppose that transports along these edges form an equivalence from the fiber of `q` over the cone
point to the product of the other fibers. Then restriction to `I` is a trivial Kan fibration from
the maps `X ⟶ Y` over `L` that preserve coCartesian edges to the maps over `I`. -/
theorem exists_trivialKanFibrations_restriction [L.Quasicategory] (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) {I : Type u}
    (j : ((Functor.const SimplexCategoryᵒᵖ).obj I : SSet.{u}) ⟶ L)
    {g : ∀ s : I, Edge v (j.app (op ⦋0⦌) s)} (hg : IsLeftConeOnTargets g)
    {F : ∀ s : I, strictFiber q v ⟶ strictFiber q (j.app (op ⦋0⦌) s)}
    {H : ∀ _ : I, strictFiber q v ⊗ Δ[1] ⟶ Y} (hF : ∀ s, IsEdgeTransport q (g s) (F s) (H s))
    (h : categoricalEquivalences (Pi.lift F)) :
    ∃ R : (mapsOverSubcomplex p q fun f ↦
        ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f) : SSet.{u}) ⟶
        overMappingSpace (Over.mk (pullback.snd p j)) (Over.mk (pullback.snd q j)),
      R ≫ pullback.fst _ _ ≫ (ihom (pullback p j)).map (pullback.fst q j) =
        mapsOverInclusion p q _ ≫ (pre (pullback.fst p j)).app Y ∧ trivialKanFibrations R := by
  let Q (f : X ⟶ Y) : Prop := ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f)
  let i := mapsOverInclusion p q Q
  have hi : uncurry i ≫ q = fst _ _ ≫ p := by
    refine ((exists_comp_mapsOverInclusion_iff (Q := Q) (uncurry i)).1 ⟨𝟙 _, ?_⟩).1
    rw [curry_uncurry, Category.id_comp]
  let r : pullback p j ⊗ (mapsOverSubcomplex p q Q : SSet.{u}) ⟶ pullback q j :=
    pullback.lift (pullback.fst p j ▷ _ ≫ uncurry i) (fst _ _ ≫ pullback.snd p j) (by
      rw [Category.assoc, hi, CartesianMonoidalCategory.whiskerRight_fst_assoc, pullback.condition,
        Category.assoc])
  let u : overMappingSpace (Over.mk (pullback.snd p j)) (Over.mk (pullback.snd q j)) ⟶
      (ihom (pullback p j)).obj (pullback q j) :=
    pullback.fst ((ihom _).map (pullback.snd q j)) (functionSpaceDiagramPoint (pullback.snd p j))
  have : Mono u := mono_overMappingSpace_fst _ _
  obtain ⟨R, hR⟩ : ∃ R, R ≫ u = curry r := (exists_comp_overMappingSpace_fst_iff
    (a := pullback.snd p j) (p := pullback.snd q j) r).2 (pullback.lift_snd _ _ _)
  have hR' : R ≫ u ≫ (ihom (pullback p j)).map (pullback.fst q j) =
      i ≫ (pre (pullback.fst p j)).app Y := by
    rw [← Category.assoc]
    refine congr($hR ≫ _).trans ?_
    rw [← curry_natural_right, pullback.lift_fst]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app]
  refine ⟨R, hR', (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {a b} sq ↦ ?_⟩⟩
  let M₀ := boundary.{u} n
  let f₁ : X ⊗ (M₀ : SSet.{u}) ⟶ Y := uncurry (a ≫ i)
  obtain ⟨hf₁, hf₁'⟩ := (exists_comp_mapsOverInclusion_iff (Q := Q) f₁).1
    ⟨a, (curry_uncurry _).symm⟩
  let b' : pullback p j ⊗ Δ[n] ⟶ pullback q j := uncurry (b ≫ u)
  have hb' : b' ≫ pullback.snd q j = fst _ _ ≫ pullback.snd p j :=
    (exists_comp_overMappingSpace_fst_iff b').1 ⟨b, (curry_uncurry _).symm⟩
  have hab : pullback.fst p j ▷ _ ≫ f₁ = _ ◁ M₀.ι ≫ b' ≫ pullback.fst q j := by
    have e : a ≫ i ≫ (pre (pullback.fst p j)).app Y =
        M₀.ι ≫ (b ≫ u) ≫ (ihom (pullback p j)).map (pullback.fst q j) := by
      rw [← hR', reassoc_of% sq.w, Category.assoc]
    refine (Eq.trans ?_ (congrArg uncurry e)).trans ?_
    · rw [← Category.assoc, uncurry_pre_app]
    · rw [uncurry_natural_left, uncurry_natural_right]
  -- The fibers of `X` over the points of `I`.
  have w (s : I) : pullback.fst p (SSet.const (j.app (op ⦋0⦌) s)) ≫ p =
      SSet.const (X := strictFiber p _) s ≫ j := by
    rw [pullback.condition, SSet.comp_const, SSet.const_comp]
  let c (s : I) : strictFiber p (j.app (op ⦋0⦌) s) ⟶ pullback p j := pullback.lift _ _ (w s)
  have hc (s) : c s ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hc' (s) : c s ≫ pullback.snd _ _ = SSet.const s := pullback.lift_snd _ _ _
  obtain ⟨G, hG, hG₁, hG₂, hG'⟩ := exists_extension_of_isLeftConeOnTargets hp hq hg hF h M₀ f₁ hf₁
    (fun m e he ↦ hf₁' m e he) (fun s ↦ c s ▷ _ ≫ b' ≫ pullback.fst q j)
    (fun s ↦ by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hb',
        CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hc' s, SSet.const_comp,
        SSet.comp_const])
    (fun s ↦ by rw [← hc s, comp_whiskerRight_assoc, hab]; rfl)
  have hGb : pullback.fst p j ▷ _ ≫ G = b' ≫ pullback.fst q j := by
    ext n ⟨x, m⟩
    let s : I := (pullback.snd p j).app n x
    have e : p.app n ((pullback.fst p j).app n x) = (SSet.const (j.app (op ⦋0⦌) s) : X ⟶ L).app n
        ((pullback.fst p j).app n x) :=
      congr($(pullback.condition (f := p) (g := j)).app n x).trans
        (NatTrans.naturality_apply j (SimplexCategory.const n.unop ⦋0⦌ 0).op s)
    obtain ⟨y, hy, -⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback p
      (SSet.const (j.app (op ⦋0⦌) s) : (Δ[0] : SSet.{u}) ⟶ L)).map ((evaluation _ _).obj n)) _
      ((stdSimplex.isTerminalObj₀.from X).app n ((pullback.fst p j).app n x)) e
    have hy' : (c s).app n y = x := Types.ext_of_isPullback
      ((IsPullback.of_hasPullback p j).map ((evaluation _ _).obj n))
      (congr($(hc s).app n y).trans hy) congr($(hc' s).app n y)
    rw [← hy']
    refine Eq.trans ?_ congr($(hG₂ s).app n (y, m))
    exact congr(G.app n ($(hc s).app n y, m))
  obtain ⟨l, hl⟩ := (exists_comp_mapsOverInclusion_iff (Q := Q) G).2 ⟨hG, hG'⟩
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (mapsOverInclusion p q Q), Category.assoc, hl]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact hG₁
  · rw [← cancel_mono u]
    apply uncurry_injective
    apply pullback.hom_ext
    · rw [← uncurry_natural_right, ← uncurry_natural_right, Category.assoc, Category.assoc, hR',
        reassoc_of% hl, uncurry_pre_app, uncurry_curry, hGb, ← uncurry_natural_right]
    · exact ((exists_comp_overMappingSpace_fst_iff _).1 ⟨l ≫ R, (curry_uncurry _).symm⟩).trans
        hb'.symm

/-- Let `p` and `q` be coCartesian fibrations over the left cone on the discrete simplicial set `I`.
Suppose that transports along the edges from the cone point `v` to the points of `I` form an
equivalence from the fiber of `q` over `v` to the product of the other fibers. Then restriction to
`I` is a trivial Kan fibration from the maps over the cone that preserve coCartesian edges to the
maps over `I`. -/
theorem exists_trivialKanFibrations_simplicialLeftCone {I : Type u}
    {p : X ⟶ simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I)}
    {q : Y ⟶ simplicialLeftCone ((Functor.const SimplexCategoryᵒᵖ).obj I)}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    {F : ∀ s : I, strictFiber q (simplicialLeftConeVertex _) ⟶ strictFiber q
      ((simplicialLeftConeDiagram.app ((Functor.const SimplexCategoryᵒᵖ).obj I)).app (op ⦋0⦌) s)}
    (hF : ∀ s, ∃ g H, IsEdgeTransport q g (F s) H) (h : categoricalEquivalences (Pi.lift F)) :
    let j := simplicialLeftConeDiagram.app ((Functor.const SimplexCategoryᵒᵖ).obj I)
    ∃ R : (mapsOverSubcomplex p q fun f ↦
        ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ f) : SSet.{u}) ⟶
        overMappingSpace (Over.mk (pullback.snd p j)) (Over.mk (pullback.snd q j)),
      R ≫ pullback.fst _ _ ≫ (ihom (pullback p j)).map (pullback.fst q j) =
        mapsOverInclusion p q _ ≫ (pre (pullback.fst p j)).app Y ∧ trivialKanFibrations R := by
  choose g H hF using hF
  have := quasicategory_simplicialLeftCone_const I
  exact exists_trivialKanFibrations_restriction hp hq _ (isLeftConeOnTargets_simplicialLeftCone g)
    hF h

end HigherAlgebra.Fibrations
