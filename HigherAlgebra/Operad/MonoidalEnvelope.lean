module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.FinitePointed.OrthogonalFactorization
import HigherAlgebra.FinitePointed.UniqueLifting
import HigherAlgebra.Nerve.CostructuredArrowCones
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.InertLimit
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceProductTransfer
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.NerveInnerFibrations
import all HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter5.SaturatedOrdinaryNerve
import all HigherToposTheory.Chapter7.NervePointedObjects
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.Data.Fintype.EquivFin

/-!
# The symmetric monoidal envelope of an ∞-operad

Let `p : C ⟶ N(Fin∗)` be an ∞-operad. Its symmetric monoidal envelope is the strict pullback
`Env = C ×_{N(Fin∗)} Act(N(Fin∗))`, where `Act(N(Fin∗)) ⊆ Fun(Δ¹, N(Fin∗))` is the full subcategory
spanned by active morphisms of finite pointed sets. Evaluation at the target vertex `{1} ⊆ Δ¹`
induces a map `q : Env ⟶ N(Fin∗)`.

We prove that `Env` is a quasicategory and `q : Env ⟶ N(Fin∗)` is a symmetric monoidal ∞-category,
i.e., a coCartesian fibration of ∞-operads over `N(Fin∗)` (`monoidalEnvelope_isSymmetricMonoidal`).

The proof identifies `Act(N(Fin∗))` with the nerve of the ordinary full subcategory of active arrows
of `Fin∗`. In the resulting pullback `Env'`, an edge whose projections to `C` and to the active
arrow category are coCartesian is coCartesian over `N(Fin∗)` by a two-step outer horn lift. Every
morphism of `Fin∗` admits such a lift via inert–active factorization. The mapping space condition
follows from relative limit composition and base change together with
`Operad.isRelativeLimitDiagram_of_isInertEdge` and the pointwise gluing formula for active arrows.
The object condition is obtained by assembling finite disjoint unions in `Fin∗` and direct sums
in `C`.
-/

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalClosed Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ ρ_toFun comp_ρ_toFun_eq_some_iff
  hasUniqueLiftingProperty_of_inert_active inert_active_factorization_system)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration evalAtVertex fullSubcategory
  nerveArrowCategoryIso nerveEdge simplicialLeftCone simplicialLeftConePoint)
open LeanFormalizations.Quasicategories (rightMappingSpaceMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

@[expose] public section

/-- The full subcomplex of `Fun(Δ¹, N(Fin∗))` spanned by the active morphisms of finite pointed
sets. -/
noncomputable abbrev activeArrowsSubcomplex :
    ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj FinitePointed.nerve.{u}) fun α ↦
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) FinitePointed.nerve.{u}).symm
        (HomotopyCategory.objEquiv α)) ≫ 𝟙 FinitePointed.nerve.{u} = nerveEdge f ∧
      f.toFun ⁻¹' {none} = {none}

/-- The symmetric monoidal envelope `C ×_{N(Fin∗)} Act(N(Fin∗))` of a map `p : C ⟶ N(Fin∗)`. -/
noncomputable abbrev monoidalEnvelope {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    SSet.{u} :=
  pullback p (activeArrowsSubcomplex.{u}.ι ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) FinitePointed.nerve.{u})

/-- Target evaluation `q : Env ⟶ N(Fin∗)` on the symmetric monoidal envelope. -/
noncomputable abbrev monoidalEnvelopeProj {C : SSet.{u}} (p : C ⟶ FinitePointed.nerve.{u}) :
    monoidalEnvelope p ⟶ FinitePointed.nerve.{u} :=
  pullback.snd _ _ ≫ activeArrowsSubcomplex.{u}.ι ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) FinitePointed.nerve.{u}

end

/-- In a pullback square `P = X ×_S Y`, an edge `d` of `P` whose projections to `X` and `Y` are
coCartesian over `p : X ⟶ S` and `t : Y ⟶ T` respectively is coCartesian over `π₂ ≫ t : P ⟶ T`. -/
public theorem isCocartesianEdge_of_isPullback_comp {P X Y S T : SSet.{u}}
    {π₁ : P ⟶ X} {π₂ : P ⟶ Y} {p : X ⟶ S} {s : Y ⟶ S} (sq : IsPullback π₁ π₂ p s)
    (t : Y ⟶ T) {d : (Δ[1] : SSet.{u}) ⟶ P}
    (h₁ : IsCocartesianEdge p (d ≫ π₁)) (h₂ : IsCocartesianEdge t (d ≫ π₂)) :
    IsCocartesianEdge (π₂ ≫ t) d := by
  rw [HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn] at h₁ h₂ ⊢
  intro k u v sq' hu
  have sq₂ : CommSq (u ≫ π₂) (SSet.horn (0 + k + 2) 0).ι t v :=
    ⟨by simpa only [Category.assoc] using sq'.w⟩
  obtain ⟨l₂⟩ := (h₂ k sq₂ (by rw [← Category.assoc, hu])).exists_lift
  have hl₂ : (SSet.horn (0 + k + 2) 0).ι ≫ l₂.l = u ≫ π₂ := l₂.fac_left
  have sq₁ : CommSq (u ≫ π₁) (SSet.horn (0 + k + 2) 0).ι p (l₂.l ≫ s) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (u ≫ ·) sq.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) hl₂.symm).trans
        (Category.assoc _ _ _))))⟩
  obtain ⟨l₁⟩ := (h₁ k sq₁ (by rw [← Category.assoc, hu])).exists_lift
  let w : (Δ[0 + k + 2] : SSet.{u}) ⟶ P := sq.lift l₁.l l₂.l l₁.fac_right
  refine CommSq.HasLift.mk' ⟨w, ?_, ?_⟩
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, l₁.fac_left]
    · rw [Category.assoc, sq.lift_snd, hl₂]
  · rw [← Category.assoc, sq.lift_snd, l₂.fac_right]

namespace MonoidalEnvelope

noncomputable section

private abbrev B := FinitePointed.nerve.{u}

/-! ### Ordinary active arrow category of finite pointed sets -/

private abbrev isActive : ObjectProperty (Arrow FinitePointed.{u}) :=
  fun a ↦ a.hom.toFun ⁻¹' {none} = {none}

private abbrev ActiveArrow := isActive.{u}.FullSubcategory

private abbrev activeSource : ActiveArrow.{u} ⥤ FinitePointed.{u} :=
  isActive.ι ⋙ Arrow.leftFunc

private abbrev activeTarget : ActiveArrow.{u} ⥤ FinitePointed.{u} :=
  isActive.ι ⋙ Arrow.rightFunc

/-- A morphism of active arrows with inert left component is strongly coCartesian for target
evaluation. -/
private theorem isStronglyCocartesian_activeTarget {X Y : ActiveArrow.{u}} (e : X ⟶ Y)
    (he : IsInert e.hom.left) :
    activeTarget.IsStronglyCocartesian (activeTarget.map e) e where
  universal_property' {Z} g h _ := by
    have hh : h.hom.right = e.hom.right ≫ g :=
      (IsHomLift.eq_of_isHomLift activeTarget (activeTarget.map e ≫ g) h).symm
    have sq : CommSq h.hom.left e.hom.left Z.obj.hom (Y.obj.hom ≫ g) := by
      constructor
      rw [Arrow.w, hh, ← Category.assoc, ← Category.assoc, Arrow.w]
    obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := HigherToposTheory.hasUniqueLiftingProperty_iff.1
      (hasUniqueLiftingProperty_of_inert_active _ _ he Z.property) sq
    let k : Y ⟶ Z := ObjectProperty.homMk (Arrow.homMk d g hd')
    refine ⟨k, ⟨IsHomLift.map (p := activeTarget) k, ?_⟩, ?_⟩
    · exact isActive.hom_ext (Arrow.hom_ext _ _ hd hh.symm)
    rintro k' ⟨hk', hc⟩
    have r : k'.hom.right = g := (IsHomLift.eq_of_isHomLift activeTarget g k').symm
    refine isActive.hom_ext (Arrow.hom_ext _ _ (hu k'.hom.left ⟨?_, ?_⟩) r)
    · exact congrArg (fun l : X ⟶ Z ↦ l.hom.left) hc
    · rw [Arrow.w, r]

/-- Pointwise gluing of morphisms into the source of an active map from their inert factors. -/
private theorem glue {M N A : FinitePointed.{u}}
    (β : M ⟶ N) (hβ : β.toFun ⁻¹' {none} = {none})
    (K : ULift.{u} (Fin N.arity) → FinitePointed.{u})
    (γ : ∀ i, M ⟶ K i) (b : ∀ i, K i ⟶ FinitePointed.obj 1)
    (hγ : ∀ i, IsInert (γ i)) (hb : ∀ i, (b i).toFun ⁻¹' {none} = {none})
    (h : ∀ i, γ i ≫ b i = β ≫ ρ N i)
    (t : A ⟶ N) (ε : ∀ i, A ⟶ K i) (hε : ∀ i, ε i ≫ b i = t ≫ ρ N i) :
    ∃! f : A ⟶ M, f ≫ β = t ∧ ∀ i, f ≫ γ i = ε i := by
  have reflects (f : M ⟶ N) (hf : f.toFun ⁻¹' {none} = {none}) {y}
      (hy : f.toFun y = none) : y = none := by
    have : y ∈ f.toFun ⁻¹' {none} := hy
    rwa [hf] at this
  have support {X : FinitePointed.{u}} (d : X ⟶ N) (i : ULift.{u} (Fin N.arity))
      (v : X ⟶ K i) (hv : v ≫ b i = d ≫ ρ N i) (x : Option (ULift.{u} (Fin X.arity))) :
      v.toFun x = none ↔ d.toFun x ≠ some i := by
    have h₀ : v.toFun x = none ↔ (v ≫ b i).toFun x = none := by
      change v.toFun x ∈ ({none} : Set _) ↔ v.toFun x ∈ (b i).toFun ⁻¹' {none}
      rw [hb]
    rw [h₀, hv]
    change (ρ N i).toFun (d.toFun x) = none ↔ _
    simp [ρ_toFun]
  have point (x : Option (ULift.{u} (Fin A.arity))) :
      ∃! y, β.toFun y = t.toFun x ∧ ∀ i, (γ i).toFun y = (ε i).toFun x := by
    cases hx : t.toFun x with
    | none =>
      refine ⟨none, ⟨β.map_point, fun i ↦ ?_⟩, fun y hy ↦ reflects β hβ hy.1⟩
      exact (γ i).map_point.trans ((support t i _ (hε i) x).2 (by simp [hx])).symm
    | some i =>
      have hn : (ε i).toFun x ≠ none := fun e ↦ (support t i _ (hε i) x).1 e hx
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hn
      obtain ⟨y, hy, unique⟩ := hγ i j
      have hβy : β.toFun y = some i := by
        by_contra hne
        exact Option.some_ne_none j (hy.symm.trans ((support β i _ (h i) y).2 hne))
      refine ⟨y, ⟨hβy, fun k ↦ ?_⟩, fun z hz ↦ unique z ((hz.2 i).trans hj)⟩
      by_cases hik : i = k
      · subst k
        exact hy.trans hj.symm
      · exact ((support β k _ (h k) y).2 (by simp [hβy, hik])).trans
          ((support t k _ (hε k) x).2 (by simp [hx, hik])).symm
  choose f hf using fun x ↦ (point x).exists
  refine ⟨⟨f, reflects β hβ ((hf none).1.trans t.map_point)⟩,
    ⟨Pointed.Hom.ext (funext fun x ↦ (hf x).1),
      fun i ↦ Pointed.Hom.ext (funext fun x ↦ (hf x).2 i)⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  apply Pointed.Hom.ext
  funext x
  exact (point x).unique
    ⟨congrArg (fun k : A ⟶ N ↦ k.toFun x) hg,
      fun i ↦ congrArg (fun k : A ⟶ K i ↦ k.toFun x) (hg' i)⟩ (hf x)

/-- Mapping spaces in the nerve of `ActiveArrow` satisfy the Segal product condition over
`N(Fin∗)`. -/
private theorem hasSegalMappingSpaces_activeTarget :
    HasSegalMappingSpaces (nerveMap.{u, u} activeTarget.{u}) := by
  intro M N δ z x hz hx y e he
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hx
  obtain rfl := nerveMap_app_mk₀_eq_iff.1 hz
  let J := ULift.{u} (Fin X.obj.right.arity)
  choose K γ b hγ hb h using fun i : J ↦
    inert_active_factorization_system.1 _ _ (X.obj.hom ≫ ρ X.obj.right i)
  let Y (i : J) : ActiveArrow.{u} := ⟨Arrow.mk (b i), hb i⟩
  let l (i : J) : X ⟶ Y i := ObjectProperty.homMk (Arrow.homMk (γ i) (ρ X.obj.right i) (h i))
  have hl (i : J) : activeTarget.IsStronglyCocartesian (ρ X.obj.right i) (l i) :=
    isStronglyCocartesian_activeTarget (l i) (hγ i)
  refine IsMappingSpaceProduct.of_isCocartesianLift (isMappingSpaceProduct_nerveMap
    (F := activeTarget) (r := ρ X.obj.right) (f := δ) (a := Z) l ?_)
    (fun i ↦ isCocartesianLift_nerveMap (l i) (ρ X.obj.right i)) he
  intro g hg
  have hr (i : J) : (g i).hom.right = δ ≫ ρ X.obj.right i :=
    (IsHomLift.eq_of_isHomLift activeTarget _ (g i)).symm
  obtain ⟨d, ⟨hd, hd'⟩, hu⟩ := glue X.obj.hom X.property K γ b hγ hb h
    (Z.obj.hom ≫ δ) (fun i ↦ (g i).hom.left) (fun i ↦ by
      rw [Category.assoc, ← hr]
      exact Arrow.w (g i).hom)
  let k : Z ⟶ X := ObjectProperty.homMk (Arrow.homMk d δ hd)
  refine ⟨k, ⟨IsHomLift.map (p := activeTarget) k, fun i ↦ ?_⟩, ?_⟩
  · exact isActive.hom_ext (Arrow.hom_ext _ _ (hd' i) (hr i).symm)
  rintro k' ⟨hk', hc⟩
  have r : k'.hom.right = δ := (IsHomLift.eq_of_isHomLift activeTarget δ k').symm
  refine isActive.hom_ext (Arrow.hom_ext _ _ (hu k'.hom.left ⟨?_, ?_⟩) r)
  · rw [Arrow.w, r]
  · exact fun i ↦ congrArg (fun l : Z ⟶ Y i ↦ l.hom.left) (hc i)

/-- The inert factors of an active map `β : M ⟶ N` along the projections `ρ N i` partition the
ordinary elements of `M`. -/
private theorem exists_inertFactorPartitionEquiv {M N : FinitePointed.{u}}
    (β : M ⟶ N) (hβ : β.toFun ⁻¹' {none} = {none})
    (K : ULift.{u} (Fin N.arity) → FinitePointed.{u})
    (γ : ∀ i, M ⟶ K i) (b : ∀ i, K i ⟶ FinitePointed.obj 1)
    (hγ : ∀ i, IsInert (γ i)) (hb : ∀ i, (b i).toFun ⁻¹' {none} = {none})
    (h : ∀ i, γ i ≫ b i = β ≫ ρ N i) :
    ∃ α : (Σ i : ULift.{u} (Fin N.arity), ULift.{u} (Fin (K i).arity)) ≃ ULift.{u} (Fin M.arity),
      ∀ s, (γ s.1).toFun (some (α s)) = some s.2 := by
  have toFun_spec (s : Σ i, ULift.{u} (Fin (K i).arity)) :
      ∃! k : ULift.{u} (Fin M.arity), (γ s.1).toFun (some k) = some s.2 := by
    obtain ⟨u, hu, huniq⟩ := hγ s.1 s.2
    cases u with
    | none => exact absurd ((γ s.1).map_point.symm.trans hu) (Option.some_ne_none s.2).symm
    | some k => exact ⟨k, hu, fun k' hk' ↦ Option.some.inj (huniq (some k') hk')⟩
  have β_ne_none (k : ULift.{u} (Fin M.arity)) : β.toFun (some k) ≠ none := by
    intro hk
    have : some k ∈ β.toFun ⁻¹' {none} := hk
    rw [hβ] at this
    exact Option.some_ne_none k this
  have invFun_spec (k : ULift.{u} (Fin M.arity)) :
      ∃ s : Σ i, ULift.{u} (Fin (K i).arity),
        β.toFun (some k) = some s.1 ∧ (γ s.1).toFun (some k) = some s.2 := by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (β_ne_none k)
    have hγne : (γ i).toFun (some k) ≠ none := by
      intro hnone
      have h1 : (γ i ≫ b i).toFun (some k) = none := by
        change (b i).toFun ((γ i).toFun (some k)) = none
        rw [hnone, (b i).map_point]
      have h2 : (β ≫ ρ N i).toFun (some k) = some (⟨0⟩ : ULift.{u} (Fin 1)) := by
        change (ρ N i).toFun (β.toFun (some k)) = some ⟨0⟩
        simp [hi, ρ_toFun]
      rw [h i] at h1
      exact Option.some_ne_none (⟨0⟩ : ULift.{u} (Fin 1)) (h2.symm.trans h1)
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hγne
    exact ⟨⟨i, r⟩, hi, hr⟩
  choose f hf using fun s ↦ (toFun_spec s).exists
  choose g hg using invFun_spec
  refine ⟨⟨f, g, fun s ↦ ?_, fun k ↦ ?_⟩, hf⟩
  · have hβf : β.toFun (some (f s)) = some s.1 := by
      have h1 : (β ≫ ρ N s.1).toFun (some (f s)) ≠ none := by
        rw [← h s.1]
        change (b s.1).toFun ((γ s.1).toFun (some (f s))) ≠ none
        rw [hf s]
        intro hnone
        have : some s.2 ∈ (b s.1).toFun ⁻¹' {none} := hnone
        rw [hb s.1] at this
        exact Option.some_ne_none s.2 this
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h1
      exact (comp_ρ_toFun_eq_some_iff β s.1 j (some (f s))).1 hj
    rcases s with ⟨i, r⟩
    cases hgf : g (f ⟨i, r⟩) with
    | mk i' r' =>
      have hg1 : β.toFun (some (f ⟨i, r⟩)) = some i' := by
        have := (hg (f ⟨i, r⟩)).1
        rwa [hgf] at this
      have hg2 : (γ i').toFun (some (f ⟨i, r⟩)) = some r' := by
        have := (hg (f ⟨i, r⟩)).2
        rwa [hgf] at this
      have hi : i' = i := Option.some.inj (hg1.symm.trans hβf)
      subst hi
      have hr : r' = r := Option.some.inj (hg2.symm.trans (hf ⟨i', r⟩))
      subst hr
      rfl
  · exact (toFun_spec (g k)).unique (hf (g k)) (hg k).2

/-! ### Comparison between `nerve ActiveArrow` and `activeArrowsSubcomplex` -/

private def activeProp : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj B).HomotopyCategory :=
  fun α ↦ ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
    ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) B).symm (HomotopyCategory.objEquiv α)) ≫ 𝟙 B =
      nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}

private abbrev arrowIso := nerveArrowCategoryIso FinitePointed.{u}

private theorem activeProp_objects :
    HigherAlgebra.Nerve.objectsOf
      (activeProp.{u}.inverseImage (SSet.mapHomotopyCategory arrowIso.{u}.hom)) = isActive.{u} := by
  funext a
  have hval : HomotopyCategory.objEquiv
      ((SSet.mapHomotopyCategory arrowIso.{u}.hom).obj
        (SSet.HomotopyCategory.mk (HigherToposTheory.nerveVertex a))) =
      (HigherToposTheory.ordinaryArrowNerveComparison FinitePointed.{u}).app (op ⦋0⦌)
        (HigherToposTheory.nerveVertex a) := rfl
  dsimp only [HigherAlgebra.Nerve.objectsOf, ObjectProperty.inverseImage, activeProp, isActive]
  rw [hval, Category.comp_id,
    show a = Arrow.mk a.hom from rfl,
    HigherToposTheory.ordinaryArrowNerveComparison_vertex,
    ← HigherToposTheory.functionSpaceVertexEquiv_eq_arrowVertex, Equiv.symm_apply_apply]
  apply propext
  refine ⟨?_, fun h ↦ ⟨a.left, a.right, a.hom, rfl, h⟩⟩
  rintro ⟨M', N', g, hg, ha⟩
  have he : Arrow.mk a.hom = Arrow.mk g := ComposableArrows.arrowEquiv.symm.injective
    (SSet.yonedaEquiv.symm.injective hg)
  exact (show isActive (Arrow.mk a.hom) from he.symm ▸ (show isActive (Arrow.mk g) from ha))

private theorem exists_iso_activeArrowsSubcomplex_aux
    (Q : ObjectProperty (nerve (Arrow FinitePointed.{u})).HomotopyCategory)
    (hQ : fullSubcategory _ Q = activeArrowsSubcomplex.preimage arrowIso.hom) :
    ∃ e : nerve (HigherAlgebra.Nerve.objectsOf Q).FullSubcategory ≅
        (activeArrowsSubcomplex : SSet.{u}),
      e.hom ≫ (activeArrowsSubcomplex.ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B) =
        nerveMap.{u, u} ((HigherAlgebra.Nerve.objectsOf Q).ι ⋙ Arrow.leftFunc) ∧
      e.hom ≫ (activeArrowsSubcomplex.ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) B) =
        nerveMap.{u, u} ((HigherAlgebra.Nerve.objectsOf Q).ι ⋙ Arrow.rightFunc) := by
  have : IsIso (activeArrowsSubcomplex.fromPreimage arrowIso.hom) :=
    (activeArrowsSubcomplex.isPullback_fromPreimage arrowIso.hom).isIso_fst_of_isIso
  let e := asIso (HigherAlgebra.Nerve.nerveToFullSubcategory Q) ≪≫ Subcomplex.eqToIso hQ ≪≫
    asIso (activeArrowsSubcomplex.fromPreimage arrowIso.hom)
  have hs : arrowIso.{u}.hom ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B =
      nerveMap Arrow.leftFunc := HigherToposTheory.nerveArrowCategoryIso_hom_source _
  have ht : arrowIso.{u}.hom ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) B =
      nerveMap Arrow.rightFunc := HigherToposTheory.nerveArrowCategoryIso_hom_target _
  refine ⟨e, ?_, ?_⟩
  · rw [show e.hom = _ from Iso.trans_hom _ _, Iso.trans_hom, asIso_hom, asIso_hom,
      Category.assoc, Category.assoc, ← Category.assoc (activeArrowsSubcomplex.fromPreimage _),
      Subcomplex.fromPreimage_ι, Category.assoc, hs, ← Category.assoc (Subcomplex.eqToIso _).hom,
      Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, ← Category.assoc,
      HigherAlgebra.Nerve.nerveToFullSubcategory_ι]
    rfl
  · rw [show e.hom = _ from Iso.trans_hom _ _, Iso.trans_hom, asIso_hom, asIso_hom,
      Category.assoc, Category.assoc, ← Category.assoc (activeArrowsSubcomplex.fromPreimage _),
      Subcomplex.fromPreimage_ι, Category.assoc, ht, ← Category.assoc (Subcomplex.eqToIso _).hom,
      Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, ← Category.assoc,
      HigherAlgebra.Nerve.nerveToFullSubcategory_ι]
    rfl

private theorem exists_iso_activeArrowsSubcomplex :
    ∃ e : nerve ActiveArrow.{u} ≅ (activeArrowsSubcomplex.{u} : SSet.{u}),
      e.hom ≫ (activeArrowsSubcomplex.ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B) =
        nerveMap.{u, u} activeSource.{u} ∧
      e.hom ≫ (activeArrowsSubcomplex.ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) B) =
        nerveMap.{u, u} activeTarget.{u} := by
  have h := exists_iso_activeArrowsSubcomplex_aux _
    (HigherToposTheory.PointwiseKanExtension.fullSubcategory_preimage_eq
      activeProp.{u} arrowIso.hom).symm
  rw [activeProp_objects] at h
  exact h

/-! ### The envelope modeled on `nerve ActiveArrow` -/

private abbrev Env' {C : SSet.{u}} (p : C ⟶ B.{u}) : SSet.{u} :=
  pullback p (nerveMap.{u, u} activeSource.{u})

private abbrev π₁ {C : SSet.{u}} (p : C ⟶ B.{u}) : Env' p ⟶ C :=
  pullback.fst p (nerveMap.{u, u} activeSource.{u})

private abbrev π₂ {C : SSet.{u}} (p : C ⟶ B.{u}) : Env' p ⟶ nerve ActiveArrow.{u} :=
  pullback.snd p (nerveMap.{u, u} activeSource.{u})

private abbrev q' {C : SSet.{u}} (p : C ⟶ B.{u}) : Env' p ⟶ B.{u} :=
  π₂ p ≫ nerveMap.{u, u} activeTarget.{u}

private theorem innerFibration_π₂ {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ B.{u}) :
    InnerFibration (π₂ p) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  exact (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback p _) (mem_innerFibrations p))

private theorem quasicategory_env' {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ B.{u}) :
    (Env' p).Quasicategory := by
  have := innerFibration_π₂ p
  exact SSet.quasicategory_of_innerFibration (π₂ p)

private def activeVertex (X : ActiveArrow.{u}) : (nerve ActiveArrow.{u}) _⦋0⦌ :=
  ComposableArrows.mk₀ X

private def mkVertex {C : SSet.{u}} (p : C ⟶ B.{u}) {c : C _⦋0⦌} {X : ActiveArrow.{u}}
    (h : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ X.obj.left) : (Env' p) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm c)
    (SSet.yonedaEquiv.symm (activeVertex X)) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)))

private theorem mkVertex_fst {C : SSet.{u}} (p : C ⟶ B.{u}) {c : C _⦋0⦌} {X : ActiveArrow.{u}}
    (h : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ X.obj.left) :
    (π₁ p).app (op ⦋0⦌) (mkVertex p h) = c := by
  rw [mkVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem mkVertex_snd {C : SSet.{u}} (p : C ⟶ B.{u}) {c : C _⦋0⦌} {X : ActiveArrow.{u}}
    (h : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ X.obj.left) :
    (π₂ p).app (op ⦋0⦌) (mkVertex p h) = ComposableArrows.mk₀ X := by
  rw [mkVertex, ← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  rfl

private theorem mkVertex_proj {C : SSet.{u}} (p : C ⟶ B.{u}) {c : C _⦋0⦌} {X : ActiveArrow.{u}}
    (h : p.app (op ⦋0⦌) c = ComposableArrows.mk₀ X.obj.left) :
    (q' p).app (op ⦋0⦌) (mkVertex p h) = ComposableArrows.mk₀ X.obj.right := by
  change (nerveMap activeTarget).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) (mkVertex p h)) = _
  rw [mkVertex_snd]
  exact ComposableArrows.ext₀ rfl

private def mkEdge {C : SSet.{u}} (p : C ⟶ B.{u}) {x y : (Env' p) _⦋0⦌}
    (e₁ : Edge ((π₁ p).app (op ⦋0⦌) x) ((π₁ p).app (op ⦋0⦌) y))
    {X Y : ActiveArrow.{u}} (φ : X ⟶ Y)
    (hx : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (hy : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ Y)
    (h : EdgeOver p e₁ φ.hom.left) : Edge x y :=
  let φe : (nerve ActiveArrow.{u}) _⦋1⦌ := (nerve.edgeMk φ).edge
  let l : (Δ[1] : SSet.{u}) ⟶ Env' p :=
    pullback.lift (SSet.yonedaEquiv.symm e₁.edge) (SSet.yonedaEquiv.symm φe) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
      exact congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ activeSource φ).symm)
  Edge.mk (SSet.yonedaEquiv l)
    (SSet.yonedaEquiv.symm.injective (by
      apply pullback.hom_ext
      · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
          pullback.lift_fst, e₁.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
          pullback.lift_snd, (nerve.edgeMk φ).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm hx.symm))
    (SSet.yonedaEquiv.symm.injective (by
      apply pullback.hom_ext
      · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
          pullback.lift_fst, e₁.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
          pullback.lift_snd, (nerve.edgeMk φ).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm hy.symm))

private theorem mkEdge_fst {C : SSet.{u}} (p : C ⟶ B.{u}) {x y : (Env' p) _⦋0⦌}
    (e₁ : Edge ((π₁ p).app (op ⦋0⦌) x) ((π₁ p).app (op ⦋0⦌) y))
    {X Y : ActiveArrow.{u}} (φ : X ⟶ Y)
    (hx : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (hy : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ Y)
    (h : EdgeOver p e₁ φ.hom.left) :
    (π₁ p).app (op ⦋1⦌) (mkEdge p e₁ φ hx hy h).edge = e₁.edge := by
  change (π₁ p).app (op ⦋1⦌) (SSet.yonedaEquiv _) = _
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem mkEdge_snd {C : SSet.{u}} (p : C ⟶ B.{u}) {x y : (Env' p) _⦋0⦌}
    (e₁ : Edge ((π₁ p).app (op ⦋0⦌) x) ((π₁ p).app (op ⦋0⦌) y))
    {X Y : ActiveArrow.{u}} (φ : X ⟶ Y)
    (hx : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (hy : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ Y)
    (h : EdgeOver p e₁ φ.hom.left) :
    (π₂ p).app (op ⦋1⦌) (mkEdge p e₁ φ hx hy h).edge = ComposableArrows.mk₁ φ := by
  change (π₂ p).app (op ⦋1⦌) (SSet.yonedaEquiv _) = _
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk φ).edge

private theorem mkEdge_proj {C : SSet.{u}} (p : C ⟶ B.{u}) {x y : (Env' p) _⦋0⦌}
    (e₁ : Edge ((π₁ p).app (op ⦋0⦌) x) ((π₁ p).app (op ⦋0⦌) y))
    {X Y : ActiveArrow.{u}} (φ : X ⟶ Y)
    (hx : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (hy : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ Y)
    (h : EdgeOver p e₁ φ.hom.left) :
    EdgeOver (q' p) (mkEdge p e₁ φ hx hy h) φ.hom.right := by
  change (nerveMap activeTarget).app (op ⦋1⦌)
    ((π₂ p).app (op ⦋1⦌) (mkEdge p e₁ φ hx hy h).edge) = _
  rw [mkEdge_snd]
  exact nerveMap_app_mk₁ activeTarget φ

private theorem mkEdge_isCocartesian {C : SSet.{u}} (p : C ⟶ B.{u}) {x y : (Env' p) _⦋0⦌}
    (e₁ : Edge ((π₁ p).app (op ⦋0⦌) x) ((π₁ p).app (op ⦋0⦌) y))
    {X Y : ActiveArrow.{u}} (φ : X ⟶ Y)
    (hx : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (hy : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ Y)
    (h : IsCocartesianLift p e₁ φ.hom.left) (hφ : IsInert φ.hom.left) :
    IsCocartesianEdge (q' p) (SSet.yonedaEquiv.symm (mkEdge p e₁ φ hx hy h.1).edge) := by
  have : activeTarget.IsStronglyCocartesian φ.hom.right φ :=
    isStronglyCocartesian_activeTarget φ hφ
  refine isCocartesianEdge_of_isPullback_comp (IsPullback.of_hasPullback p _)
    (nerveMap activeTarget) ?_ ?_
  · rw [SSet.yonedaEquiv_symm_comp, mkEdge_fst]
    exact h.2
  · rw [SSet.yonedaEquiv_symm_comp, mkEdge_snd]
    exact (isCocartesianLift_nerveMap (F := activeTarget) φ φ.hom.right).2

/-- Lifting a morphism of `ActiveArrow` with inert left leg to a `q'`-coCartesian edge of `Env'`. -/
private theorem exists_lift_of_activeMorph {C : SSet.{u}} (p : C ⟶ B.{u})
    (h₁ : HasInertLifts p) {x : (Env' p) _⦋0⦌}
    {X Y : ActiveArrow.{u}} (hx : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X)
    (φ : X ⟶ Y) (hφ : IsInert φ.hom.left) :
    ∃ (y : (Env' p) _⦋0⦌) (e : Edge x y),
      (π₂ p).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ φ ∧
      IsCocartesianLift p (e.map (π₁ p)) φ.hom.left ∧
      IsCocartesianLift (q' p) e φ.hom.right := by
  have hc : p.app (op ⦋0⦌) ((π₁ p).app (op ⦋0⦌) x) = ComposableArrows.mk₀ X.obj.left := by
    have w := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
      (g := nerveMap activeSource)) (op ⦋0⦌)) x
    change p.app (op ⦋0⦌) ((π₁ p).app (op ⦋0⦌) x) =
      (nerveMap activeSource).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) x) at w
    rw [w, hx]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨c', e₁, he₁⟩ := h₁ X.obj.left Y.obj.left φ.hom.left hφ ((π₁ p).app (op ⦋0⦌) x) hc
  let y : (Env' p) _⦋0⦌ := mkVertex p he₁.1.target
  have hy₁ : (π₁ p).app (op ⦋0⦌) y = c' := mkVertex_fst p he₁.1.target
  have hy₂ : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ Y := mkVertex_snd p he₁.1.target
  let e₁' : Edge ((π₁ p).app (op ⦋0⦌) x) ((π₁ p).app (op ⦋0⦌) y) :=
    Edge.mk e₁.edge e₁.src_eq (e₁.tgt_eq.trans hy₁.symm)
  have he₁' : IsCocartesianLift p e₁' φ.hom.left := he₁
  let e := mkEdge p e₁' φ hx hy₂ he₁'.1
  refine ⟨y, e, mkEdge_snd p e₁' φ hx hy₂ he₁'.1, ?_,
    mkEdge_proj p e₁' φ hx hy₂ he₁'.1, mkEdge_isCocartesian p e₁' φ hx hy₂ he₁' hφ⟩
  refine ⟨?_, ?_⟩
  · change p.app (op ⦋1⦌) ((π₁ p).app (op ⦋1⦌) e.edge) = _
    rw [mkEdge_fst]
    exact he₁'.1
  · change IsCocartesianEdge p (SSet.yonedaEquiv.symm ((π₁ p).app (op ⦋1⦌) e.edge))
    rw [mkEdge_fst]
    exact he₁'.2

/-- Target evaluation `q' : Env' ⟶ N(Fin∗)` is a coCartesian fibration. -/
private theorem isCocartesianFibration_q' {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ B.{u})
    (h₁ : HasInertLifts p) :
    IsCocartesianFibration (q' p) := by
  have := quasicategory_env' p
  refine (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge (q' p)).2
    ⟨(HigherToposTheory.innerFibration_nerve_iff_quasicategory (q' p)).2 inferInstance,
      fun g x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  obtain ⟨M, N, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective ((π₂ p).app (op ⦋0⦌) x)
  have hX' : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X := hX.symm
  obtain rfl : X.obj.right = M := by
    have hq : (q' p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X.obj.right := by
      change (nerveMap activeTarget).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) x) = _
      rw [hX']
      exact ComposableArrows.ext₀ rfl
    have hsrc : (q' p).app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
      have h1 : SSet.yonedaEquiv.symm ((q' p).app (op ⦋0⦌) x) =
          stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge :=
        (SSet.yonedaEquiv_symm_comp x (q' p)).symm.trans hx
      have h2 := h1.trans (nerve.edgeMk f).δ_one_yonedaEquiv_symm
      exact SSet.yonedaEquiv.symm.injective h2
    exact congrArg (fun G : ComposableArrows FinitePointed.{u} 0 ↦ G.left) (hq.symm.trans hsrc)
  obtain ⟨K, γ, b, hγ, hb, h⟩ := inert_active_factorization_system.1 _ _ (X.obj.hom ≫ f)
  let Y : ActiveArrow.{u} := ⟨Arrow.mk b, hb⟩
  let φ : X ⟶ Y := ObjectProperty.homMk (Arrow.homMk γ f h)
  obtain ⟨y, e, -, -, he⟩ := exists_lift_of_activeMorph p h₁ hX' φ hγ
  refine ⟨SSet.yonedaEquiv.symm e.edge, e.δ_one_yonedaEquiv_symm, ?_, he.2⟩
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg _ he.1

/-- Mapping spaces in `Env'` satisfy the Segal product condition over `N(Fin∗)`. -/
private theorem hasSegalMappingSpaces_q' {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ B.{u})
    (hp : IsInfinityOperad p) :
    @HasSegalMappingSpaces _ (q' p) (quasicategory_env' p) := by
  let _ := quasicategory_env' p
  intro M N f z x hz hx y e he
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective ((π₂ p).app (op ⦋0⦌) x)
  have hX' : (π₂ p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X := hX.symm
  obtain rfl : X.obj.right = N := by
    have hq : (q' p).app (op ⦋0⦌) x = ComposableArrows.mk₀ X.obj.right := by
      change (nerveMap activeTarget).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) x) = _
      rw [hX']
      exact ComposableArrows.ext₀ rfl
    exact congrArg (fun G : ComposableArrows FinitePointed.{u} 0 ↦ G.left) (hq.symm.trans hx)
  let J := ULift.{u} (Fin X.obj.right.arity)
  choose K γ b hγ hb h using fun i : J ↦
    inert_active_factorization_system.1 _ _ (X.obj.hom ≫ ρ X.obj.right i)
  let Y (i : J) : ActiveArrow.{u} := ⟨Arrow.mk (b i), hb i⟩
  let φ (i : J) : X ⟶ Y i := ObjectProperty.homMk (Arrow.homMk (γ i) (ρ X.obj.right i) (h i))
  choose y' e' he'₂ he'₁ he'q using fun i : J ↦
    exists_lift_of_activeMorph p hp.1 hX' (φ i) (hγ i)
  refine IsMappingSpaceProduct.of_isCocartesianLift ?_ he'q he
  obtain ⟨cone, hcone₀, hcone_leg⟩ := (existsUnique_discreteCone x
    (fun i ↦ SSet.yonedaEquiv.symm (e' i).edge)
    fun i ↦ (e' i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).exists
  have hrel : HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram (q' p) cone := by
    have := innerFibration_π₂ p
    have : InnerFibration (nerveMap.{u, u} activeTarget.{u}) :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory _).2 inferInstance
    have hbase : HigherToposTheory.PointwiseKanExtension.IsRelativeLimitDiagram
        (nerveMap.{u, u} activeTarget.{u}) (cone ≫ π₂ p) := by
      have hleg₂ (i : J) : discreteConeLeg i ≫ cone ≫ π₂ p =
          SSet.yonedaEquiv.symm ((e' i).map (π₂ p)).edge := by
        rw [← Category.assoc, hcone_leg i, SSet.yonedaEquiv_symm_comp]
        rfl
      have hcocart₂ (i : J) :
          IsCocartesianLift (nerveMap.{u, u} activeTarget.{u}) ((e' i).map (π₂ p))
            (ρ X.obj.right i) := by
        have : activeTarget.IsStronglyCocartesian (ρ X.obj.right i) (φ i) :=
          isStronglyCocartesian_activeTarget (φ i) (hγ i)
        have hlift := isCocartesianLift_nerveMap (F := activeTarget) (φ i) (ρ X.obj.right i)
        refine ⟨?_, ?_⟩
        · change (nerveMap activeTarget).app (op ⦋1⦌) ((π₂ p).app (op ⦋1⦌) (e' i).edge) = _
          rw [he'₂ i]
          exact hlift.1
        · change IsCocartesianEdge (nerveMap activeTarget)
            (SSet.yonedaEquiv.symm ((π₂ p).app (op ⦋1⦌) (e' i).edge))
          rw [he'₂ i]
          exact hlift.2
      exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct
        (by rw [← Category.assoc, hcone₀, SSet.const_comp]) hleg₂ (fun i ↦ (hcocart₂ i).1)
        hx).2 fun z' M' f' hz' ↦
          hasSegalMappingSpaces_activeTarget M' X.obj.right f' z' _ hz' hx _ _ hcocart₂
    refine (isRelativeLimitDiagram_iff_comp (π₂ p) (nerveMap.{u, u} activeTarget.{u}) hbase).1 ?_
    have : InnerFibration p :=
      (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
    refine isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback p _) ?_
    have hc₀ : p.app (op ⦋0⦌) ((π₁ p).app (op ⦋0⦌) x) = ComposableArrows.mk₀ X.obj.left := by
      have w := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
        (g := nerveMap activeSource)) (op ⦋0⦌)) x
      change p.app (op ⦋0⦌) ((π₁ p).app (op ⦋0⦌) x) =
        (nerveMap activeSource).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) x) at w
      rw [w, hX']
      exact ComposableArrows.ext₀ rfl
    have hleg₁ (i : J) : discreteConeLeg i ≫ cone ≫ π₁ p =
        SSet.yonedaEquiv.symm ((e' i).map (π₁ p)).edge := by
      rw [← Category.assoc, hcone_leg i, SSet.yonedaEquiv_symm_comp]
      rfl
    obtain ⟨α, hα⟩ := exists_inertFactorPartitionEquiv X.obj.hom X.property K γ b hγ hb h
    exact Operad.isRelativeLimitDiagram_of_isInertEdge (g := γ) hp.1 hp.2.1 α hα
      hc₀
      (by rw [← Category.assoc, hcone₀, SSet.const_comp])
      (fun i ↦ by
        rw [hleg₁ i]
        exact ⟨⟨_, _, _, (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he'₁ i).1, hγ i⟩, (he'₁ i).2⟩)
      (fun i ↦ by
        rw [hleg₁ i]
        exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he'₁ i).1)
  exact (isRelativeLimitDiagram_iff_isMappingSpaceProduct hcone₀ hcone_leg
    (fun i ↦ (he'q i).1) hx).1 hrel z M f hz

private theorem sigma_eq_of_eqRec {α : Type u} {β : α → Type u} {s : Σ a, β a}
    {a : α} {b : β a} (h₁ : s.1 = a) (h₂ : h₁ ▸ s.2 = b) : s = ⟨a, b⟩ := by
  cases s
  cases h₁
  cases h₂
  rfl

/-- Helper to handle the equality `(a i).obj.right = ⟨1⟩` cleanly in `hasSegalObjects_q'`. -/
private theorem mk₁_comp_eqToHom {M N N' : FinitePointed.{u}} (h : N = N') (f : M ⟶ N') :
    ComposableArrows.mk₁ (f ≫ eqToHom h.symm) = ComposableArrows.mk₁ f := by
  subst h
  simp

private theorem active_square_to_one {M₀ M N R : FinitePointed.{u}}
    (hR : R = FinitePointed.obj 1) (β : M₀ ⟶ N) (γ : M₀ ⟶ M) (b : M ⟶ R)
    (hb : b.toFun ⁻¹' {none} = {none}) (i : ULift.{u} (Fin N.arity))
    (hγ : ∀ x, (γ.toFun x = none ↔ β.toFun x ≠ some i)) :
    γ ≫ b = β ≫ ρ N i ≫ eqToHom hR.symm := by
  subst hR
  rw [eqToHom_refl, Category.comp_id]
  apply Pointed.Hom.ext
  funext x
  change b.toFun (γ.toFun x) = (ρ N i).toFun (β.toFun x)
  rw [ρ_toFun]
  by_cases hbx : β.toFun x = some i
  · simp only [hbx, ↓reduceIte]
    have hγne : γ.toFun x ≠ none := fun hnone ↦ (hγ x).1 hnone hbx
    have hbne : b.toFun (γ.toFun x) ≠ none := by
      intro hnone
      have : γ.toFun x ∈ b.toFun ⁻¹' {none} := hnone
      rw [hb] at this
      exact hγne this
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hbne
    exact hj.trans (congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)))
  · simp [hbx, (hγ x).2 hbx, b.map_point]

/-- Every finite family of objects of `Env'` over `⟨1⟩` admits a direct sum over `N`. -/
private theorem hasSegalObjects_q' {C : SSet.{u}} [C.Quasicategory] (p : C ⟶ B.{u})
    (hp : IsInfinityOperad p) :
    HasSegalObjects (q' p) := by
  classical
  have : InnerFibration p :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  intro N z hz
  let J := ULift.{u} (Fin N.arity)
  choose a ha using fun i : J ↦ nerveEquiv.symm.surjective ((π₂ p).app (op ⦋0⦌) (z i))
  have ha' (i : J) : (π₂ p).app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (a i) := (ha i).symm
  have haR (i : J) : (a i).obj.right = FinitePointed.obj 1 := by
    have hq : (q' p).app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (a i).obj.right := by
      change (nerveMap activeTarget).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) (z i)) = _
      rw [ha' i]
      exact ComposableArrows.ext₀ rfl
    exact congrArg (fun G : ComposableArrows FinitePointed.{u} 0 ↦ G.left) (hq.symm.trans (hz i))
  let c (i : J) : C _⦋0⦌ := (π₁ p).app (op ⦋0⦌) (z i)
  let M (i : J) : FinitePointed.{u} := (a i).obj.left
  have hc (i : J) : p.app (op ⦋0⦌) (c i) = ComposableArrows.mk₀ (M i) := by
    have w := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
      (g := nerveMap activeSource)) (op ⦋0⦌)) (z i)
    change p.app (op ⦋0⦌) (c i) =
      (nerveMap activeSource).app (op ⦋0⦌) ((π₂ p).app (op ⦋0⦌) (z i)) at w
    rw [w, ha' i]
    exact ComposableArrows.ext₀ rfl
  -- Assemble the disjoint union `M₀` of the sources `M i` in `Fin∗`.
  let S := Σ i : J, ULift.{u} (Fin (M i).arity)
  let σ : S ≃ ULift.{u} (Fin (Fintype.card S)) := (Fintype.equivFin S).trans Equiv.ulift.symm
  let M₀ : FinitePointed.{u} := FinitePointed.obj (Fintype.card S)
  let β : M₀ ⟶ N := ⟨fun x ↦ x.map fun k ↦ (σ.symm k).1, rfl⟩
  have hβ : β.toFun ⁻¹' {none} = {none} := by
    ext (_ | k)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
  let A₀ : ActiveArrow.{u} := ⟨Arrow.mk β, hβ⟩
  let γ (i : J) : M₀ ⟶ M i :=
    ⟨fun x ↦ x.bind fun k ↦ if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none, rfl⟩
  have hγ_inert (i : J) : IsInert (γ i) := by
    intro r
    refine ⟨some (σ ⟨i, r⟩), ?_, ?_⟩
    · change (if h : (σ.symm (σ ⟨i, r⟩)).1 = i then some (h ▸ (σ.symm (σ ⟨i, r⟩)).2) else none) =
        some r
      rw [σ.symm_apply_apply]
      simp
    · rintro (_ | k) hk
      · exact absurd hk (Option.some_ne_none r).symm
      · change (if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none) = some r at hk
        split_ifs at hk with h
        have hr : h ▸ (σ.symm k).2 = r := Option.some.inj hk
        have hpair : σ.symm k = ⟨i, r⟩ := sigma_eq_of_eqRec h hr
        exact congrArg some (σ.symm.injective (hpair.trans (σ.symm_apply_apply _).symm))
  have hγ_supp (i : J) (x : Option (ULift.{u} (Fin M₀.arity))) :
      (γ i).toFun x = none ↔ β.toFun x ≠ some i := by
    cases x with
    | none => simp [γ, β]
    | some k =>
      change (if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none) = none ↔
        some (σ.symm k).1 ≠ some i
      split_ifs with h
      · simp [h]
      · simp [h]
  have hγ_sq (i : J) : γ i ≫ (a i).obj.hom = β ≫ ρ N i ≫ eqToHom (haR i).symm :=
    active_square_to_one (haR i) β (γ i) (a i).obj.hom (a i).property i (hγ_supp i)
  let φ (i : J) : A₀ ⟶ a i :=
    ObjectProperty.homMk (Arrow.homMk (γ i) (ρ N i ≫ eqToHom (haR i).symm)
      ((hγ_sq i).trans (Category.assoc _ _ _).symm))
  have hγ_ρ (i : J) (r : ULift.{u} (Fin (M i).arity)) :
      γ i ≫ ρ (M i) r = ρ M₀ (σ ⟨i, r⟩) := by
    apply Pointed.Hom.ext
    funext x
    change (ρ (M i) r).toFun ((γ i).toFun x) = (ρ M₀ (σ ⟨i, r⟩)).toFun x
    rw [ρ_toFun, ρ_toFun]
    cases x with
    | none => simp [γ]
    | some k =>
      change (if (if h : (σ.symm k).1 = i then some (h ▸ (σ.symm k).2) else none) = some r then
        some (⟨0⟩ : ULift.{u} (Fin 1)) else none) =
          if some k = some (σ ⟨i, r⟩) then some (⟨0⟩ : ULift.{u} (Fin 1)) else none
      by_cases hk : k = σ ⟨i, r⟩
      · subst hk
        rw [σ.symm_apply_apply]
        simp
      · simp only [Option.some.injEq, hk, ↓reduceIte]
        by_cases h1 : (σ.symm k).1 = i
        · simp only [h1, ↓reduceDIte, Option.some.injEq]
          by_cases h2 : h1 ▸ (σ.symm k).2 = r
          · exfalso
            have hpair : σ.symm k = ⟨i, r⟩ := sigma_eq_of_eqRec h1 h2
            exact hk (σ.symm.injective (hpair.trans (σ.symm_apply_apply _).symm))
          · simp [h2]
        · simp [h1]
  -- Decompose each `c i` into objects `w i r` over `⟨1⟩`, and assemble `c₀` over `M₀`.
  choose w d hw hd using fun i : J ↦ hp.1.exists_isDirectSum (hc i)
  obtain ⟨c₀, u, hc₀, hu⟩ := hp.2.2 M₀ (fun k ↦ w (σ.symm k).1 (σ.symm k).2)
    (fun k ↦ hw (σ.symm k).1 (σ.symm k).2)
  -- For each `i`, lift `γ i` to a `p`-coCartesian edge `c₀ ⟶ c' i` and identify `c' i ≃ c i`.
  have hlift (i : J) : ∃ e₁ : Edge c₀ (c i), IsCocartesianLift p e₁ (γ i) := by
    obtain ⟨c', e', he'⟩ := hp.1 M₀ (M i) (γ i) (hγ_inert i) c₀ hc₀
    have hcomp (r : ULift.{u} (Fin (M i).arity)) :
        ∃ d' : Edge c' (w i r), IsCocartesianLift p d' (ρ (M i) r) := by
      have hw_eq : w (σ.symm (σ ⟨i, r⟩)).1 (σ.symm (σ ⟨i, r⟩)).2 = w i r := by
        rw [σ.symm_apply_apply]
      let u' : Edge c₀ (w i r) :=
        Edge.mk (u (σ ⟨i, r⟩)).edge (u (σ ⟨i, r⟩)).src_eq ((u (σ ⟨i, r⟩)).tgt_eq.trans hw_eq)
      have hu' : IsCocartesianLift p u' (ρ M₀ (σ ⟨i, r⟩)) := hu (σ ⟨i, r⟩)
      obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff (γ i) (ρ (M i) r) (ρ M₀ (σ ⟨i, r⟩))).2
        (hγ_ρ i r)
      obtain ⟨d', hd'₁, ⟨τ'⟩⟩ := exists_edge_of_compStruct he'.2 u' τ he'.1 hu'.1
      exact ⟨d', hd'₁, (isCocartesianEdge_iff_of_compStruct τ' he'.2).2 hu'.2⟩
    choose d' hd' using hcomp
    obtain ⟨k, ⟨I⟩, hk, -, -⟩ := IsDirectSum.exists_invStruct hp.2.1
      (s := c') (e := d') ⟨he'.1.target, hd'⟩ (hd i)
    obtain ⟨e₁, ⟨τ⟩⟩ := exists_compStruct e' k
    refine ⟨e₁, by simpa using he'.1.comp τ hk,
      (isCocartesianEdge_iff_of_compStruct τ he'.2).1
        ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
            ⟨I.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩))⟩
  choose e₁ he₁ using hlift
  let y : (Env' p) _⦋0⦌ := mkVertex p (X := A₀) hc₀
  have hy₁ : (π₁ p).app (op ⦋0⦌) y = c₀ := mkVertex_fst p (X := A₀) hc₀
  have hy₂ : (π₂ p).app (op ⦋0⦌) y = ComposableArrows.mk₀ A₀ := mkVertex_snd p (X := A₀) hc₀
  let e₁' (i : J) : Edge ((π₁ p).app (op ⦋0⦌) y) ((π₁ p).app (op ⦋0⦌) (z i)) :=
    Edge.mk (e₁ i).edge ((e₁ i).src_eq.trans hy₁.symm) (e₁ i).tgt_eq
  have he₁' (i : J) : IsCocartesianLift p (e₁' i) (γ i) := he₁ i
  refine ⟨y, fun i ↦ mkEdge p (e₁' i) (φ i) hy₂ (ha' i) (he₁' i).1,
    mkVertex_proj p (X := A₀) hc₀, fun i ↦ ⟨?_, mkEdge_isCocartesian p (e₁' i) (φ i) hy₂ (ha' i)
      (he₁' i) (hγ_inert i)⟩⟩
  have hproj := mkEdge_proj p (e₁' i) (φ i) hy₂ (ha' i) (he₁' i).1
  exact hproj.trans (mk₁_comp_eqToHom (haR i) (ρ N i))

/-! ### Transfer along `Env' ≅ Env` -/

private theorem exists_iso_env {C : SSet.{u}} (p : C ⟶ B.{u}) :
    ∃ e : Env' p ≅ monoidalEnvelope p, e.hom ≫ monoidalEnvelopeProj p = q' p := by
  obtain ⟨eAct, h₀, h₁⟩ := exists_iso_activeArrowsSubcomplex.{u}
  let j := pullback.map p (nerveMap.{u, u} activeSource.{u})
    p (activeArrowsSubcomplex.{u}.ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B)
    (𝟙 C) eAct.hom (𝟙 B) (by simp) (by rw [Category.comp_id, h₀])
  refine ⟨asIso j, ?_⟩
  change j ≫ pullback.snd _ _ ≫ activeArrowsSubcomplex.{u}.ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) B =
    pullback.snd _ _ ≫ nerveMap.{u, u} activeTarget.{u}
  rw [← Category.assoc, pullback.lift_snd, Category.assoc, h₁]

private theorem isInfinityOperad_of_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ B.{u}} {q : Y ⟶ B.{u}} (e : X ≅ Y) (he : e.hom ≫ q = p)
    (hp : IsInfinityOperad p) : IsInfinityOperad q := by
  have he' : e.inv ≫ p = q := (Iso.inv_comp_eq e).2 he.symm
  have sq_inv : IsPullback e.inv q p (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨he'.trans (Category.comp_id _).symm⟩
  have sq_hom : IsPullback e.hom p q (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro M N f hf y hy
    have hx : p.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = ComposableArrows.mk₀ M := by
      rw [← hy, ← he']
      rfl
    obtain ⟨x', d, hd₁, hd₂⟩ := hp.1 M N f hf (e.inv.app (op ⦋0⦌) y) hx
    have hsrc : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) y
    let d' : Edge y (e.hom.app (op ⦋0⦌) x') :=
      Edge.mk ((d.map e.hom).edge) ((d.map e.hom).src_eq.trans hsrc) (d.map e.hom).tgt_eq
    refine ⟨e.hom.app (op ⦋0⦌) x', d', ?_, ?_⟩
    · change q.app (op ⦋1⦌) (e.hom.app (op ⦋1⦌) d.edge) = _
      have := ConcreteCategory.congr_hom (congr_app he (op ⦋1⦌)) d.edge
      exact this.trans hd₁
    · refine HigherToposTheory.isCocartesianEdge_of_isPullback sq_inv _ ?_
      have hcomp : SSet.yonedaEquiv.symm d'.edge ≫ e.inv = SSet.yonedaEquiv.symm d.edge := by
        rw [SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm
          (ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋1⦌)) d.edge)
      rw [hcomp]
      exact hd₂
  · intro M N f x y hx hy z d hd
    have sq_pt : IsPullback e.inv (stdSimplex.isTerminalObj₀.from Y)
        (stdSimplex.isTerminalObj₀.from X) (𝟙 (Δ[0] : SSet.{u})) :=
      IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hmap (a b : Y _⦋0⦌) : IsIso (rightMappingSpaceMap e.inv a b) :=
      isIso_rightMappingSpaceMap_of_isPullback sq_pt a b
        (nonempty_isTerminal_rightMappingSpace_point _ _).some
        (nonempty_isTerminal_rightMappingSpace_point _ _).some
    subst he'
    refine IsMappingSpaceProduct.of_map hmap (fun i ↦ (hd i).1) ?_
    refine hp.2.1 M N f (e.inv.app (op ⦋0⦌) x) (e.inv.app (op ⦋0⦌) y) hx hy
      (fun i ↦ e.inv.app (op ⦋0⦌) (z i)) (fun i ↦ (d i).map e.inv) fun i ↦ ⟨(hd i).1, ?_⟩
    refine HigherToposTheory.isCocartesianEdge_of_isPullback sq_hom _ ?_
    have hcomp : SSet.yonedaEquiv.symm ((d i).map e.inv).edge ≫ e.hom =
        SSet.yonedaEquiv.symm (d i).edge := by
      rw [SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋1⦌)) (d i).edge)
    rw [hcomp]
    exact (hd i).2
  · intro N z hz
    have hz' (i) : p.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (z i)) =
        ComposableArrows.mk₀ (FinitePointed.obj 1) := by
      rw [← hz i, ← he']
      rfl
    obtain ⟨x, d, hx, hd⟩ := hp.2.2 N (fun i ↦ e.inv.app (op ⦋0⦌) (z i)) hz'
    have htgt (i) : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (z i)) = z i :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) (z i)
    let d' (i) : Edge (e.hom.app (op ⦋0⦌) x) (z i) :=
      Edge.mk ((d i).map e.hom).edge ((d i).map e.hom).src_eq (((d i).map e.hom).tgt_eq.trans (htgt i))
    refine ⟨e.hom.app (op ⦋0⦌) x, d', ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · have := ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) x
      exact this.trans hx
    · have := ConcreteCategory.congr_hom (congr_app he (op ⦋1⦌)) (d i).edge
      exact this.trans (hd i).1
    · refine HigherToposTheory.isCocartesianEdge_of_isPullback sq_inv _ ?_
      have hcomp : SSet.yonedaEquiv.symm (d' i).edge ≫ e.inv = SSet.yonedaEquiv.symm (d i).edge := by
        rw [SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm
          (ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋1⦌)) (d i).edge)
      rw [hcomp]
      exact (hd i).2

end

end MonoidalEnvelope

/-- For any ∞-operad `p : C ⟶ N(Fin∗)`, its symmetric monoidal envelope
`Env = C ×_{N(Fin∗)} Act(N(Fin∗))` is a quasicategory, and target evaluation `q : Env ⟶ N(Fin∗)` is
a symmetric monoidal ∞-category (a coCartesian fibration of ∞-operads over `N(Fin∗)`). -/
public theorem monoidalEnvelope_isSymmetricMonoidal {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (hp : IsInfinityOperad p) :
    ∃ _ : (monoidalEnvelope p).Quasicategory,
      IsCocartesianFibration (monoidalEnvelopeProj p) ∧
      IsInfinityOperad (monoidalEnvelopeProj p) := by
  obtain ⟨e, he⟩ := MonoidalEnvelope.exists_iso_env p
  have he' : e.inv ≫ MonoidalEnvelope.q' p = monoidalEnvelopeProj p :=
    (Iso.inv_comp_eq e).2 he.symm
  have sq : IsPullback e.inv (monoidalEnvelopeProj p) (MonoidalEnvelope.q' p) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he'.trans (Category.comp_id _).symm⟩
  let _ := MonoidalEnvelope.quasicategory_env' p
  have hcocart' : IsCocartesianFibration (MonoidalEnvelope.q' p) :=
    MonoidalEnvelope.isCocartesianFibration_q' p hp.1
  have hcocart : IsCocartesianFibration (monoidalEnvelopeProj p) :=
    HigherToposTheory.isCocartesianFibration_of_isPullback sq hcocart'
  have : InnerFibration (monoidalEnvelopeProj p) :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hcocart).1
  let hq : (monoidalEnvelope p).Quasicategory :=
    SSet.quasicategory_of_innerFibration (monoidalEnvelopeProj p)
  have hop' : IsInfinityOperad (MonoidalEnvelope.q' p) := by
    refine ⟨?_, MonoidalEnvelope.hasSegalMappingSpaces_q' p hp,
      MonoidalEnvelope.hasSegalObjects_q' p hp⟩
    intro M N f _ x hx
    obtain ⟨y, e₀, he₀₁, he₀₂⟩ := exists_cocartesian_edge hcocart' (nerve.edgeMk f) hx
    exact ⟨y, e₀, he₀₁, he₀₂⟩
  exact ⟨hq, hcocart, MonoidalEnvelope.isInfinityOperad_of_iso e he hop'⟩

end HigherAlgebra.Operad
