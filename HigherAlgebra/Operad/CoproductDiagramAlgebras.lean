module

public import HigherAlgebra.Operad.ChosenInputColocalization
public import HigherAlgebra.Operad.CoproductDiagramOperad
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.ColocalizationFunctors
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NervePullbackEdges
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Maps of ∞-operads to the family of coproduct diagrams

A map from an ∞-operad `r` to the family of coproduct diagrams with values in `C` corresponds to a
functor to `C` from the pullback of `r` to finite pointed sets with a chosen ordinary element. If
`r` is unital, then the map preserves inert edges if and only if this functor inverts the
colocalizing edges with source over the ordinary element of `⟨1⟩`
(`isOperadMap_iff_invertsColocalizing`).

An inert edge of the family is the same as an edge over an inert morphism whose components are
equivalences. The colocalizing edges are sections of coCartesian lifts of the morphisms `ρ M i`, so
a functor inverts them if and only if it inverts these lifts, and it is enough to test inert edges
over the morphisms `ρ M i`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open LeanFormalizations.Quasicategories (IsInitial)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CoproductDiagrams

open FinitePointed (ChosenInput IsInert ρ)
open FinitePointed.ChosenInput

variable {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}

/-- The pullback of a quasicategory to finite pointed sets with a chosen ordinary element is a
quasicategory. -/
instance quasicategory_pullback_projection (r : O ⟶ FinitePointed.nerve.{u}) :
    (pullback r (nerveMap projection)).Quasicategory := by
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  exact (HigherToposTheory.innerFibration_nerve_iff_quasicategory
    (pullback.snd r (nerveMap projection))).1 inferInstance

omit [C.Quasicategory] in
private theorem component_eq {K : SSet.{u}} (f : K ⟶ (family C).left)
    (g : K ⟶ nerve ChosenInput.{u}) (h : f ≫ (family C).hom = g ≫ nerveMap projection) :
    component f g h = pullback.lift f g h ≫ evaluation C := by
  have h₁ : (classify (family C).hom C).symm (evaluation C) = 𝟙 (family C) := by
    refine (Equiv.symm_apply_eq _).2 ((classify_eq_restrict (k := (family C).hom) (𝟙 _)).trans
      (Eq.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)) (Category.id_comp _))).symm <;>
      simp [restrict]
  rw [← component_classify_symm (family C).hom (evaluation C) f g h]
  exact component_congr (by rw [h₁]; exact (Category.comp_id f).symm) rfl _

omit [C.Quasicategory] [O.Quasicategory] in
private theorem component_comp_left (F : Over.mk r ⟶ family C) {K : SSet.{u}} (k : K ⟶ O)
    (g : K ⟶ nerve ChosenInput.{u}) (h : k ≫ r = g ≫ nerveMap projection)
    (h' : (k ≫ F.left) ≫ (family C).hom = g ≫ nerveMap projection) :
    component (k ≫ F.left) g h' = pullback.lift k g h ≫ classify r C F := by
  rw [← component_classify_symm r (classify r C F) k g h]
  exact component_congr (by rw [Equiv.symm_apply_apply]) rfl _

/-- The components of a coCartesian lift of an inert morphism are equivalences. -/
theorem isIso_homMk_map_evaluation {x y : (pullback (family C).hom (nerveMap projection)) _⦋0⦌}
    {e : Edge x y} {A B : ChosenInput.{u}} {f : A ⟶ B} (hf : IsInert (projection.map f))
    (he : EdgeOver (pullback.snd _ _) e f)
    (hc : IsCocartesianLift (family C).hom (e.map (pullback.fst _ _)) (projection.map f)) :
    IsIso (homMk (e.map (evaluation C))) := by
  have sq := IsPullback.of_hasPullback (family C).hom (nerveMap projection.{u})
  set a := pullback.fst (family C).hom (nerveMap projection.{u})
  set b := pullback.snd (family C).hom (nerveMap projection.{u})
  -- Compare `e` with a coCartesian lift whose components are degenerate.
  obtain ⟨e₀, he₀, hs, hcoc, hcomp⟩ := exists_inert_lift hf
    (SSet.yonedaEquiv.symm (a.app (op ⦋0⦌) x))
    ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hc.1.source))
  obtain ⟨y', e', he'⟩ : ∃ (y' : (family C).left _⦋0⦌) (e' : Edge (a.app (op ⦋0⦌) x) y'),
      SSet.yonedaEquiv.symm e'.edge = e₀ :=
    ⟨_, Edge.mk (SSet.yonedaEquiv e₀) ((SSet.yonedaEquiv_naturality _ _).trans
      ((congrArg SSet.yonedaEquiv hs).trans (Equiv.apply_symm_apply _ _))) rfl,
      Equiv.symm_apply_apply _ _⟩
  have hl : IsCocartesianLift (family C).hom e' (projection.map f) :=
    ⟨(symm_edge_comp_eq_nerveEdge_iff e' _).1 (he'.symm ▸ he₀), he'.symm ▸ hcoc⟩
  obtain ⟨j, hj, ⟨τ⟩, hj₁⟩ := hl.exists_invStruct hc
  obtain ⟨y₁, rfl, hy₁⟩ := Types.exists_of_isPullback (sq.app (op ⦋0⦌)) y'
    (ComposableArrows.mk₀ B) (hl.1.target.trans (ComposableArrows.ext₀ rfl).symm)
  obtain ⟨e₁, rfl, he₁⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback sq e'
    (Edge.mk (ComposableArrows.mk₁ f) ((nerve.edgeMk f).src_eq.trans he.source.symm)
      ((nerve.edgeMk f).tgt_eq.trans hy₁.symm))
    (hl.1.trans (nerveMap_app_mk₁ projection f).symm)
  obtain ⟨j₁, rfl, hj₂⟩ := LeanFormalizations.Quasicategories.exists_edge_of_isPullback sq j
    (Edge.mk (ComposableArrows.mk₁ (𝟙 B)) ((nerve.edgeMk (𝟙 B)).src_eq.trans hy₁.symm)
      ((nerve.edgeMk (𝟙 B)).tgt_eq.trans he.target.symm))
    (hj₁.trans (nerveMap_app_mk₁ projection (𝟙 B)).symm)
  have he₁' : EdgeOver b e₁ f := congrArg Edge.edge he₁
  have hj₁' : EdgeOver b j₁ (𝟙 B) := congrArg Edge.edge hj₂
  have hc' := homMk_comp_eq_of_isPullback sq he₁' hj₁' ((Category.comp_id f).symm ▸ he)
    (nonempty_compStruct_iff.1 ⟨τ⟩)
  have : IsIso (homMk j₁) := isIso_homMk_of_isPullback_nerveMap sq hj₁'
    ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 hj)
  have : IsIso (homMk (e₁.map (evaluation C))) := by
    refine (isEquivalenceEdge_edge_iff _).1 ?_
    have h := hcomp (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
      (((SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₁ projection f))).symm)
    have h' : SSet.yonedaEquiv.symm (e₁.map (evaluation C)).edge = _ := Eq.trans ?_ h
    · rw [h']
      exact isEquivalenceEdge_σ_comp _
    · refine Eq.trans ?_ (component_eq _ _ _).symm
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      refine congrArg (· ≫ evaluation C) (pullback.hom_ext ?_ ?_)
      · rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp]
        exact he'
      · rw [pullback.lift_snd, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ he₁'
  have : IsIso (homMk (j₁.map (evaluation C))) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory (evaluation C)).map (homMk j₁)))
  obtain ⟨τ'⟩ := nonempty_compStruct_iff.2 hc'
  rw [← HomotopyCategory.homMk_comp_homMk (τ'.map (evaluation C))]
  infer_instance

private theorem isCocartesianLift_congr {X : SSet.{u}} {D : Type u} [SmallCategory D]
    {p : X ⟶ nerve D} {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} {M N : D} {f : M ⟶ N}
    (h : e.edge = e'.edge) (he : IsCocartesianLift p e f) : IsCocartesianLift p e' f :=
  ⟨(congrArg _ h.symm).trans he.1, h ▸ he.2⟩

private theorem edgeOver_map {X Y : SSet.{u}} {D : Type u} [SmallCategory D] {p : X ⟶ nerve D}
    {q : Y ⟶ nerve D} {g : X ⟶ Y} (h : g ≫ q = p) {x y : X _⦋0⦌} {e : Edge x y} {M N : D}
    {f : M ⟶ N} (he : EdgeOver p e f) : EdgeOver q (e.map g) f := by
  subst h
  exact he

omit [O.Quasicategory] in
private theorem isCocartesianLift_map {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {F : O ⟶ X} (hF : IsOperadMap r p F) {x y : O _⦋0⦌}
    {e : Edge x y} {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (he : IsCocartesianLift r e f) : IsCocartesianLift p (e.map F) f := by
  have h := (hF.2 _ (isInertEdge_iff.2 ⟨_, _, _, hf, he⟩)).2
  rw [SSet.yonedaEquiv_symm_comp] at h
  exact ⟨edgeOver_map hF.1 he.1, h⟩

omit [O.Quasicategory] in
/-- A map of ∞-operads to the family of diagrams gives a diagram that takes the edges over
coCartesian lifts of the morphisms `ρ N i` to equivalences. -/
private theorem isIso_homMk_map_classify {F : Over.mk r ⟶ family C}
    (hF : IsOperadMap r (family C).hom F.left)
    {w d : (pullback r (nerveMap projection)) _⦋0⦌} {e : Edge w d} {A : ChosenInput.{u}}
    (he : EdgeOver (pullback.snd r (nerveMap projection)) e (toUnit A))
    (hc : IsCocartesianLift r (e.map (pullback.fst r (nerveMap projection))) (ρ A.1 A.2)) :
    IsIso (homMk (e.map (classify r C F))) := by
  have h₁ : restrict (l := (family C).hom) F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ F.left := by
    simp [restrict]
  have h₂ : restrict (l := (family C).hom) F ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp [restrict]
  have key : IsIso (homMk ((e.map (restrict (l := (family C).hom) F)).map (evaluation C))) :=
    isIso_homMk_map_evaluation (f := toUnit A) (FinitePointed.isInert_ρ A.1 A.2)
      (edgeOver_map h₂ he) (isCocartesianLift_congr
        (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋1⦌)) e.edge).symm
        (isCocartesianLift_map hF (FinitePointed.isInert_ρ A.1 A.2) hc))
  rw [classify_eq_restrict F]
  exact key

/-- Let `r` be a unital ∞-operad. A map from `r` to the family of diagrams in `C` is a map of
∞-operads if and only if the corresponding functor to `C` inverts all edges that are colocalizing
for the objects over the ordinary element of `⟨1⟩`. -/
theorem isOperadMap_iff_invertsColocalizing (hr : IsInfinityOperad r)
    (h₀ : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsInitial O x) (F : Over.mk r ⟶ family C) :
    IsOperadMap r (family C).hom F.left ↔
      InvertsColocalizing (overUnit (pullback.snd r (nerveMap projection))) (classify r C F) := by
  have sq := IsPullback.of_hasPullback r (nerveMap projection.{u})
  have hC : IsInfinityOperad (family C).hom := isInfinityOperad_family
  have hF : F.left ≫ (family C).hom = r := Over.w F
  refine ⟨fun h d w s₀ ⟨hd, hs₀⟩ ↦ ?_, fun h ↦ ⟨hF, ?_⟩⟩
  · obtain ⟨A, d', π, s, hπ', he, hs, hsc⟩ := hr.exists_edge_isColocalizing h₀ sq w
    obtain ⟨g, _, hg⟩ := hs₀.exists_isIso hsc hd hπ'.target
    have : IsIso ((mapHomotopyCategory (classify r C F)).map (homMk π)) :=
      isIso_homMk_map_classify h hπ' he
    have h₁ := congrArg (mapHomotopyCategory (classify r C F)).map hs
    replace h₁ := (Functor.map_comp _ _ _).symm.trans (h₁.trans (CategoryTheory.Functor.map_id _ _))
    have : IsIso ((mapHomotopyCategory (classify r C F)).map (homMk s)) := by
      rw [IsIso.eq_inv_of_inv_hom_id h₁]
      infer_instance
    have h₂ := congrArg (mapHomotopyCategory (classify r C F)).map hg
    rw [Functor.map_comp] at h₂
    have : IsIso ((mapHomotopyCategory (classify r C F)).map (homMk s₀)) :=
      h₂ ▸ IsIso.comp_isIso' inferInstance ‹_›
    exact this
  · refine (forall_isInertEdge_iff_forall_ρ hr.1 hC.1 hC.2.1 hF).2 fun N i e he hi ↦ ?_
    have he' : (e ≫ F.left) ≫ (family C).hom = nerveEdge (ρ N i) := by
      rw [Category.assoc, hF, he]
    refine ⟨⟨_, _, _, he', FinitePointed.isInert_ρ N i⟩,
      isCocartesianEdge_of_components (FinitePointed.isInert_ρ N i) _ he' fun g hg ↦ ?_⟩
    obtain ⟨i', ⟨j⟩, hij, rfl⟩ := exists_eq_inputEdge (α := ρ N i) (he'.symm.trans hg)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i' = i :=
      (Option.some_injective _
        ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i ⟨0⟩ (some i')).1 hij))
    rw [component_comp_left F e _ (he.trans (inputEdge_projection _ hij).symm)]
    set t : (Δ[1] : SSet.{u}) ⟶ pullback r (nerveMap projection) := pullback.lift e _ _ with ht
    obtain ⟨w, d, π, hπ⟩ : ∃ (w d : (pullback r (nerveMap projection)) _⦋0⦌) (π : Edge w d),
        SSet.yonedaEquiv.symm π.edge = t :=
      ⟨_, _, Edge.mk' (SSet.yonedaEquiv t), Equiv.symm_apply_apply _ _⟩
    have h₁ : SSet.yonedaEquiv.symm (π.map (pullback.fst r (nerveMap projection))).edge = e := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hπ, ht, pullback.lift_fst]
    have h₂ : EdgeOver (pullback.snd r (nerveMap projection)) π (toUnit ⟨N, i'⟩) := by
      refine SSet.yonedaEquiv.symm.injective ?_
      rw [← SSet.yonedaEquiv_symm_comp, hπ, ht, pullback.lift_snd]
      rfl
    have h₃ : IsCocartesianLift r (π.map (pullback.fst r (nerveMap projection))) (ρ N i') :=
      ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 (h₁.symm ▸ he), h₁.symm ▸ hi.2⟩
    obtain ⟨s, hs, hsc⟩ := hr.exists_isColocalizing h₀ sq h₂ h₃
    have h₄ : IsIso ((mapHomotopyCategory (classify r C F)).map (homMk s)) := h s ⟨h₂.target, hsc⟩
    have h₅ := congrArg (mapHomotopyCategory (classify r C F)).map hs
    replace h₅ := (Functor.map_comp _ _ _).symm.trans
      (h₅.trans (CategoryTheory.Functor.map_id _ _))
    have h₆ : IsIso ((mapHomotopyCategory (classify r C F)).map (homMk π)) := by
      rw [IsIso.eq_inv_of_hom_inv_id h₅]
      infer_instance
    rw [← hπ, SSet.yonedaEquiv_symm_comp]
    exact (isEquivalenceEdge_edge_iff (π.map (classify r C F))).2 h₆

end HigherAlgebra.Operad.CoproductDiagrams
