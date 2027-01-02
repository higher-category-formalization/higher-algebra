module

public import HigherAlgebra.Operad.Corolla.Basic
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.Operad.RelativeAlgebraRestriction
import HigherAlgebra.Operad.PointedOperadAlgebras
import HigherAlgebra.Quasicategory.IdentityFibration
import HigherAlgebra.Quasicategory.NerveFiberIso
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter5.LimitClosedSectionCategories
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Maps of ∞-operads from corollas

Let `O` be an ∞-operad. Every object of `O` over `N` is the value at the source of the corolla of a
map of ∞-operads on the input colors (`exists_inputOperadMap`). Together with an active edge over
`N ⟶ ⟨1⟩` it extends to the corolla (`exists_corollaOperadMap`).
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra HigherAlgebra.Operad
  HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.Corolla

variable {Z : SSet.{u}} [Z.Quasicategory] {z : Z ⟶ FinitePointed.nerve.{u}}

/-- The unary object with color `i`. -/
private abbrev unaryInputObj (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    (inputOperad N).Operators :=
  ⟨FinitePointed.obj 1, fun _ ↦ i⟩

private theorem fiber_ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity))
    (j : ULift.{u} (Fin (FinitePointed.obj.{u} 1).arity)) :
    (FinitePointed.ρ N i).toFun (some i) = some j ∧
      ∀ k : FinitePointed.Fiber (FinitePointed.ρ N i) j, k.1 = i := by
  obtain rfl : j = ⟨(0 : Fin 1)⟩ := ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)
  exact ⟨(FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i ⟨0⟩ _).2 rfl, fun k ↦
    Option.some.inj ((FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i ⟨0⟩ _).1 k.2)⟩

/-- The morphism over `ρ N i` to the unary object with color `i`. -/
private def inputLegHom (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    allInputsObj N ⟶ unaryInputObj N i :=
  ColoredOperad.Operators.lift (allInputsObj N) (FinitePointed.ρ N i)
    (fun j ↦ ⟨i, (fiber_ρ N i j).1⟩) fun j k ↦ Subtype.ext ((fiber_ρ N i j).2 k)

private theorem isInertEdge_inputLegHom (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    IsInertEdge (inputProj N) (nerveEdge (inputLegHom N i)) := by
  refine ⟨⟨_, _, FinitePointed.ρ N i, nerveEdge_comp_nerveMap _ _, FinitePointed.isInert_ρ N i⟩,
    @isCocartesianEdge_nerveMap _ _ _ _ (inputOperad N).projection _ _ (inputLegHom N i) ?_⟩
  exact ColoredOperad.Operators.isStronglyCocartesian_lift (allInputsObj N)
    (FinitePointed.ρ N i) (fun j ↦ ⟨i, (fiber_ρ N i j).1⟩) fun j k ↦
      Subtype.ext ((fiber_ρ N i j).2 k)

private noncomputable def unaryToFiber (N : FinitePointed.{u}) :
    Discrete (ULift.{u} (Fin N.arity)) ⥤ (inputToInert N).Fiber ⟨FinitePointed.obj 1⟩ :=
  Discrete.functor fun i ↦ ⟨unaryInputObj N i, rfl⟩

/-- The objects of the input operad over `⟨1⟩` form the discrete category of colors. -/
private theorem exists_isPullback_unaryInputObj (N : FinitePointed.{u}) :
    ∃ i : nerve (Discrete (ULift.{u} (Fin N.arity))) ⟶ inputNerve N,
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (nerveMap.{u, u} (inputToInert N))
        (SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩)) ∧
      ∀ c, i.app (op ⦋0⦌) (nerveVertex ⟨c⟩) = nerveVertex (unaryInputObj N c) := by
  have hT : (inputToInert N).Faithful := ⟨fun {A B f g} h ↦ by
    obtain ⟨f, f'⟩ := f
    obtain ⟨g, g'⟩ := g
    obtain rfl : f = g := congrArg (·.1) h
    exact congrArg _ (Subsingleton.elim _ _)⟩
  have : (unaryToFiber N).Full := ⟨fun {a b} φ ↦ by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain rfl : a = b := ((φ.1.2 ⟨(0 : Fin 1)⟩).down.down).choose_spec.2
    refine ⟨𝟙 _, Functor.Fiber.hom_ext ((inputToInert N).map_injective ?_)⟩
    have : (inputToInert N).IsHomLift (𝟙 ((inputToInert N).obj
        ((unaryToFiber N).obj ⟨a⟩).1)) φ.1 := φ.2
    exact (congrArg _ ((congrArg _ ((unaryToFiber N).map_id _)).trans
      (CategoryTheory.Functor.map_id _ _))).trans ((CategoryTheory.Functor.map_id _ _).trans
      (IsHomLift.eq_of_isHomLift (inputToInert N) (𝟙 _) φ.1))⟩
  have : (unaryToFiber N).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨e, he⟩ := exists_iso_nerveFiber (unaryToFiber N) ⟨fun ⟨a⟩ ⟨b⟩ h ↦ by
      have h : unaryInputObj N a = unaryInputObj N b := congrArg (·.1) h
      exact congrArg _ (congrFun (eq_of_heq (Sigma.mk.inj h).2) ⟨(0 : Fin 1)⟩),
    fun ⟨⟨A, X⟩, h⟩ ↦ by
      obtain rfl : A = FinitePointed.obj 1 := congrArg (·.obj) h
      exact ⟨⟨X ⟨(0 : Fin 1)⟩⟩, Subtype.ext (congrArg (Sigma.mk _) (funext fun j ↦ congrArg X
        (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _))))⟩⟩
  exact ⟨e.hom ≫ nerveFiberι _ _, (IsPullback.of_hasPullback _ _).of_iso e.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
          exact congrArg _ (ComposableArrows.ext₀ rfl)),
    fun c ↦ (he _ _).trans (ComposableArrows.ext₀ rfl)⟩

omit [Z.Quasicategory] in
/-- A family of objects as a map from the nerve of a discrete category. -/
private theorem exists_discrete_hom {J : Type u} (x : J → Z _⦋0⦌) :
    ∃ g : nerve (Discrete J) ⟶ Z, (∀ c, g.app (op ⦋0⦌) (nerveVertex ⟨c⟩) = x c) ∧
      ∀ w, (∀ c, z.app (op ⦋0⦌) (x c) = w) → g ≫ z = SSet.const w := by
  let g : nerve (Discrete J) ⟶ Z :=
    { app n := ↾fun s ↦ Z.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (x (s.obj 0).as)
      naturality n m α := by
        ext s
        have h : (s.obj (α.unop.toOrderHom 0)).as = (s.obj 0).as :=
          (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))).symm
        change Z.map _ (x (s.obj (α.unop.toOrderHom 0)).as) = Z.map α (Z.map _ (x (s.obj 0).as))
        rw [h, ← ConcreteCategory.comp_apply, ← Z.map_comp]
        rfl }
  refine ⟨g, fun c ↦ ?_, fun w hw ↦ ?_⟩
  · change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (x c) = x c
    rw [SimplexCategory.Hom.ext_zero_left (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _) rfl]
    simp
  · ext n s
    change z.app n (Z.map _ (x _)) = _
    rw [NatTrans.naturality_apply, hw]
    rfl

/-- If `f` is a categorical fibration, then isomorphisms in the base lift with given source. -/
private theorem exists_coherentIso_lift {X Y : SSet.{u}} {f : X ⟶ Y} (hf : categoricalFibrations f)
    (x : (Δ[0] : SSet.{u}) ⟶ X) (h : coherentIso.{u} ⟶ Y)
    (w : x ≫ f = SSet.const coherentIso.x₀ ≫ h) :
    ∃ x' : (Δ[0] : SSet.{u}) ⟶ X, x' ≫ f = SSet.const coherentIso.x₁ ≫ h := by
  have sq : CommSq x coherentIso.sourceInclusion f h :=
    ⟨by rw [w, coherentIso.sourceInclusion_eq_const]⟩
  have := hf coherentIso.sourceInclusion ⟨stdSimplex.isTerminalObj₀.mono_from _,
    coherentIso.categoricalEquivalence_sourceInclusion⟩
  exact ⟨SSet.const coherentIso.x₁ ≫ sq.lift, by rw [Category.assoc, sq.fac_right]⟩

/-- Every object over `N` is the value of a map of ∞-operads on the input colors of the corolla. -/
public theorem exists_inputOperadMap (hz : IsInfinityOperad z) {N : FinitePointed.{u}} {x : Z _⦋0⦌}
    (hx : z.app (op ⦋0⦌) x = ComposableArrows.mk₀ N) :
    ∃ F : inputNerve N ⟶ Z, IsOperadMap (inputProj N) z F ∧
      SSet.const (nerveVertex (allInputsObj N)) ≫ F = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Z) := by
  obtain ⟨y, g, hy, hg⟩ := hz.1.exists_isDirectSum hx
  obtain ⟨i, sq, hi⟩ := exists_isPullback_unaryInputObj N
  obtain ⟨y', hy', hy''⟩ := exists_discrete_hom (z := z) y
  obtain ⟨F, hFz, hF, hiF⟩ := exists_extension_of_trivialKanFibrations_restrictTo _
    (trivialKanFibrations_restrictTo_unary (isInfinityOperad_inputProj N) hz sq
      (b := SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (by
        rw [reassoc_of% sq.w, SSet.const_comp, SSet.comp_const]
        exact congrArg _ (ComposableArrows.ext₀ rfl))) y' (hy'' _ hy)
  have hF : IsOperadMap (inputProj N) z F := hF
  have hFz : F ≫ z = inputProj N := hFz
  -- Compare the value of `F` at the source with `x`.
  let g' (c : ULift.{u} (Fin N.arity)) :
      Edge (F.app (op ⦋0⦌) (nerveVertex (allInputsObj N))) (y c) :=
    ((nerve.edgeMk (inputLegHom N c)).map F).ofEq rfl (by
      have h := ConcreteCategory.congr_hom (congr_app hiF (op ⦋0⦌)) (nerveVertex ⟨c⟩)
      rw [hy', NatTrans.comp_app, ConcreteCategory.comp_apply, hi] at h
      exact h)
  have hg' : IsDirectSum z y _ g' := by
    refine ⟨(ConcreteCategory.congr_hom (congr_app hFz _) _).trans (ComposableArrows.ext₀ rfl),
      fun c ↦ ⟨?_, ?_⟩⟩
    · exact (ConcreteCategory.congr_hom (congr_app hFz _) _).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · have := (hF.2 _ (isInertEdge_inputLegHom N c)).2
      exact (SSet.yonedaEquiv_symm_comp _ _) ▸ this
  obtain ⟨k, ⟨hk⟩, hk', -⟩ := hg'.exists_invStruct hz.2.1 hg
  obtain ⟨h, h₀, h₁, hhz⟩ : ∃ h : coherentIso.{u} ⟶ Z,
      h.app (op ⦋0⦌) coherentIso.x₀ = F.app (op ⦋0⦌) (nerveVertex (allInputsObj N)) ∧
      h.app (op ⦋0⦌) coherentIso.x₁ = x ∧ h ≫ z = SSet.const (nerveVertex N) := by
    obtain ⟨b, rfl⟩ := exists_nerveFiber_vertex hx
    obtain ⟨a, ha⟩ := exists_nerveFiber_vertex hg'.1
    obtain ⟨l, hl⟩ := exists_nerveFiber_edge (k.ofEq ha.symm rfl) hk'
    have : IsIso (homMk k) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨hk⟩
    have : InnerFibration z := (innerFibration_nerve_iff_quasicategory z).2 ‹_›
    have hl' : IsIso (homMk l) := (isIso_homMk_iff_nonempty_invStruct _).2
      (nonempty_invStruct_of_nerveFiber_edge l (hl ▸ isCocartesianEdge_of_isIso_homMk z k))
    obtain ⟨h, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices (@asIso _ _ _ _ (homMk l) hl')
    refine ⟨h ≫ nerveFiberι z N, ?_, ?_, ?_⟩
    · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h₀, ha]
    · rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h₁]
    · rw [Category.assoc, pullback.condition]
      exact (congrArg (h ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
  -- Lift this isomorphism to maps of ∞-operads.
  let v : (Δ[0] : SSet.{u}) ⟶ inputNerve N := SSet.const (nerveVertex (allInputsObj N))
  have hv : v ≫ inputProj N = SSet.const (nerveVertex N) :=
    (SSet.const_comp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl))
  have : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  have hf : categoricalFibrations ((relativeAlgebraSubcomplex (𝟙 _) (inputProj N) z).ι ≫
      sectionSpaceRestrictTo z v hv) := by
    have hz' := hz.isOperadFibration
    refine categoricalFibrations.comp_mem _ _ ?_
      (categoricalFibrations_sectionSpaceRestrictTo ?_ v hv)
    · exact IsOperadFibration.categoricalFibrations_relativeAlgebraSubcomplex_ι
        (by rwa [Category.comp_id])
    · exact (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations z).1 hz'.2
  obtain ⟨vF, hvF⟩ := exists_relativeAlgebra_sectionAt_eq (s := 𝟙 _) hFz
    (by simpa only [Category.comp_id] using hF)
  let H : coherentIso.{u} ⟶ sectionSpace z (SSet.const (nerveVertex N) : Δ[0] ⟶ _) :=
    (sectionSpaceHomEquiv _ _ _).symm ⟨snd _ _ ≫ h, by
      rw [Category.assoc, hhz]
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm⟩
  have hH (t) (s : (Δ[0] : SSet.{u}) _⦋0⦌) :
      sectionAt (SSet.const t ≫ H) s = SSet.const (h.app (op ⦋0⦌) t) := by
    rw [sectionAt, sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply,
      lift_whiskerLeft_assoc, lift_snd_assoc, Category.assoc]
    exact (congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans (SSet.comp_const _ _)
  obtain ⟨w, hw⟩ := exists_coherentIso_lift hf vF H (sectionSpace_hom_ext_of_sectionAt (by
    refine (sectionAt_restrictTo _ _ (vF ≫ Subcomplex.ι _) _).trans ?_
    rw [hvF, hH, SSet.const_comp, h₀]))
  refine ⟨sectionAt (w ≫ Subcomplex.ι _) (stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · simpa only [Category.comp_id] using isOperadMap_sectionAt w _
  · rw [← sectionAt_restrictTo (q := z) v hv, Category.assoc, hw, hH, h₁]

/-- Every object over `⟨1⟩` is the value of a map of ∞-operads on the trivial ∞-operad. -/
public theorem exists_trivialOperadMap (hz : IsInfinityOperad z) {x : Z _⦋0⦌}
    (hx : z.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    ∃ F : nerve (WideSubcategory FinitePointed.inert.{u}) ⟶ Z, IsOperadMap trivialOperad z F ∧
      SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩) ≫ F =
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Z) := by
  have hT : IsInfinityOperad (𝟙 _ ≫ trivialOperad.{u}) := by
    rw [Category.id_comp]
    exact isInfinityOperad_inert
  obtain ⟨F, -, hF, h⟩ := exists_extension_of_trivialKanFibrations_restrictTo _
    (trivialKanFibrations_restrictTo_unary (b := SSet.const (nerveVertex (FinitePointed.obj 1)))
      hT hz (i := SSet.const (nerveVertex ⟨FinitePointed.obj 1⟩))
      (IsPullback.of_id_snd) (by
        rw [Category.id_comp, SSet.const_comp]
        exact congrArg _ (ComposableArrows.ext₀ rfl))) (SSet.const x)
    (by rw [SSet.const_comp, hx]; exact congrArg _ (ComposableArrows.ext₀ rfl))
  exact ⟨F, by rwa [Category.id_comp] at hF, h⟩

/-- A map of ∞-operads on the input colors and an active edge with the same source extend to the
corolla. -/
public theorem exists_corollaOperadMap (hz : IsInfinityOperad z) {N : FinitePointed.{u}}
    {φ : (Δ[1] : SSet.{u}) ⟶ Z} (hφ : φ ≫ z = activeEdge N ≫ corollaProj N)
    {F : inputNerve N ⟶ Z} (hF : IsOperadMap (inputProj N) z F)
    (h : SSet.const (nerveVertex (allInputsObj N)) ≫ F = stdSimplex.δ 1 ≫ φ) :
    ∃ f : corollaNerve N ⟶ Z, IsOperadMap (corollaProj N) z f ∧
      activeEdge N ≫ f = φ ∧ inputIncl N ≫ f = F := by
  have hN' := isInfinityOperad_corollaProj N
  obtain ⟨vφ, hvφ⟩ := exists_sectionAt_eq φ hφ
  obtain ⟨vF, hvF⟩ := exists_relativeAlgebra_sectionAt_eq (s := 𝟙 _) hF.1
    (by simpa only [Category.comp_id] using hF)
  have hs : SSet.const (nerveVertex (allInputsObj N)) ≫ inputIncl N =
      (SSet.const (nerveVertex (sourceObj N)) : (Δ[0] : SSet.{u}) ⟶ _) :=
    (SSet.const_comp _ _).trans (congrArg _ (ComposableArrows.ext₀ rfl))
  have hz' : IsInfinityOperad (z ≫ 𝟙 _) := by rwa [Category.comp_id]
  obtain ⟨l₀, w, hl₀, ht⟩ := exists_trivialKanFibrations_corolla (d := 𝟙 (corollaNerve N))
    (a := corollaProj N) (s := 𝟙 _) (q := z) (isCocartesianFibration_id _) isInfinityOperad_id
    (by rwa [Category.id_comp]) (by rw [Category.id_comp]; exact isOperadMap_structureMap _) hz'
    (by simpa only [Category.comp_id] using hz.isOperadFibration)
    (IsPullback.of_id_fst (f := activeEdge N)) (IsPullback.of_id_fst (f := inputIncl N))
    (IsPullback.of_id_fst (f := SSet.const (nerveVertex (sourceObj N)))) (δ_one_activeEdge N)
    (by simp) hs rfl (inputIncl_comp_corollaProj N) rfl
    (by rw [← inputIncl_comp_corollaProj, reassoc_of% hs, reassoc_of% δ_one_activeEdge])
  obtain ⟨v, hv⟩ := trivialKanFibrations_surjective_app ht (op ⦋0⦌)
    (SSet.yonedaEquiv (pullback.lift vφ vF (sectionSpace_hom_ext_of_sectionAt (by
      refine (sectionAt_restrictTo _ _ vφ _).trans (Eq.trans ?_
        (sectionAt_restrictTo _ _ (vF ≫ Subcomplex.ι _) _).symm)
      rw [hvφ, hvF, h]))))
  have hv := congrArg SSet.yonedaEquiv.symm hv
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at hv
  have h₁ := hv =≫ pullback.fst _ _
  have h₂ := hv =≫ pullback.snd _ _
  rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at h₁
  rw [Category.assoc, pullback.lift_snd, pullback.lift_snd] at h₂
  have h₂ := h₂ =≫ Subcomplex.ι _
  rw [Category.assoc, hl₀] at h₂
  refine ⟨sectionAt (SSet.yonedaEquiv.symm v ≫ Subcomplex.ι _) (stdSimplex.obj₀Equiv.symm 0),
    ?_, ?_, ?_⟩
  · simpa only [Category.comp_id] using isOperadMap_sectionAt (SSet.yonedaEquiv.symm v) _
  · rw [← sectionAt_restrictTo (q := z) (activeEdge N) rfl, Category.assoc, h₁, hvφ]
  · rw [← sectionAt_restrictTo (q := z) (inputIncl N) (inputIncl_comp_corollaProj N),
      Category.assoc, h₂, hvF]

end HigherAlgebra.Operad.Corolla
