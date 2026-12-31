module

public import HASpec.Ch03.S02.S01.I001
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.MappingSpaceOver
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Operad.Examples
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

open CategoryTheory HigherAlgebra MonoidalCategory Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianEdge edgeSource edgeTarget nerveEdge)
open HigherToposTheory.SliceClassification (exists_homotopy_comp homEdge homEdge_naturality
  homEdge_yoneda)
open HigherToposTheory.RelativeHomotopyBoundary
  (areHomotopic_of_comp_isIso_left areHomotopic_of_comp_isIso_right)
open HigherAlgebra.Quasicategory (EdgeOver exists_edgeOver exists_compStruct
  isCocartesianEdge_iff_of_compStruct nonempty_invStruct_of_isCocartesianEdge
  isCocartesianEdge_of_isIso_homMk nonempty_compStruct_iff)
open HigherAlgebra.Operad (IsInertEdge symm_edge_comp_eq_nerveEdge_iff)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HABook

local notation "edgeMap" => fun e ↦ SSet.yonedaEquiv.symm (SSet.Edge.edge e)

/-- The identity inert test at the actual target is the right degeneracy of the given edge. -/
private theorem unary_degenerate_inert_test {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (hf : s.app (op ⦋0⦌) (edgeTarget f) = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ σ = f ∧ stdSimplex.δ 1 ≫ σ = f ∧
      (∃ (M N : FinitePointed.{u}) (g : M ⟶ N), (stdSimplex.δ 0 ≫ σ) ≫ s = nerveEdge g ∧
        ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), g.toFun x = some i) ∧
      IsCocartesianEdge s (stdSimplex.δ 0 ≫ σ) ∧
      s.app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 0 ≫ σ)) =
        ComposableArrows.mk₀ (FinitePointed.obj 1) := by
  let σ := stdSimplex.σ (1 : Fin 2) ≫ f
  have hface : stdSimplex.δ 0 ≫ σ = SSet.const (edgeTarget f) := by
    rw [show stdSimplex.δ 0 ≫ σ = (stdSimplex.δ 0 ≫ stdSimplex.σ 1) ≫ f by
        rw [Category.assoc],
      show stdSimplex.δ 0 ≫ stdSimplex.σ 1 =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) by decide,
      SSet.const_comp]
  have hconst : SSet.const (X := Δ[1]) (edgeTarget f) ≫ s =
      nerveEdge (𝟙 (FinitePointed.obj.{u} 1)) := by
    rw [SSet.const_comp, hf]
    exact (SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq _).symm).symm
  have : InnerFibration s :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 inferInstance
  refine ⟨σ, ?_, ?_, ⟨_, _, 𝟙 (FinitePointed.obj 1), hface ▸ hconst, ?_⟩, ?_, ?_⟩
  · change (stdSimplex.δ 2 ≫ stdSimplex.σ 1) ≫ f = f
    rw [show stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) by decide, Category.id_comp]
  · change (stdSimplex.δ 1 ≫ stdSimplex.σ 1) ≫ f = f
    rw [show stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) by decide, Category.id_comp]
  · intro i
    exact ⟨some i, rfl, fun _ hx ↦ hx⟩
  · rw [hface, HigherToposTheory.isCocartesianEdge_iff_shared]
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_const s _
  · rw [hface]
    have ht : edgeTarget (SSet.const (X := Δ[1]) (edgeTarget f)) = edgeTarget f := by
      simp [edgeTarget, SSet.const_app, SimplexCategory.const_eq_id]
    rwa [ht]

private noncomputable def typedEdge {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Edge (edgeSource f) (edgeTarget f) :=
  (HigherAlgebra.Quasicategories.exists_edge_eq f).choose

private theorem typedEdge_map {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv.symm (typedEdge f).edge = f :=
  (HigherAlgebra.Quasicategories.exists_edge_eq f).choose_spec

private abbrev triangleVertex {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3) :
    C _⦋0⦌ := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private def triangleEdge {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3) :
    Edge (triangleVertex σ (i.succAbove 0)) (triangleVertex σ (i.succAbove 1)) := by
  have h (j : Fin 2) :
      C.δ j (C.δ i (SSet.yonedaEquiv σ)) = triangleVertex σ (i.succAbove j.rev) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    change σ.app _ _ = _
    congr 1
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨_, h 1, h 0⟩

private theorem triangleEdge_map {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3) :
    SSet.yonedaEquiv.symm (triangleEdge σ i).edge = stdSimplex.δ i ≫ σ := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
  rfl

private def triangleComp {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    Edge.CompStruct (triangleEdge σ 2) (triangleEdge σ 0) (triangleEdge σ 1) :=
  ⟨SSet.yonedaEquiv σ, rfl, rfl, rfl⟩

private theorem typedEdge_eq_triangleEdge {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (i : Fin 3) :
    (typedEdge (stdSimplex.δ i ≫ σ)).edge = (triangleEdge σ i).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [typedEdge_map, triangleEdge_map]

private theorem arrow_equivalence_components {C : SSet.{u}} [C.Quasicategory]
    {f g : (Δ[1] : SSet.{u}) ⟶ C} (h : AreHomotopic f g) :
    ∃ (a : Edge (edgeSource f) (edgeSource g)) (b : Edge (edgeTarget f) (edgeTarget g)),
      IsIso (homMk a) ∧ IsIso (homMk b) ∧
      homMk (typedEdge f) ≫ homMk b = homMk a ≫ homMk (typedEdge g) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  let v₀ := (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
  let v₁ := (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)
  refine ⟨homEdge H v₀, homEdge H v₁, hH v₀, hH v₁, ?_⟩
  let e := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.intervalEdge.{u}
  have he (k : (Δ[1] : SSet.{u}) ⟶ C) : e.map k = typedEdge k := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [typedEdge_map, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    simp [e, LeanFormalizations.Quasicategories.ArrowHomotopyComparison.intervalEdge]
  simpa only [he] using homEdge_naturality H e

private abbrev baseObject {C : SSet.{u}} (s : C ⟶ FinitePointed.nerve.{u}) (x : C _⦋0⦌) :
    FinitePointed.{u} :=
  (s.app (op ⦋0⦌) x).obj 0

private theorem baseObject_eq_mk₀ {C : SSet.{u}} (s : C ⟶ FinitePointed.nerve.{u})
    (x : C _⦋0⦌) : s.app (op ⦋0⦌) x = ComposableArrows.mk₀ (baseObject s x) :=
  ComposableArrows.ext₀ rfl

private theorem exists_iso_over {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) {x y : C _⦋0⦌}
    (e : Edge x y) (he : IsIso (homMk e)) {M N : FinitePointed.{u}}
    (hx : s.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : s.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ i : M ≅ N, EdgeOver s e i.hom := by
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).1 he
  obtain ⟨a, ha⟩ := exists_edgeOver (p := s) e hx hy
  obtain ⟨b, hb⟩ := exists_edgeOver (p := s) I.inv hy hx
  exact ⟨⟨a, b, (ha.comp I.homInvId hb).unique (EdgeOver.id hx),
    (hb.comp I.invHomId ha).unique (EdgeOver.id hy)⟩, ha⟩

private theorem baseObject_eq_of_iso {M N : FinitePointed.{u}} (i : M ≅ N) : M = N := by
  let equiv : Option (ULift.{u} (Fin M.arity)) ≃ Option (ULift.{u} (Fin N.arity)) :=
    ⟨i.hom.toFun, i.inv.toFun,
      fun x ↦ congrArg (fun f : M ⟶ M ↦ f.toFun x) i.hom_inv_id,
      fun y ↦ congrArg (fun f : N ⟶ N ↦ f.toFun y) i.inv_hom_id⟩
  have h := Fintype.card_congr equiv
  have hArity : M.arity = N.arity := by simpa using h
  cases M
  cases N
  exact congrArg FinitePointed.obj hArity

private theorem over_of_equivalent_vertex {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) {x y : C _⦋0⦌} {M : FinitePointed.{u}}
    (e : Edge x y) (he : IsIso (homMk e)) (hx : s.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    s.app (op ⦋0⦌) y = ComposableArrows.mk₀ M := by
  obtain ⟨i, -⟩ := exists_iso_over s e he (baseObject_eq_mk₀ s x) (baseObject_eq_mk₀ s y)
  exact (baseObject_eq_mk₀ s y).trans
    ((congrArg ComposableArrows.mk₀ (baseObject_eq_of_iso i).symm).trans
      ((baseObject_eq_mk₀ s x).symm.trans hx))

/-- Transport the inert short edge of a triangle along the target component of the given
equivalence. The long edges then differ by the source component of that same equivalence. -/
private theorem transport_inert_triangle {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) {f : (Δ[1] : SSet.{u}) ⟶ C} (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h : AreHomotopic f (stdSimplex.δ 2 ≫ σ)) (hk : IsInertEdge s (stdSimplex.δ 0 ≫ σ)) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ 2 ≫ τ = f ∧
      IsInertEdge s (stdSimplex.δ 0 ≫ τ) ∧
      edgeTarget (stdSimplex.δ 0 ≫ τ) = edgeTarget (stdSimplex.δ 0 ≫ σ) ∧
      AreHomotopic (stdSimplex.δ 1 ≫ τ) (stdSimplex.δ 1 ≫ σ) := by
  have : InnerFibration s :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 inferInstance
  obtain ⟨a, b, ha, hb, hn⟩ := arrow_equivalence_components h
  change Edge (edgeSource f) (triangleVertex σ 0) at a
  change Edge (edgeTarget f) (triangleVertex σ 1) at b
  let e₀₁ : Edge (triangleVertex σ 0) (triangleVertex σ 1) := triangleEdge σ 2
  let e₁₂ : Edge (triangleVertex σ 1) (triangleVertex σ 2) := triangleEdge σ 0
  let e₀₂ : Edge (triangleVertex σ 0) (triangleVertex σ 2) := triangleEdge σ 1
  let tσ : Edge.CompStruct e₀₁ e₁₂ e₀₂ := triangleComp σ
  let f₂ : Edge (triangleVertex σ 0) (triangleVertex σ 1) := typedEdge (stdSimplex.δ 2 ≫ σ)
  have h₂ : f₂ = e₀₁ :=
    Edge.ext (typedEdge_eq_triangleEdge σ 2)
  change homMk (typedEdge f) ≫ homMk b = homMk a ≫ homMk f₂ at hn
  have hComm := hn.trans (congrArg (fun d : Edge (triangleVertex σ 0) (triangleVertex σ 1) ↦
    homMk a ≫ homMk d) h₂)
  obtain ⟨k, ⟨tk⟩⟩ := exists_compStruct b e₁₂
  obtain ⟨g, ⟨tg⟩⟩ := exists_compStruct a e₀₂
  obtain ⟨t⟩ := nonempty_compStruct_iff.2 (show homMk (typedEdge f) ≫ homMk k = homMk g by
    calc
      _ = homMk (typedEdge f) ≫ (homMk b ≫ homMk e₁₂) :=
        congrArg (homMk (typedEdge f) ≫ ·) (homMk_comp_homMk tk).symm
      _ = (homMk (typedEdge f) ≫ homMk b) ≫ homMk e₁₂ :=
        (Category.assoc _ _ _).symm
      _ = (homMk a ≫ homMk e₀₁) ≫ homMk e₁₂ :=
        congrArg (· ≫ homMk e₁₂) hComm
      _ = homMk a ≫ (homMk e₀₁ ≫ homMk e₁₂) :=
        Category.assoc _ _ _
      _ = homMk a ≫ homMk e₀₂ :=
        congrArg (homMk a ≫ ·) (homMk_comp_homMk tσ)
      _ = _ := homMk_comp_homMk tg)
  have hk' : IsInertEdge s (edgeMap k) := by
    obtain ⟨⟨M, N, v, hv, hinert⟩, hc⟩ := hk
    rw [← triangleEdge_map] at hv hc
    have hv' := (symm_edge_comp_eq_nerveEdge_iff (triangleEdge σ 0) v).1 hv
    obtain ⟨i, hi⟩ := exists_iso_over s b hb (baseObject_eq_mk₀ s (edgeTarget f)) hv'.source
    have : IsIso (homMk b) := hb
    have hvk := hi.comp tk hv'
    have hiInert := FinitePointed.isInert_of_isIso i.hom
    exact ⟨⟨_, _, i.hom ≫ v, (symm_edge_comp_eq_nerveEdge_iff k _).2 hvk,
      FinitePointed.inert.comp_mem _ _ hiInert hinert⟩,
      (isCocartesianEdge_iff_of_compStruct tk (isCocartesianEdge_of_isIso_homMk s b)).1 hc⟩
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, typedEdge_map]
  · rwa [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, ← triangleEdge_map]
    exact (HigherAlgebra.Quasicategories.edge_app_one k).trans
      (HigherAlgebra.Quasicategories.edge_app_one (triangleEdge σ 0)).symm
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, ← triangleEdge_map]
    exact areHomotopic_of_comp_isIso_left tg ha

private theorem inert_endomorphism_eq_id {M : FinitePointed.{u}}
    [Subsingleton (ULift.{u} (Fin M.arity))] {v : M ⟶ M} (hv : FinitePointed.IsInert v) :
    v = 𝟙 M := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact v.map_point
  | some i =>
    obtain ⟨x, hx, -⟩ := hv i
    cases x with
    | none => exact False.elim ((Option.some_ne_none i) (hx.symm.trans v.map_point))
    | some j =>
      change v.toFun (some i) = some i
      simpa only [Subsingleton.elim j i] using hx

/-- If both ends of the inert edge are unary, composition with it changes the tested edge
by an equivalence at its target. -/
private theorem areHomotopic_of_unary_inert_triangle {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : s.app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 2 ≫ σ)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1))
    (hk : IsInertEdge s (stdSimplex.δ 0 ≫ σ))
    (ht : s.app (op ⦋0⦌) (edgeTarget (stdSimplex.δ 0 ≫ σ)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    AreHomotopic (stdSimplex.δ 2 ≫ σ) (stdSimplex.δ 1 ≫ σ) := by
  have : InnerFibration s :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 inferInstance
  obtain ⟨⟨M, N, v, hv, hi⟩, hc⟩ := hk
  rw [← triangleEdge_map] at hv hc
  have hOver := (symm_edge_comp_eq_nerveEdge_iff (triangleEdge σ 0) v).1 hv
  change s.app (op ⦋0⦌) (triangleVertex σ 1) = _ at hf
  change s.app (op ⦋0⦌) (triangleVertex σ 2) = _ at ht
  have hM := congrArg (fun q : FinitePointed.nerve.{u} _⦋0⦌ ↦ q.obj 0) (hOver.source.symm.trans hf)
  have hN := congrArg (fun q : FinitePointed.nerve.{u} _⦋0⦌ ↦ q.obj 0) (hOver.target.symm.trans ht)
  change M = FinitePointed.obj 1 at hM
  change N = FinitePointed.obj 1 at hN
  subst M N
  obtain rfl : v = 𝟙 (FinitePointed.obj 1) := inert_endomorphism_eq_id hi
  have hId : ((triangleEdge σ 0).map s).edge =
      (Edge.id (s.app (op ⦋0⦌) (triangleVertex σ 1))).edge := by
    rw [Edge.map_edge, Edge.id_edge, hf]
    exact hOver.trans (nerve.σ₀_mk₀_eq _).symm
  have hInv := nonempty_invStruct_of_isCocartesianEdge (p := s) (triangleEdge σ 0) hc
    ⟨(Edge.InvStruct.invStructId _).ofEq hId.symm⟩
  have hIso := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2 hInv
  rw [← triangleEdge_map σ 2, ← triangleEdge_map σ 1]
  exact areHomotopic_of_comp_isIso_right (triangleComp σ) hIso

/-- An endpoint equivalence over the identity preserves the actual projection map and the
coCartesian condition when appended to a concatenation square. -/
private theorem postcompose_projection_square {C : SSet.{u}} [C.Quasicategory]
    (s : C ⟶ FinitePointed.nerve.{u}) {g k f : (Δ[1] : SSet.{u}) ⟶ C}
    (P : SSet.Homotopy g k) (Q : SSet.Homotopy k f)
    (M N : Fin 2 → FinitePointed.{u}) (v : ∀ j, M j ⟶ N j)
    (hP : ∀ j : Fin 2, EdgeOver s (homEdge P (stdSimplex.obj₀Equiv.symm j)) (v j) ∧
      IsCocartesianEdge s (edgeMap (homEdge P (stdSimplex.obj₀Equiv.symm j))))
    (hQ : ∀ j : Fin 2, EdgeOver s (homEdge Q (stdSimplex.obj₀Equiv.symm j)) (𝟙 (N j)) ∧
      IsIso (homMk (homEdge Q (stdSimplex.obj₀Equiv.symm j)))) :
    ∃ R : SSet.Homotopy g f,
      ∀ j : Fin 2, EdgeOver s (homEdge R (stdSimplex.obj₀Equiv.symm j)) (v j) ∧
        IsCocartesianEdge s (edgeMap (homEdge R (stdSimplex.obj₀Equiv.symm j))) := by
  have : InnerFibration s :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 inferInstance
  obtain ⟨R, hR⟩ := exists_homotopy_comp P Q
  refine ⟨R, fun j ↦ ?_⟩
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 (hR (stdSimplex.obj₀Equiv.symm j))
  have hBase := (hP j).1.comp τ (hQ j).1
  rw [Category.comp_id] at hBase
  have := (hQ j).2
  exact ⟨hBase, (isCocartesianEdge_iff_of_compStruct τ (hP j).2).1
    (isCocartesianEdge_of_isIso_homMk s _)⟩

/-- The two unit tests agree at unary targets and are invariant under equivalence of edges. -/
public theorem operadicUnitObject : HASpec.operadicUnitObject.{u} := by
  unfold HASpec.operadicUnitObject
  intro inert active ρ add pr₁ pr₂ isInfinityOperad inertEdge activeEdge isOperadMap
    isOperadFibration actSub O C instO instC r p s hO hC hp Cact Oact pAct c₁ C₁ iC₁
    isWeakOperadicColimit isConcat isOperadicColimit overZero overOne exhibitsXUnit exhibitsUnitObject
  have transportX {f f' : (Δ[1] : SSet.{u}) ⟶ C} (he : AreHomotopic f f')
      (hF : exhibitsXUnit f) : exhibitsXUnit f' := by
    obtain ⟨hz, ho, hop⟩ := hF
    obtain ⟨a, b, ha, hb, -⟩ := arrow_equivalence_components he
    have hz' : overZero (edgeSource f') := over_of_equivalent_vertex s a ha hz
    have ho' : overOne (edgeTarget f') := over_of_equivalent_vertex s b hb ho
    refine ⟨hz', ho', ?_, ?_⟩
    · obtain ⟨v, hv⟩ := exists_edgeOver (p := s) (typedEdge f') hz' ho'
      exact ⟨_, _, v, typedEdge_map f' ▸ (symm_edge_comp_eq_nerveEdge_iff _ v).2 hv,
        (FinitePointed.active_iff_exists _ _ v).2 ⟨Fin.elim0 ∘ ULift.down, fun i ↦ i.down.elim0⟩⟩
    · intro D g hConcat
      let N := baseObject s D
      have hm₀ : baseObject s (edgeSource f') = baseObject s (edgeSource f) :=
        (congrArg (fun q : FinitePointed.nerve.{u} _⦋0⦌ ↦ q.obj 0) (hz'.trans hz.symm))
      have hm₁ : baseObject s (edgeTarget f') = baseObject s (edgeTarget f) :=
        (congrArg (fun q : FinitePointed.nerve.{u} _⦋0⦌ ↦ q.obj 0) (ho'.trans ho.symm))
      obtain ⟨H₁, H₂, h₀, h₁, hpr₀, hc₀, hpr₁, hc₁, hD₀, hD₁, hdpr₀, hdc₀, hdpr₁, hdc₁⟩ :=
        hConcat
      let P : SSet.Homotopy g f' :=
        { h := H₁
          h₀ := h₀
          h₁ := h₁
          rel := by
            ext d ⟨x, _⟩
            exact x.property.elim }
      have hPH : P.h = H₁ := rfl
      obtain ⟨Q, hQ⟩ := he.symm.exists_homotopy
      let M (j : Fin 2) := baseObject s (f'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
      let v (j : Fin 2) := pr₁ (M j) N
      have hP' (j : Fin 2) :
          EdgeOver s (homEdge P (stdSimplex.obj₀Equiv.symm j)) (v j) ∧
            IsCocartesianEdge s (edgeMap (homEdge P (stdSimplex.obj₀Equiv.symm j))) := by
        constructor
        · apply (symm_edge_comp_eq_nerveEdge_iff _ _).1
          rw [homEdge_yoneda P, hPH]
          fin_cases j
          · exact hpr₀
          · exact hpr₁
        · change IsCocartesianEdge s (SSet.yonedaEquiv.symm (homEdge P _).edge)
          rw [homEdge_yoneda P, hPH]
          fin_cases j
          · exact hc₀
          · exact hc₁
      have baseEval (j : Fin 2) :
          s.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) =
            ComposableArrows.mk₀ (M j) := by
        fin_cases j
        · exact (baseObject_eq_mk₀ s (edgeSource f)).trans (congrArg _ hm₀.symm)
        · exact (baseObject_eq_mk₀ s (edgeTarget f)).trans (congrArg _ hm₁.symm)
      have hQ' (j : Fin 2) :
          EdgeOver s (homEdge Q (stdSimplex.obj₀Equiv.symm j)) (𝟙 (M j)) ∧
            IsIso (homMk (homEdge Q (stdSimplex.obj₀Equiv.symm j))) := by
        have hIso := hQ (stdSimplex.obj₀Equiv.symm j)
        obtain ⟨i, hi⟩ := exists_iso_over s _ hIso (baseObject_eq_mk₀ s _) (baseEval j)
        have hId : i.hom = 𝟙 (M j) := by
          have h0 : M 0 = FinitePointed.obj 0 :=
            congrArg (fun q : FinitePointed.nerve.{u} _⦋0⦌ ↦ q.obj 0) hz'
          have h1 : M 1 = FinitePointed.obj 1 :=
            congrArg (fun q : FinitePointed.nerve.{u} _⦋0⦌ ↦ q.obj 0) ho'
          have hSub : Subsingleton (ULift.{u} (Fin (M j).arity)) := by
            fin_cases j
            · change Subsingleton (ULift.{u} (Fin (M 0).arity))
              rw [h0]
              infer_instance
            · change Subsingleton (ULift.{u} (Fin (M 1).arity))
              rw [h1]
              infer_instance
          exact inert_endomorphism_eq_id (FinitePointed.isInert_of_isIso i.hom)
        exact ⟨hId ▸ hi, hIso⟩
      obtain ⟨R, hR⟩ := postcompose_projection_square s P Q (fun j ↦ add (M j) N) M v hP' hQ'
      have hR₁ (j : Fin 2) :
          (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm j))
            (𝟙 (Δ[1] : SSet.{u})) ≫ R.h) ≫ s = nerveEdge (v j) ∧
          IsCocartesianEdge s (CartesianMonoidalCategory.lift
            (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u})) ≫ R.h) := by
        have hEdge := (symm_edge_comp_eq_nerveEdge_iff _ _).2 (hR j).1
        have hCart := (hR j).2
        change IsCocartesianEdge s
          (SSet.yonedaEquiv.symm (homEdge R (stdSimplex.obj₀Equiv.symm j)).edge) at hCart
        rw [homEdge_yoneda R] at hEdge hCart
        exact ⟨hEdge, hCart⟩
      -- The second projection stays fixed. In particular the very same active edge and unary
      -- pullback comparison used for f are used for f'.
      apply hop.2 D g
      refine ⟨R.h, H₂, R.h₀, R.h₁, ?_, (hR₁ 0).2, ?_, (hR₁ 1).2, hD₀, hD₁,
        ?_, hdc₀, ?_, hdc₁⟩
      · exact (hR₁ 0).1.trans (congrArg (fun A ↦ nerveEdge (pr₁ A N)) hm₀)
      · exact (hR₁ 1).1.trans (congrArg (fun A ↦ nerveEdge (pr₁ A N)) hm₁)
      · exact hdpr₀.trans (congrArg (fun A ↦ nerveEdge (pr₂ A N)) hm₀)
      · exact hdpr₁.trans (congrArg (fun A ↦ nerveEdge (pr₂ A N)) hm₁)
  have transportUnit {f f' : (Δ[1] : SSet.{u}) ⟶ C} (he : AreHomotopic f f')
      (hF : exhibitsUnitObject f) : exhibitsUnitObject f' := by
    obtain ⟨a, -, ha, -, -⟩ := arrow_equivalence_components he
    refine ⟨over_of_equivalent_vertex s a ha hF.1, ?_⟩
    intro σ hσ hk ht
    obtain ⟨τ, hτ, hk', hTarget, hLong⟩ := transport_inert_triangle s σ (hσ.symm ▸ he) hk
    exact transportX hLong (hF.2 τ hτ hk' (hTarget.symm ▸ ht))
  constructor
  · intro f hf
    constructor
    · intro hF
      obtain ⟨σ, h₂, h₁, hbase, hcart, htarget⟩ := unary_degenerate_inert_test s f hf
      exact h₁ ▸ hF.2 σ h₂ ⟨hbase, hcart⟩ htarget
    · intro hF
      refine ⟨hF.1, ?_⟩
      intro σ hσ hk ht
      have hLong := areHomotopic_of_unary_inert_triangle s σ (hσ.symm ▸ hf) hk ht
      exact transportX hLong (hσ.symm ▸ hF)
  · intro f f' he
    exact ⟨⟨transportX he, transportX he.symm⟩, ⟨transportUnit he, transportUnit he.symm⟩⟩

end HABook
