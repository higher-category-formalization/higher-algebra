module

public import HigherAlgebra.Pointed.ZeroSquares
import HigherAlgebra.Quasicategories.ConstantArrows
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Loops of zero squares under functors and maps

A functor that preserves zero objects acts on zero squares and on their loop classes. This action is
a homomorphism of groups.

We apply this to the two evaluation functors from arrows to objects. An arrow `h` from `Y` to `Y'`
gives a homomorphism from the loop classes of zero squares from `X` to `Y` to the loop classes of
zero squares from `X` to `Y'`. It sends the class of `q` to the class of `q'` if there is a map from
`q` to `q'` which is the identity at 00 and `h` at 11. There is a dual statement for maps to `X`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits (HasSquareMap)
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberMap
  HasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.CoefficientSheafIntersection (functorSwapIso functorSwapIso_hom_evalAtVertex
  functorSwapIso_inv_evalAtVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

open nullTriangles

variable {C D : SSet.{u}} {X Y : C _⦋0⦌}
variable {q q' : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}

variable [C.Quasicategory]

private abbrev SquareShape : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]

/-- A diagram all of whose values are zero objects is a zero object. -/
private theorem isZero_of_evalAtVertex {K : SSet.{u}} (k : K _⦋0⦌) {a : ((ihom K).obj C) _⦋0⦌}
    (h : ∀ v : K _⦋0⦌, IsZero C ((evalAtVertex v C).app _ a)) : IsZero ((ihom K).obj C) a := by
  have := quasicategory_ihom K C
  exact isZero_of_isFinal (Stable.isZero_functionSpaceVertexEquiv_const K (h k))
    (SliceClassification.isFinal_functor_of_pointwise fun v => (h v).2)

/-- The values of a zero object among diagrams are zero objects. -/
private theorem isZero_evalAtVertex {K : SSet.{u}} (k : K _⦋0⦌) {z : C _⦋0⦌} (hz : IsZero C z)
    {a : ((ihom K).obj C) _⦋0⦌} (ha : IsZero ((ihom K).obj C) a) :
    IsZero C ((evalAtVertex k C).app _ a) := by
  have := quasicategory_ihom K C
  have hc := Stable.isZero_functionSpaceVertexEquiv_const K hz
  refine isZero_of_nonempty_iso (x := (evalAtVertex k C).app _
    (SSet.functionSpaceVertexEquiv K C (SSet.const z))) ?_
    ((nonempty_iso_of_isZero hc ha).map (SSet.mapHomotopyCategory (evalAtVertex k C)).mapIso)
  rw [evalAtVertex_app_functionSpaceVertexEquiv]
  exact (SSet.yonedaEquiv_const z).symm ▸ hz

private theorem exists_monoidHom_of_arrow {i j : (Δ[1] : SSet.{u}) _⦋0⦌}
    {a b : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {X Y X' Y' : C _⦋0⦌}
    (hX : (evalAtVertex i C).app _ a = X) (hY : (evalAtVertex i C).app _ b = Y)
    (hX' : (evalAtVertex j C).app _ a = X') (hY' : (evalAtVertex j C).app _ b = Y')
    (h : HasSimplicialHomotopyInverse (cylinderMappingFiberMap (evalAtVertex i C) a b))
    (t : (nullTriangles X Y) _⦋0⦌) (t' : (nullTriangles X' Y') _⦋0⦌) :
    ∃ κ : Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) →*
        Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t')),
      (∀ {Q q q'} (_ : IsZeroSquare a b Q)
        (_ : ((ihom SquareShape).map (evalAtVertex i C)).app _ Q = q)
        (_ : ((ihom SquareShape).map (evalAtVertex j C)).app _ Q = q')
        (h : IsZeroSquare X Y q) (h' : IsZeroSquare X' Y' q'), κ (loop t h) = loop t' h') ∧
      ∀ {q} (_ : IsZeroSquare X Y q), ∃ Q, IsZeroSquare a b Q ∧
        HasSquareMap q (((ihom SquareShape).map (evalAtVertex i C)).app _ Q)
          (𝟙 (SSet.HomotopyCategory.mk X)) (𝟙 (SSet.HomotopyCategory.mk Y)) ∧
        HasSquareMap (((ihom SquareShape).map (evalAtVertex i C)).app _ Q) q
          (𝟙 (SSet.HomotopyCategory.mk X)) (𝟙 (SSet.HomotopyCategory.mk Y)) := by
  subst hX hY hX' hY'
  have := quasicategory_ihom (Δ[1] : SSet.{u}) C
  have hz := isZero_middle t
  have hF (k : (Δ[1] : SSet.{u}) _⦋0⦌) := fun a => isZero_evalAtVertex (a := a) k hz
  obtain ⟨s⟩ := nullTriangles.nonempty (Stable.isZero_functionSpaceVertexEquiv_const Δ[1] hz) a b
  obtain ⟨κ₁, h₁, hκ⟩ := exists_monoidHom_loop (evalAtVertex i C) (hF i) s t
  obtain ⟨κ₂, h₂, -⟩ := exists_monoidHom_loop (evalAtVertex j C) (hF j) s t'
  let e := MulEquiv.ofBijective κ₁ (hκ h)
  refine ⟨κ₂.comp e.symm.toMonoidHom, ?_, fun {q} hq => ?_⟩
  · rintro Q _ _ hQ rfl rfl hq hq'
    exact (congrArg κ₂ ((MulEquiv.symm_apply_eq e).2 (h₁ hQ).symm)).trans (h₂ hQ)
  · obtain ⟨g, hg⟩ := e.surjective (loop t hq)
    obtain ⟨Q, hQ, rfl⟩ := exists_loop_eq s g
    have h := hg.symm.trans (h₁ hQ)
    exact ⟨Q, hQ, (loop_eq_loop_iff t hq _).1 h, (loop_eq_loop_iff t _ hq).1 h.symm⟩

/-- An edge as a vertex of the simplicial set of arrows. -/
private noncomputable abbrev arrow {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
  SSet.functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm e.edge)

omit [C.Quasicategory] in
private theorem evalAtVertex_arrow {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C).app _ (arrow e) = x ∧
      (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app _ (arrow e) = y := by
  rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv]
  exact ⟨edge_app_zero e, edge_app_one e⟩

private theorem isZero_arrow {x y : C _⦋0⦌} (e : SSet.Edge x y) (hx : IsZero C x)
    (hy : IsZero C y) : IsZero ((ihom (Δ[1] : SSet.{u})).obj C) (arrow e) := by
  refine isZero_of_evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) fun v => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact (evalAtVertex_arrow e).1.symm ▸ hx
  · exact (evalAtVertex_arrow e).2.symm ▸ hy

omit [C.Quasicategory] in
private theorem arrow_id (x : C _⦋0⦌) :
    arrow (.id x) = SSet.functionSpaceVertexEquiv _ C (SSet.const x) := by
  rw [arrow, yonedaEquiv_symm_id_edge]

variable (C) in
omit [C.Quasicategory] in
/-- Families of squares over `Δ[1]` are squares of arrows. -/
private theorem exists_swap : ∃ E : ((Δ[1] : SSet.{u}) ⟶ (ihom SquareShape).obj C) ≃
    ((ihom SquareShape).obj ((ihom (Δ[1] : SSet.{u})).obj C)) _⦋0⦌,
      (∀ m v, (evalAtVertex v _).app _ (E m) =
        SSet.functionSpaceVertexEquiv _ C (m ≫ evalAtVertex v C)) ∧
      ∀ m k, ((ihom SquareShape).map (evalAtVertex k C)).app _ (E m) = m.app _ k := by
  let e := functorSwapIso Δ[1] SquareShape C
  refine ⟨(SSet.functionSpaceVertexEquiv _ _).trans
    (((evaluation _ _).obj (op ⦋0⦌)).mapIso e).toEquiv, fun m v => ?_, fun m k => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (functorSwapIso_hom_evalAtVertex Δ[1] SquareShape C v) (op ⦋0⦌)) _).trans ?_
    exact SSet.functionSpaceVertexEquiv_post _ _
  · have h : e.hom ≫ (ihom SquareShape).map (evalAtVertex k C) =
        evalAtVertex k ((ihom SquareShape).obj C) := by
      rw [← functorSwapIso_inv_evalAtVertex, Iso.hom_inv_id_assoc]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans ?_
    exact evalAtVertex_app_functionSpaceVertexEquiv _ _

/-- A map of zero squares is a zero square of arrows. -/
private theorem exists_square_of_edge {X Y X' Y' : C _⦋0⦌} {a : SSet.Edge X X'} {b : SSet.Edge Y Y'}
    (hq : IsZeroSquare X Y q) (hq' : IsZeroSquare X' Y' q') (e : SSet.Edge q q')
    (h₀ : (e.map (evalAtVertex (squareShapeVertex 0 0) C)).edge = a.edge)
    (h₁ : (e.map (evalAtVertex (squareShapeVertex 1 1) C)).edge = b.edge) :
    ∃ Q, IsZeroSquare (arrow a) (arrow b) Q ∧
      ((ihom SquareShape).map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C)).app _ Q = q ∧
      ((ihom SquareShape).map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C)).app _ Q =
        q' := by
  obtain ⟨E, h, h'⟩ := exists_swap C
  have w (v) : (evalAtVertex v _).app _ (E (SSet.yonedaEquiv.symm e.edge)) =
      arrow (e.map (evalAtVertex v C)) := by
    rw [h, SSet.yonedaEquiv_symm_comp]
    rfl
  refine ⟨E (SSet.yonedaEquiv.symm e.edge), ⟨?_, ?_, ?_, ?_⟩, (h' _ _).trans (edge_app_zero e),
    (h' _ _).trans (edge_app_one e)⟩
  · rw [w, arrow, h₀]
  · rw [w, arrow, h₁]
  · rw [w]
    exact isZero_arrow _ hq.one_zero hq'.one_zero
  · rw [w]
    exact isZero_arrow _ hq.zero_one hq'.zero_one

omit [C.Quasicategory] in
/-- A zero square of arrows is a map of squares. -/
private theorem hasSquareMap_of_square {X Y X' Y' : C _⦋0⦌} {a : SSet.Edge X X'}
    {b : SSet.Edge Y Y'}
    {Q : ((ihom SquareShape).obj ((ihom (Δ[1] : SSet.{u})).obj C)) _⦋0⦌}
    (hQ : IsZeroSquare (arrow a) (arrow b) Q) : HasSquareMap
      (((ihom SquareShape).map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C)).app _ Q)
      (((ihom SquareShape).map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C)).app _ Q)
      (SSet.HomotopyCategory.homMk a) (SSet.HomotopyCategory.homMk b) := by
  obtain ⟨E, h, h'⟩ := exists_swap C
  obtain ⟨m, rfl⟩ := E.surjective Q
  obtain ⟨e, he⟩ := exists_edge_eq m
  rw [h', h']
  have w (v) {x y : C _⦋0⦌} (c : SSet.Edge x y) (hc : (evalAtVertex v _).app _ (E m) = arrow c) :
      (e.map (evalAtVertex v C)).edge = c.edge := by
    rw [h, ← he, SSet.yonedaEquiv_symm_comp] at hc
    exact SSet.yonedaEquiv.symm.injective ((SSet.functionSpaceVertexEquiv _ C).injective hc)
  exact ⟨e, a, b, w _ _ hQ.zero_zero, w _ _ hQ.one_one, rfl, rfl⟩

/-- A morphism `ψ` from `Y` to `Y'` gives a homomorphism from the loop classes of zero squares from
`X` to `Y` to those of zero squares from `X` to `Y'`. It is given by the maps of squares with the
values `𝟙` at 00 and `ψ` at 11. Every zero square from `X` to `Y` is the source of such a map. -/
theorem exists_monoidHom_loop_target {Y' : C _⦋0⦌}
    (ψ : SSet.HomotopyCategory.mk Y ⟶ SSet.HomotopyCategory.mk Y')
    (t : (nullTriangles X Y) _⦋0⦌) (t' : (nullTriangles X Y') _⦋0⦌) :
    ∃ κ : Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) →*
        Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t')),
      (∀ {q q'} (h : IsZeroSquare X Y q) (h' : IsZeroSquare X Y' q'),
        HasSquareMap q q' (𝟙 (SSet.HomotopyCategory.mk X)) ψ → κ (loop t h) = loop t' h') ∧
      ∀ {q}, IsZeroSquare X Y q → ∃ q', IsZeroSquare X Y' q' ∧
        HasSquareMap q q' (𝟙 (SSet.HomotopyCategory.mk X)) ψ := by
  obtain ⟨b, rfl⟩ : ∃ b : SSet.Edge Y Y', SSet.HomotopyCategory.homMk b = ψ :=
    exists_edge_of_homotopyCategory_hom ψ
  have hi := hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_zero X (arrow b)
  rw [← arrow_id] at hi
  obtain ⟨κ, h₁, h₂⟩ := exists_monoidHom_of_arrow (evalAtVertex_arrow _).1 (evalAtVertex_arrow _).1
    (evalAtVertex_arrow (.id X)).2 (evalAtVertex_arrow b).2 hi t t'
  refine ⟨κ, fun {q q'} h h' H => ?_, fun {q} h => ?_⟩
  · obtain ⟨e, he₀, he₁⟩ := H.exists_edge (.id X) (SSet.HomotopyCategory.homMk_id _) b rfl
    obtain ⟨Q, hQ, hq, hq'⟩ := exists_square_of_edge h h' e he₀ he₁
    exact h₁ hQ hq hq' h h'
  · obtain ⟨Q, hQ, H, -⟩ := h₂ h
    have hz := isZero_middle t
    have hq := hQ.map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C)
      fun _ => isZero_evalAtVertex _ hz
    rw [(evalAtVertex_arrow (.id X)).2, (evalAtVertex_arrow b).2] at hq
    refine ⟨_, hq, ?_⟩
    have := H.comp (hasSquareMap_of_square hQ)
    rwa [Category.id_comp, SSet.HomotopyCategory.homMk_id, Category.id_comp] at this

/-- A morphism `φ` from `X'` to `X` gives a homomorphism from the loop classes of zero squares from
`X` to `Y` to those of zero squares from `X'` to `Y`. It is given by the maps of squares with the
values `φ` at 00 and `𝟙` at 11. Every zero square from `X` to `Y` is the target of such a map. -/
theorem exists_monoidHom_loop_source {X' : C _⦋0⦌}
    (φ : SSet.HomotopyCategory.mk X' ⟶ SSet.HomotopyCategory.mk X)
    (t : (nullTriangles X Y) _⦋0⦌) (t' : (nullTriangles X' Y) _⦋0⦌) :
    ∃ κ : Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t)) →*
        Aut (SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t')),
      (∀ {q q'} (h : IsZeroSquare X Y q) (h' : IsZeroSquare X' Y q'),
        HasSquareMap q' q φ (𝟙 (SSet.HomotopyCategory.mk Y)) → κ (loop t h) = loop t' h') ∧
      ∀ {q}, IsZeroSquare X Y q → ∃ q', IsZeroSquare X' Y q' ∧
        HasSquareMap q' q φ (𝟙 (SSet.HomotopyCategory.mk Y)) := by
  obtain ⟨a, rfl⟩ : ∃ a : SSet.Edge X' X, SSet.HomotopyCategory.homMk a = φ :=
    exists_edge_of_homotopyCategory_hom φ
  have hi := hasSimplicialHomotopyInverse_cylinderMappingFiberMap_evalAtVertex_one Y (arrow a)
  rw [← arrow_id] at hi
  obtain ⟨κ, h₁, h₂⟩ := exists_monoidHom_of_arrow (evalAtVertex_arrow _).2 (evalAtVertex_arrow _).2
    (evalAtVertex_arrow a).1 (evalAtVertex_arrow (.id Y)).1 hi t t'
  refine ⟨κ, fun {q q'} h h' H => ?_, fun {q} h => ?_⟩
  · obtain ⟨e, he₀, he₁⟩ := H.exists_edge a rfl (.id Y) (SSet.HomotopyCategory.homMk_id _)
    obtain ⟨Q, hQ, hq', hq⟩ := exists_square_of_edge h' h e he₀ he₁
    exact h₁ hQ hq hq' h h'
  · obtain ⟨Q, hQ, -, H⟩ := h₂ h
    have hz := isZero_middle t
    have hq := hQ.map (evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C)
      fun _ => isZero_evalAtVertex _ hz
    rw [(evalAtVertex_arrow a).1, (evalAtVertex_arrow (.id Y)).1] at hq
    refine ⟨_, hq, ?_⟩
    have := (hasSquareMap_of_square hQ).comp H
    rwa [Category.comp_id, SSet.HomotopyCategory.homMk_id, Category.comp_id] at this

end HigherAlgebra.Pointed
