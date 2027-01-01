module

public import HASpec.Ch01.S04.S01.I008
import all HigherAlgebra.BrownRepresentability.CohomologyRepresentability
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.TriangleRotation
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.EckmannHilton

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.BrownRepresentability HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsPointed)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HABook

private abbrev rawAddGroup {A : Type w} (r : RawGroup A) : AddGroup A :=
  letI : Add A := ⟨r.mul⟩
  letI : Zero A := ⟨r.one⟩
  letI : Neg A := ⟨r.inv⟩
  AddGroup.ofLeftAxioms r.mul_assoc r.one_mul r.inv_mul_cancel

set_option maxHeartbeats 600000 in
/-- Transport the suspension group along `δ`. On a suspension, the transported group law
interchanges with the law from the pinch map because restriction along the pinch and both
inclusions preserves the transported law. Eckmann–Hilton identifies the two laws and makes the
group commutative. This agrees with transporting the double-suspension law along two successive
suspension isomorphisms. -/
private theorem cohomologyGroups {C : SSet.{max u v}} [C.Quasicategory]
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max u v}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
        fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x)) :
    let S := fun X ↦ (suspension s).app (op ⦋0⦌) X
    let V := fun n X ↦ (H n).obj (op (mk X))
    ∃ G : ∀ n X, AddCommGroup (V n X),
      (∀ n X (a : V n X), IsZeroElement (H n) a ↔ a = (G n X).zero) ∧
      (∀ n {X Y} (f : mk X ⟶ mk Y) (a b : V n Y),
        (H n).map f.op ((G n Y).add a b) = (G n X).add ((H n).map f.op a) ((H n).map f.op b)) ∧
      (∀ n X (a b : V n X),
        let e := (δ n).hom.app (op (mk X))
        e ((G n X).add a b) = (G (n + 1) (S X)).add (e a) (e b)) ∧
      (∀ n X (a : V (n + 1) (S X)),
        suspensionInv (F := H (n + 1)) (hs.isSuspensionSquare X) a = (G (n + 1) (S X)).neg a) := by
  intro S V
  let E (n : ℤ) (X : C _⦋0⦌) : V n X ≃ V (n + 1) (S X) := suspensionEquiv H δ n X
  let R (n : ℤ) (X : C _⦋0⦌) : RawGroup (V (n + 1) (S X)) :=
    suspensionRawGroup hPt hColim (hCoprod (n + 1)) (hs.isSuspensionSquare X)
  let G₀ (n : ℤ) (X : C _⦋0⦌) : AddGroup (V n X) :=
    letI : AddGroup (V (n + 1) (S X)) := rawAddGroup (R n X)
    (E n X).addGroup
  have hNat (n : ℤ) {X Y : C _⦋0⦌} (f : mk X ⟶ mk Y) (a : V n Y) :
      E n X ((H n).map f.op a) = (H (n + 1)).map (mapSusp (s := s) f).op (E n Y a) :=
    suspensionEquiv_naturality H δ n f a
  have hAdd (n : ℤ) {X Y : C _⦋0⦌} (f : mk X ⟶ mk Y) (a b : V n Y) :
      (H n).map f.op ((G₀ n Y).add a b) =
        (G₀ n X).add ((H n).map f.op a) ((H n).map f.op b) := by
    apply (E n X).injective
    change E n X ((H n).map f.op ((E n Y).symm ((R n Y).mul (E n Y a) (E n Y b)))) =
      E n X ((E n X).symm ((R n X).mul (E n X ((H n).map f.op a)) (E n X ((H n).map f.op b))))
    rw [(E n X).apply_symm_apply, hNat n f, (E n Y).apply_symm_apply, hNat n f a, hNat n f b]
    exact suspensionMul_map hColim (hCoprod (n + 1)) (hs.isSuspensionSquare Y)
      (hs.isSuspensionSquare X) (hs.hasSquareMap f) _ _
  have hInterchange (n : ℤ) (X : C _⦋0⦌) (a b c d : V (n + 1) (S X)) :
      (R n X).mul ((G₀ (n + 1) (S X)).add a b) ((G₀ (n + 1) (S X)).add c d) =
        (G₀ (n + 1) (S X)).add ((R n X).mul a c) ((R n X).mul b d) := by
    let m := n + 1
    let P := chosenBinCoprod hColim (hCoprod m) (S X)
    let μ := ((hs.isSuspensionSquare X).group P.apex).mul P.inl P.inr
    let x := P.valEquiv.symm (a, c)
    let y := P.valEquiv.symm (b, d)
    have hx : (H m).map P.inl.op x = a ∧ (H m).map P.inr.op x = c := by
      have h := P.valEquiv_apply x
      rw [show P.valEquiv x = (a, c) from P.valEquiv.apply_symm_apply _] at h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    have hy : (H m).map P.inl.op y = b ∧ (H m).map P.inr.op y = d := by
      have h := P.valEquiv_apply y
      rw [show P.valEquiv y = (b, d) from P.valEquiv.apply_symm_apply _] at h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    have hxy : (G₀ m P.apex).add x y =
        P.valEquiv.symm ((G₀ m (S X)).add a b, (G₀ m (S X)).add c d) :=
      binCoprodData_eq_symm P
        (by rw [hAdd m P.inl, hx.1, hy.1])
        (by rw [hAdd m P.inr, hx.2, hy.2])
    change (H m).map μ.op
      (P.valEquiv.symm ((G₀ m (S X)).add a b, (G₀ m (S X)).add c d)) =
        (G₀ m (S X)).add ((H m).map μ.op x) ((H m).map μ.op y)
    rw [← hxy]
    exact hAdd m μ x y
  have hSame (n : ℤ) (X : C _⦋0⦌) : rawAddGroup (R n X) = G₀ (n + 1) (S X) := by
    apply AddGroup.ext
    let := G₀ (n + 1) (S X)
    exact EckmannHilton.mul
      ⟨{ left_id := (R n X).one_mul, right_id := (R n X).mul_one }⟩
      EckmannHilton.AddZeroClass.IsUnital
      (hInterchange n X)
  let G (n : ℤ) (X : C _⦋0⦌) : AddCommGroup (V n X) :=
    { G₀ n X with
      add_comm := fun a b ↦ by
        apply (E n X).injective
        change E n X ((E n X).symm ((R n X).mul (E n X a) (E n X b))) =
          E n X ((E n X).symm ((R n X).mul (E n X b) (E n X a)))
        rw [(E n X).apply_symm_apply, (E n X).apply_symm_apply]
        change (rawAddGroup (R n X)).add (E n X a) (E n X b) =
          (rawAddGroup (R n X)).add (E n X b) (E n X a)
        rw [hSame n X]
        let := G₀ (n + 1) (S X)
        exact (EckmannHilton.mul_comm
          ⟨{ left_id := (R n X).one_mul, right_id := (R n X).mul_one }⟩
          EckmannHilton.AddZeroClass.IsUnital
          (hInterchange n X)).comm (E n X a) (E n X b) }
  refine ⟨G, ?_, hAdd, ?_, ?_⟩
  · intro n X a
    change IsZeroElement (H n) a ↔ a = (E n X).symm ((R n X).one)
    rw [isZeroElement_iff_eq_zeroElem hPt hColim (hCoprod n)]
    change a = zeroElem hPt hColim (hCoprod n) X ↔
      a = (E n X).symm (zeroElem hPt hColim (hCoprod (n + 1)) (S X))
    have hz : E n X (zeroElem hPt hColim (hCoprod n) X) =
        zeroElem hPt hColim (hCoprod (n + 1)) (S X) :=
      suspensionEquiv_zeroElem hPt hColim hs H δ hCoprod n X
    rw [← hz, (E n X).symm_apply_apply]
  · intro n X a b
    change E n X ((E n X).symm ((R n X).mul (E n X a) (E n X b))) =
      (G₀ (n + 1) (S X)).add (E n X a) (E n X b)
    rw [(E n X).apply_symm_apply, ← hSame n X]
    rfl
  · intro n X a
    change (rawAddGroup (R n X)).neg a = (G₀ (n + 1) (S X)).neg a
    rw [hSame n X]

open HigherAlgebra.Quasicategories (Represents edge_app_zero edge_app_one)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)

-- The axiom is stated on the literal edges of the simplicial square.
private theorem exactOnCofiber_of_edges {C : SSet.{v}}
    (F : C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (eTop : Edge (squareShapeVertex.{v} 0 0) (squareShapeVertex 1 0))
    (eRight : Edge (squareShapeVertex.{v} 1 0) (squareShapeVertex 1 1))
    (hTop : SSet.yonedaEquiv.symm eTop.edge = squareTopEdge (𝟙 _))
    (hRight : SSet.yonedaEquiv.symm eRight.edge = squareRightEdge (𝟙 _))
    (h : ∀ A : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C,
      IsCofiberSequence A →
      ∀ a : F.obj (op (mk (A.app (op ⦋0⦌) (squareShapeVertex 1 0)))),
        IsZeroElement F (F.map (homMk (eTop.map A)).op a) →
        ∃ b : F.obj (op (mk (A.app (op ⦋0⦌) (squareShapeVertex 1 1)))),
          F.map (homMk (eRight.map A)).op b = a) :
    ExactOnCofiber F := by
  intro A X Y Z f g hA
  have mapped {x y : ((Δ[1] : SSet.{v}) ⊗ Δ[1]) _⦋0⦌} (e : Edge x y) :
      SSet.yonedaEquiv.symm (e.map A).edge = SSet.yonedaEquiv.symm e.edge ≫ A := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have top : SSet.yonedaEquiv.symm (eTop.map A).edge = squareTopEdge A := by
    rw [mapped, hTop]
    unfold squareTopEdge
    rw [Category.comp_id]
  have right : SSet.yonedaEquiv.symm (eRight.map A).edge = squareRightEdge A := by
    rw [mapped, hRight]
    unfold squareRightEdge
    rw [Category.comp_id]
  have hx : A.app (op ⦋0⦌) (squareShapeVertex 0 0) = X :=
    (edge_app_zero (eTop.map A)).symm.trans
      ((congrArg (fun a : (Δ[1] : SSet.{v}) ⟶ C ↦
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) top).trans hA.top.app_zero)
  have hy : A.app (op ⦋0⦌) (squareShapeVertex 1 0) = Y :=
    (edge_app_one (eTop.map A)).symm.trans
      ((congrArg (fun a : (Δ[1] : SSet.{v}) ⟶ C ↦
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) top).trans hA.top.app_one)
  have hz : A.app (op ⦋0⦌) (squareShapeVertex 1 1) = Z :=
    (edge_app_one (eRight.map A)).symm.trans
      ((congrArg (fun a : (Δ[1] : SSet.{v}) ⟶ C ↦
        a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) right).trans hA.right.app_one)
  subst X Y Z
  have hf := hA.top.unique ⟨eTop.map A, top, rfl⟩
  have hg := hA.right.unique ⟨eRight.map A, right, rfl⟩
  subst f g
  exact h A hA.isCofiberSequence

-- Exactness at the middle term is the lifting axiom in one direction and
-- the factorization through the zero corner in the other direction.
private theorem exact_middle {C : SSet.{v}} (F : C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (G : ∀ X : C _⦋0⦌, AddCommGroup (F.obj (op (mk X))))
    (hZero : ∀ X (a : F.obj (op (mk X))), IsZeroElement F a ↔ a = (G X).zero)
    (hExact : ExactOnCofiber F) {X Y Z : C _⦋0⦌} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z}
    {A : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} (hA : RepresentsCofiberSequence A f g) :
    letI := G X
    Function.Exact (F.map g.op) (F.map f.op) := by
  intro a
  change F.map f.op a = (G X).zero ↔ a ∈ Set.range (F.map g.op)
  rw [← hZero X]
  refine ⟨hExact A hA a, ?_⟩
  rintro ⟨b, rfl⟩
  obtain ⟨O, hO, t, q, htq⟩ := representsCofiberSequence_comp_factors_zero hA
  refine ⟨O, hO, t, F.map q.op b, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, ← htq, op_comp, Functor.map_comp_apply]

private noncomputable def suspensionSwap {C : SSet.{v}} [C.Quasicategory]
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (Y : C _⦋0⦌) :
    mk ((suspension s).app (op ⦋0⦌) Y) ⟶ mk ((suspension s).app (op ⦋0⦌) Y) :=
  ((hs.isSuspensionSquare Y).group _).inv (𝟙 _)

-- The swap identifies the sign directly in a pointed category admitting cofibers.
private theorem rotate_cohomology_triangle {C : SSet.{v}} [C.Quasicategory]
    (hCofiber : ∀ a : (Δ[1] : SSet.{v}) ⟶ C, HasCofiber a)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    {X Y Z : C _⦋0⦌} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z}
    {b : mk Z ⟶ mk ((suspension s).app (op ⦋0⦌) X)}
    (t : IsDistinguishedTriangle (s.app (op ⦋0⦌) X) f g b) :
    IsDistinguishedTriangle (s.app (op ⦋0⦌) Y) g b
      ((SSet.mapHomotopyCategory (suspension s)).map f ≫ suspensionSwap hs Y) := by
  have hX := hs.isSuspensionSquare X
  have hY := hs.isSuspensionSquare Y
  exact t.rotate hCofiber hX hY.toIsZeroSquare (hs.hasSquareMap f)
    (hY.hasSquareMap_swap hY.toIsZeroSquare (.id hY.zero_zero hY.one_one))

private theorem exact_at_cofiber {C : SSet.{v}} (F : C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (G : ∀ X : C _⦋0⦌, AddCommGroup (F.obj (op (mk X))))
    (hZero : ∀ X (a : F.obj (op (mk X))), IsZeroElement F a ↔ a = (G X).zero)
    (hExact : ExactOnCofiber F) {Y Z S : C _⦋0⦌} {g : mk Y ⟶ mk Z} {b : mk Z ⟶ mk S}
    {q : (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C _⦋0⦌}
    {W : C _⦋0⦌} {c : mk S ⟶ mk W} (t : IsDistinguishedTriangle q g b c)
    {D : Type w} (e : D ≃ F.obj (op (mk S))) :
    letI := G Y
    Function.Exact (fun x ↦ F.map b.op (e x)) (F.map g.op) := by
  intro y
  obtain ⟨B, hB, _⟩ := t
  refine (exact_middle F G hZero hExact hB y).trans ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    exact ⟨e.symm z, (congrArg (F.map b.op) (e.apply_symm_apply z)).trans hz⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, hx⟩

end HABook
