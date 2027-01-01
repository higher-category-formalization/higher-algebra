module

public import HASpec.Ch01.S04.S01.I008
import all HigherAlgebra.BrownRepresentability.CohomologyRepresentability
import HigherAlgebra.Pointed.SuspensionColimits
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

end HABook
