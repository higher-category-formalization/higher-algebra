module

public import HigherAlgebra.BrownRepresentability.RepresentableFunctors
public import HigherAlgebra.Pointed.DistinguishedTriangles
public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.TriangleRotation
import HigherAlgebra.Presentable.SmallGenerators
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers

/-!
# Representability of cohomology theories

Let `C` be a pointed quasicategory admitting small colimits, equipped with a suspension section
`s` and a cohomology theory `{H n, δ n}` (Higher Algebra, Definition 1.4.1.6). We prove:

* Each functor `H n` takes values in groups, with group homomorphisms on morphisms, transported
  along `δ n` from the cogroup structure on suspensions (`suspensionGroup`).
* Every pushout square in `C` is sent by `H n` to a weak pullback square of sets
  (`cohomology_pushout_amalgamation`, Higher Algebra, Remark 1.4.1.9). The proof pastes a cofiber
  sequence onto the pushout square to obtain a morphism of distinguished triangles with identical
  cofiber, rotates twice to get exactness at the source, and chases elements using the group
  structure.
* When `C` is presentable and generated under small colimits by compact cogroup objects, each
  `H n` is representable (`exists_bijective_cohomologyTheory`, Higher Algebra, Corollary 1.4.1.10).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.BrownRepresentability

section ZeroAndExact

variable {C : SSet.{v}}

/-- An element of `F(x)` is a zero element if it lies in the image of `F(z)` for some zero
object `z`. -/
@[expose] def IsZeroElement (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) {x : C _⦋0⦌}
    (a : F.obj (op (mk x))) : Prop :=
  ∃ (z : C _⦋0⦌), IsZero C z ∧
    ∃ (t : mk x ⟶ mk z) (u : F.obj (op (mk z))), F.map t.op u = a

/-- Exactness of `F` on cofiber sequences: any element on the middle vertex whose restriction to
the source is zero lifts to the cofiber. -/
@[expose] def ExactOnCofiber (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) : Prop :=
  ∀ (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) {x y z : C _⦋0⦌}
    {f : mk x ⟶ mk y} {g : mk y ⟶ mk z},
    RepresentsCofiberSequence σ f g →
    ∀ η : F.obj (op (mk y)),
      IsZeroElement F (F.map f.op η) →
      ∃ ξ : F.obj (op (mk z)), F.map g.op ξ = η

/-- Chosen binary self-coproduct data for an object `X` with respect to `F`. -/
private structure BinCoprodData (F : C.HomotopyCategoryᵒᵖ ⥤ Type w) (X : C _⦋0⦌) where
  apex : C _⦋0⦌
  inl : mk X ⟶ mk apex
  inr : mk X ⟶ mk apex
  homBij : ∀ Y : C.HomotopyCategory,
    Function.Bijective (fun f : mk apex ⟶ Y ↦ (inl ≫ f, inr ≫ f))
  valEquiv : F.obj (op (mk apex)) ≃ F.obj (op (mk X)) × F.obj (op (mk X))
  valEquiv_apply : ∀ x, valEquiv x = (F.map inl.op x, F.map inr.op x)

private theorem binCoprodData_eq_symm {F : C.HomotopyCategoryᵒᵖ ⥤ Type w} {X : C _⦋0⦌}
    (d : BinCoprodData F X) {x : F.obj (op (mk d.apex))} {a b : F.obj (op (mk X))}
    (ha : F.map d.inl.op x = a) (hb : F.map d.inr.op x = b) :
    x = d.valEquiv.symm (a, b) :=
  d.valEquiv.injective (by rw [d.valEquiv_apply, Equiv.apply_symm_apply, ha, hb])

/-- Action of `suspension s` on morphisms of `C.HomotopyCategory`, with endpoints written
explicitly as `mk ((suspension s).app (op ⦋0⦌) _)`. -/
private noncomputable def mapSusp {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C}
    {X Y : C _⦋0⦌} (φ : mk X ⟶ mk Y) :
    mk ((suspension s).app (op ⦋0⦌) X) ⟶ mk ((suspension s).app (op ⦋0⦌) Y) :=
  (SSet.mapHomotopyCategory (suspension s)).map φ

private theorem mapSusp_comp {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C}
    {X Y Z : C _⦋0⦌} (φ : mk X ⟶ mk Y) (ψ : mk Y ⟶ mk Z) :
    mapSusp (s := s) (φ ≫ ψ) = mapSusp (s := s) φ ≫ mapSusp (s := s) ψ :=
  (SSet.mapHomotopyCategory (suspension s)).map_comp φ ψ

private theorem isSuspensionSquare_suspension [C.Quasicategory]
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (X : C _⦋0⦌) :
    IsSuspensionSquare X ((suspension s).app (op ⦋0⦌) X) (s.app (op ⦋0⦌) X) :=
  hs.isSuspensionSquare X

private theorem hasSquareMap_suspension [C.Quasicategory]
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    {X Y : C _⦋0⦌} (φ : mk X ⟶ mk Y) :
    HasSquareMap (s.app (op ⦋0⦌) X) (s.app (op ⦋0⦌) Y) φ (mapSusp (s := s) φ) :=
  hs.hasSquareMap φ

/-- Equivalence `(H n)(X) ≃ (H (n + 1))(Σ X)` extracted from `δ n`. -/
private noncomputable def suspensionEquiv
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C}
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (n : ℤ) (X : C _⦋0⦌) :
    (H n).obj (op (mk X)) ≃ (H (n + 1)).obj (op (mk ((suspension s).app (op ⦋0⦌) X))) :=
  ((δ n).app (op (mk X))).toEquiv

private theorem suspensionEquiv_naturality
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C}
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (n : ℤ) {X Y : C _⦋0⦌} (φ : mk X ⟶ mk Y) (x : (H n).obj (op (mk Y))) :
    suspensionEquiv H δ n X ((H n).map φ.op x) =
      (H (n + 1)).map (mapSusp (s := s) φ).op (suspensionEquiv H δ n Y x) :=
  ConcreteCategory.congr_hom ((δ n).hom.naturality φ.op) x

/-- Lightweight group bundle without typeclass projections (`npow`/`zpow`/`div`), avoiding
`whnf` expansion of heavy `Group` instances during diagram chases. -/
private structure RawGroup (G : Type w) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- Diagram-chase step in groups: given a lift `γ₀` matching `β` and a lift of any kernel element
from `Ga` to `Gc` vanishing in `Gb`, we obtain an element matching both `α` and `β`. -/
private theorem group_chase {Gx Ga Gb Gc : Type w}
    (gX : RawGroup Gx) (gA : RawGroup Ga) (gB : RawGroup Gb) (gC : RawGroup Gc)
    (mf : Ga → Gx) (mg : Gb → Gx) (mg' : Gc → Ga) (mf' : Gc → Gb)
    (hmf : ∀ u v, mf (gA.mul u v) = gX.mul (mf u) (mf v))
    (hmg' : ∀ u v, mg' (gC.mul u v) = gA.mul (mg' u) (mg' v))
    (hmf' : ∀ u v, mf' (gC.mul u v) = gB.mul (mf' u) (mf' v))
    (hcomm : ∀ z, mf (mg' z) = mg (mf' z))
    {α : Ga} {β : Gb} (hαβ : mf α = mg β)
    {γ₀ : Gc} (hγ₀ : mf' γ₀ = β)
    (hLift : ∀ d : Ga, mf d = gX.one → ∃ u : Gc, mg' u = d ∧ mf' u = gB.one) :
    ∃ γ : Gc, mg' γ = α ∧ mf' γ = β := by
  let : Group Gx :=
    { mul := gX.mul, mul_assoc := gX.mul_assoc, one := gX.one,
      one_mul := gX.one_mul, mul_one := gX.mul_one, inv := gX.inv,
      inv_mul_cancel := gX.inv_mul_cancel }
  let : Group Ga :=
    { mul := gA.mul, mul_assoc := gA.mul_assoc, one := gA.one,
      one_mul := gA.one_mul, mul_one := gA.mul_one, inv := gA.inv,
      inv_mul_cancel := gA.inv_mul_cancel }
  let : Group Gb :=
    { mul := gB.mul, mul_assoc := gB.mul_assoc, one := gB.one,
      one_mul := gB.one_mul, mul_one := gB.mul_one, inv := gB.inv,
      inv_mul_cancel := gB.inv_mul_cancel }
  let : Group Gc :=
    { mul := gC.mul, mul_assoc := gC.mul_assoc, one := gC.one,
      one_mul := gC.one_mul, mul_one := gC.mul_one, inv := gC.inv,
      inv_mul_cancel := gC.inv_mul_cancel }
  have hmf_mul (u v : Ga) : mf (u * v) = mf u * mf v := hmf u v
  have hmg'_mul (u v : Gc) : mg' (u * v) = mg' u * mg' v := hmg' u v
  have hmf'_mul (u v : Gc) : mf' (u * v) = mf' u * mf' v := hmf' u v
  have hLift' (d : Ga) (hd : mf d = 1) : ∃ u : Gc, mg' u = d ∧ mf' u = 1 := hLift d hd
  have hmf1 : mf 1 = 1 := by
    have h : mf 1 * mf 1 = mf 1 := by rw [← hmf_mul, one_mul]
    calc mf 1 = (mf 1)⁻¹ * (mf 1 * mf 1) := (inv_mul_cancel_left _ _).symm
      _ = (mf 1)⁻¹ * mf 1 := congrArg _ h
      _ = 1 := inv_mul_cancel _
  have hmfinv (a : Ga) : mf a⁻¹ = (mf a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmf_mul, inv_mul_cancel, hmf1]
  obtain ⟨u, hu_a, hu_b⟩ := hLift' (α * (mg' γ₀)⁻¹) (by
    rw [hmf_mul, hmfinv, hcomm, hγ₀, ← hαβ, mul_inv_cancel])
  exact ⟨u * γ₀, by rw [hmg'_mul, hu_a, inv_mul_cancel_right], by rw [hmf'_mul, hu_b, one_mul, hγ₀]⟩

/-- Inverse on `F(S)` induced by the cogroup structure of a suspension square `hs`. -/
private noncomputable def suspensionInv [C.Quasicategory]
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q)
    (a : F.obj (op (mk S))) : F.obj (op (mk S)) :=
  F.map ((hs.group S).inv (𝟙 (mk S))).op a

/-- In a cofiber sequence, the composite of the two maps factors through a zero object. -/
private theorem representsCofiberSequence_comp_factors_zero
    {A : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} {X Y Z : C _⦋0⦌}
    {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z} (hA : RepresentsCofiberSequence A f g) :
    ∃ (z : C _⦋0⦌) (_ : IsZero C z) (t : mk X ⟶ mk z) (u : mk z ⟶ mk Z), f ≫ g = t ≫ u := by
  obtain ⟨t, ht⟩ := exists_represents (squareLeftEdge A) hA.top.app_zero rfl
  obtain ⟨u, hu⟩ := exists_represents (squareBottomEdge A) rfl hA.right.app_one
  exact ⟨A.app (op ⦋0⦌) (squareShapeVertex 0 1), hA.isCofiberSequence.1, t, u,
    Represents.comp_eq_comp hA.top hA.right ht hu⟩

private theorem squareTopEdge_braiding (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    squareTopEdge ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ σ) = squareLeftEdge σ :=
  CartesianMonoidalCategory.lift_braiding_hom_assoc _ _ σ

private theorem squareLeftEdge_braiding (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    squareLeftEdge ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ σ) = squareTopEdge σ :=
  CartesianMonoidalCategory.lift_braiding_hom_assoc _ _ σ

private theorem squareRightEdge_braiding (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    squareRightEdge ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ σ) = squareBottomEdge σ :=
  CartesianMonoidalCategory.lift_braiding_hom_assoc _ _ σ

private theorem squareBottomEdge_braiding (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) :
    squareBottomEdge ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ σ) = squareRightEdge σ :=
  CartesianMonoidalCategory.lift_braiding_hom_assoc _ _ σ

variable [C.Quasicategory]

/-- The identity element of the suspension group `Hom_{hC}(S, Y)` factors through any zero
object. -/
private theorem one_factors_zero (hPt : IsPointed C)
    {X S Y : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) :
    ∃ (z : C _⦋0⦌) (_ : IsZero C z) (t : mk S ⟶ mk z) (u : mk z ⟶ mk Y),
      (hs.group Y).one = t ≫ u := by
  obtain ⟨z, hz⟩ := hPt
  obtain ⟨Z_init⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hz.1).isInitial_homotopyCategory
  obtain ⟨Z_term⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz.2).isTerminal_homotopyCategory
  let t : mk S ⟶ mk z := Z_term.from (mk S)
  let u : mk z ⟶ mk Y := Z_init.to (mk Y)
  have ht : t = (hs.group z).one := Z_term.hom_ext _ _
  have h1 : (hs.group z).one ≫ u = (hs.group Y).one := by
    let : Group (mk S ⟶ mk z) := hs.group z
    let : Group (mk S ⟶ mk Y) := hs.group Y
    have hmul : ((1 : mk S ⟶ mk z) ≫ u) * ((1 : mk S ⟶ mk z) ≫ u) = (1 : mk S ⟶ mk z) ≫ u := by
      have h := hs.mul_comp (Y := z) (Y' := Y) (1 : mk S ⟶ mk z) (1 : mk S ⟶ mk z) u
      rw [one_mul] at h
      exact h.symm
    let a : mk S ⟶ mk Y := (1 : mk S ⟶ mk z) ≫ u
    calc a = a⁻¹ * (a * a) := (inv_mul_cancel_left a a).symm
      _ = a⁻¹ * a := congrArg (a⁻¹ * ·) hmul
      _ = 1 := inv_mul_cancel a
  exact ⟨z, hz, t, u, (ht ▸ h1).symm⟩

/-- Rotating a distinguished triangle twice yields a cofiber sequence starting with its boundary
map and followed by the suspended first map (up to an automorphism of the suspension). -/
private theorem exists_rotated_cofiberSequence
    (hCofiber : ∀ f : (Δ[1] : SSet.{v}) ⟶ C, HasCofiber f)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{v}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    {X Y Z : C _⦋0⦌} {f : mk X ⟶ mk Y} {g : mk Y ⟶ mk Z}
    {h : mk Z ⟶ mk ((suspension s).app (op ⦋0⦌) X)}
    (ht : IsDistinguishedTriangle (s.app (op ⦋0⦌) X) f g h) :
    ∃ (ν : mk ((suspension s).app (op ⦋0⦌) Y) ⟶ mk ((suspension s).app (op ⦋0⦌) Y))
      (_ : IsIso ν) (A₂ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      RepresentsCofiberSequence A₂ h (mapSusp (s := s) f ≫ ν) := by
  have hsX := isSuspensionSquare_suspension hs X
  have hsY := isSuspensionSquare_suspension hs Y
  have hsZ := isSuspensionSquare_suspension hs Z
  obtain ⟨νY, hνY, -⟩ := hsY.existsUnique hsY.toIsZeroSquare.swap (𝟙 _)
  obtain ⟨νZ, hνZ, -⟩ := hsZ.existsUnique hsZ.toIsZeroSquare.swap (𝟙 _)
  have hIsoY : IsIso νY := isIso_of_hasSquareMap hsY
    ⟨hsY.toIsZeroSquare.swap,
      (isPushoutSquare_braiding_iff ((SSet.functionSpaceVertexEquiv _ C).symm (s.app _ Y))).2
        hsY.isPushoutSquare⟩ hνY
  have ht₁ := ht.rotate hCofiber hsX hsY.toIsZeroSquare (hasSquareMap_suspension hs f) hνY
  have ht₂ := ht₁.rotate hCofiber hsY hsZ.toIsZeroSquare (hasSquareMap_suspension hs g) hνZ
  obtain ⟨A₂, hA₂, -⟩ := ht₂
  exact ⟨νY, hIsoY, A₂, hA₂⟩

/-- Pasting a cofiber sequence onto a pushout square produces a cofiber sequence on the outer
rectangle with the same cofiber, together with a map of squares from the outer cofiber sequence
to the bottom cofiber sequence. -/
private theorem exists_pasted_cofiberSequences
    (hCofiber : ∀ f : (Δ[1] : SSet.{v}) ⟶ C, HasCofiber f)
    {σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    {X A B D : C _⦋0⦌} {f : mk X ⟶ mk A} {g : mk X ⟶ mk B} {g' : mk A ⟶ mk D} {f' : mk B ⟶ mk D}
    (hf : Represents (squareTopEdge σ) f) (hg : Represents (squareLeftEdge σ) g)
    (hg' : Represents (squareRightEdge σ) g') (hf' : Represents (squareBottomEdge σ) f') :
    ∃ (E : C _⦋0⦌) (q : mk D ⟶ mk E) (K M : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C),
      RepresentsCofiberSequence K f' q ∧
      RepresentsCofiberSequence M f (g' ≫ q) ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ C M) (SSet.functionSpaceVertexEquiv _ C K)
        g (𝟙 (mk E)) := by
  obtain ⟨K, hK_cof, hK_top⟩ := hCofiber (squareBottomEdge σ)
  have hKf' : Represents (squareTopEdge K) f' := (congrArg (Represents · f') hK_top).mpr hf'
  obtain ⟨q, hKq⟩ := exists_represents (squareRightEdge K) hKf'.app_one rfl
  have hK : RepresentsCofiberSequence K f' q := ⟨hK_cof, hKf', hKq⟩
  let σT := (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ σ
  let KT := (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ K
  have hCommon : squareRightEdge σT = squareLeftEdge KT := by
    rw [squareRightEdge_braiding, squareLeftEdge_braiding]
    exact hK_top.symm
  obtain ⟨P, hPl, hPr⟩ := exists_rectangle σT KT hCommon
  have hσT_push : IsPushoutSquare (leftSquareInclusion ≫ P) :=
    hPl.symm ▸ (isPushoutSquare_braiding_iff σ).2 hσ
  have hKT_push : IsPushoutSquare (rightSquareInclusion ≫ P) :=
    hPr.symm ▸ (isPushoutSquare_braiding_iff K).2 hK_cof.2
  have hOuter_push : IsPushoutSquare (outerSquareInclusion ≫ P) :=
    (isPushoutSquare_right_iff_outer_of_left P hσT_push).1 hKT_push
  let M : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C :=
    (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ outerSquareInclusion ≫ P
  have hM_push : IsPushoutSquare M := (isPushoutSquare_braiding_iff _).2 hOuter_push
  have hM_zero : IsZero C (M.app (op ⦋0⦌) (squareShapeVertex 0 1)) := by
    have hv1 : ((SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) =
        ((SSet.stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
      SSet.stdSimplex.obj₀Equiv.injective rfl
    have hv : M.app (op ⦋0⦌) (squareShapeVertex 0 1) =
        (rightSquareInclusion ≫ P).app (op ⦋0⦌) (squareShapeVertex 1 0) :=
      congrArg (P.app (op ⦋0⦌)) (Prod.ext hv1 rfl)
    rw [hv, hPr]
    exact hK_cof.1
  have hM_top : squareTopEdge M = squareTopEdge σ := by
    have hInc : CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        outerSquareInclusion =
        CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          leftSquareInclusion := by
      change CartesianMonoidalCategory.lift (SSet.const _) (𝟙 _) ≫ (SSet.stdSimplex.δ 1 ⊗ₘ 𝟙 _) =
        CartesianMonoidalCategory.lift (SSet.const _) (𝟙 _) ≫ (SSet.stdSimplex.δ 2 ⊗ₘ 𝟙 _)
      rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.lift_map,
        Category.id_comp, SSet.const_comp, SSet.const_comp]
      have hv0 : (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
          (SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
        SSet.stdSimplex.obj₀Equiv.injective rfl
      rw [hv0]
    rw [squareTopEdge_braiding]
    change (CartesianMonoidalCategory.lift (SSet.const _) (𝟙 _) ≫ outerSquareInclusion) ≫ P = _
    rw [hInc, Category.assoc, hPl]
    exact squareLeftEdge_braiding σ
  have hM_right : Represents (squareRightEdge M) (g' ≫ q) := by
    let T : (Δ[2] : SSet.{v}) ⟶ C :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[2] : SSet.{v}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ P
    have hTi (i : Fin 3) : SSet.stdSimplex.δ i ≫ T =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{v}))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
          (SSet.stdSimplex.δ i ⊗ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ P := by
      dsimp only [T]
      rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
        CartesianMonoidalCategory.lift_map, Category.comp_id, Category.id_comp,
        Category.comp_id, SSet.comp_const]
    have hT2 : SSet.stdSimplex.δ 2 ≫ T = squareBottomEdge (leftSquareInclusion ≫ P) := hTi 2
    have hT0 : SSet.stdSimplex.δ 0 ≫ T = squareBottomEdge (rightSquareInclusion ≫ P) := hTi 0
    have hT1 : SSet.stdSimplex.δ 1 ≫ T = squareRightEdge M := by
      rw [squareRightEdge_braiding]
      exact hTi 1
    have h2 : Represents (SSet.stdSimplex.δ 2 ≫ T) g' := by
      rw [hT2, hPl, squareBottomEdge_braiding]; exact hg'
    have h0 : Represents (SSet.stdSimplex.δ 0 ≫ T) q := by
      rw [hT0, hPr, squareBottomEdge_braiding]; exact hKq
    have hsrc : (squareRightEdge M).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = A := by
      rw [← hT1]
      have hv : (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
          (SSet.stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
        SSet.stdSimplex.obj₀Equiv.injective rfl
      exact (congrArg (T.app (op ⦋0⦌)) hv).trans h2.app_zero
    have htgt : (squareRightEdge M).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
        K.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      rw [← hT1]
      have hv : (SSet.stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
          (SSet.stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) :=
        SSet.stdSimplex.obj₀Equiv.injective rfl
      exact (congrArg (T.app (op ⦋0⦌)) hv).trans h0.app_one
    obtain ⟨r, hr⟩ := exists_represents (squareRightEdge M) hsrc htgt
    have heq : g' ≫ q = r := Represents.comp_eq h2 h0 (hT1.symm ▸ hr)
    exact heq ▸ hr
  have hM : RepresentsCofiberSequence M f (g' ≫ q) :=
    ⟨⟨hM_zero, hM_push⟩, hM_top.symm ▸ hf, hM_right⟩
  have hTop_left : Represents (squareTopEdge (leftSquareInclusion ≫ P)) g := by
    rw [hPl, squareTopEdge_braiding]
    exact hg
  have hMap_raw : HasSquareMap (SSet.functionSpaceVertexEquiv _ C (outerSquareInclusion ≫ P))
      (SSet.functionSpaceVertexEquiv _ C (rightSquareInclusion ≫ P)) g
      (𝟙 (mk (K.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :=
    hasSquareMap_outer_right P hTop_left (hPr.symm ▸ rfl)
  have hMap : HasSquareMap (SSet.functionSpaceVertexEquiv _ C M)
      (SSet.functionSpaceVertexEquiv _ C K) g
      (𝟙 (mk (K.app (op ⦋0⦌) (squareShapeVertex 1 1)))) := by
    have htr := HasSquareMap.transpose hMap_raw
    have hKeq : (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ rightSquareInclusion ≫ P = K := by
      rw [hPr]
      exact SymmetricCategory.symmetry_assoc _ _ _
    rwa [hKeq] at htr
  exact ⟨K.app (op ⦋0⦌) (squareShapeVertex 1 1), q, K, M, hK, hM, hMap⟩

end ZeroAndExact

section CoproductsAndGroup

variable {C : SSet.{max v u}} [C.Quasicategory]

private theorem mapCoproduct_bijective {D : Type*} [Category D]
    (F : Dᵒᵖ ⥤ Type w) {I : Type u} {X : I → D} {P Q : D}
    (ι : ∀ i, X i ⟶ P) (κ : ∀ i, X i ⟶ Q)
    (hP : ∀ Y : D, Function.Bijective (fun f : P ⟶ Y ↦ fun i ↦ ι i ≫ f))
    (hQ : ∀ Y : D, Function.Bijective (fun f : Q ⟶ Y ↦ fun i ↦ κ i ≫ f))
    (hF : Function.Bijective (fun x : F.obj (op Q) ↦ fun i ↦ F.map (κ i).op x)) :
    Function.Bijective (fun x : F.obj (op P) ↦ fun i ↦ F.map (ι i).op x) := by
  obtain ⟨f, hf⟩ := (hP Q).2 κ
  obtain ⟨g, hg⟩ := (hQ P).2 ι
  have hf' (i : I) : ι i ≫ f = κ i := congrFun hf i
  have hg' (i : I) : κ i ≫ g = ι i := congrFun hg i
  have hfg : f ≫ g = 𝟙 P := (hP P).1 (funext fun i ↦ by
    change ι i ≫ (f ≫ g) = ι i ≫ 𝟙 P
    rw [← Category.assoc, hf' i, hg' i, Category.comp_id])
  have hgf : g ≫ f = 𝟙 Q := (hQ Q).1 (funext fun i ↦ by
    change κ i ≫ (g ≫ f) = κ i ≫ 𝟙 Q
    rw [← Category.assoc, hg' i, hf' i, Category.comp_id])
  let e : P ≅ Q := ⟨f, g, hfg, hgf⟩
  have hMap : Function.Bijective (F.map g.op) := (F.mapIso e.symm.op).toEquiv.bijective
  convert hF.comp hMap using 1
  funext x i
  change F.map (ι i).op x = F.map (κ i).op (F.map g.op x)
  rw [← hg' i, op_comp, F.map_comp]
  rfl

private theorem coproductHom_bijective {I : Type u}
    {c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C} (hc : IsColimitDiagram c)
    (Y : C.HomotopyCategory) :
    Function.Bijective (fun f : mk (colimitConeApex c) ⟶ Y ↦ fun i : I ↦
      homMk (colimitConeLeg c (discreteVertex (ULift.up i))) ≫ f) := by
  have hc' : IsCoproductDiagram (A := ULift.{v} I) c := hc
  refine ⟨fun f g h ↦ hc'.hom_ext (T := objEquiv Y) (fun a ↦ congrFun h a.down), ?_⟩
  intro f
  obtain ⟨g, hg⟩ := hc'.exists_leg_comp (T := objEquiv Y) (fun a ↦ f a.down)
  exact ⟨g, funext fun i ↦ hg (ULift.up i)⟩

/-- Any small family in `hC` has a coproduct whose universal property is preserved by `F`. -/
private theorem exists_coproduct_and_bijective
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (I : Type u) (X : I → C.HomotopyCategory) :
    ∃ (P : C _⦋0⦌) (ι : ∀ i, X i ⟶ mk P),
      (∀ Y : C.HomotopyCategory, Function.Bijective (fun f : mk P ⟶ Y ↦ fun i ↦ ι i ≫ f)) ∧
      Function.Bijective (fun x : F.obj (op (mk P)) ↦ fun i ↦ F.map (ι i).op x) := by
  let d := discreteDiagram (fun a : ULift.{v} I ↦ objEquiv (X a.down))
  let : FunctorToTypes.Small.{u} (nerve (Discrete (ULift.{v} I)) : SSet.{max v u}) :=
    LocalMorphismClasses.small_nerve_discrete _
  obtain ⟨c, hDiagram, hc⟩ := hColim d
  have hX : (fun i : I ↦ mk ((colimitConeDiagram c).app (op ⦋0⦌)
      (discreteVertex (ULift.up i)))) = X := by
    funext i
    change mk ((simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) _) = X i
    rw [hDiagram]
    exact (congrArg mk (discreteDiagram_app_zero _ _)).trans (objEquiv.symm_apply_apply _)
  subst X
  exact ⟨colimitConeApex c, fun i ↦ homMk (colimitConeLeg c (discreteVertex (ULift.up i))),
    coproductHom_bijective hc, hF I c hc⟩

/-- Binary self-coproduct of an object in `hC`, preserved by `F`. -/
private theorem exists_binarySelfCoproduct
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (X : C.HomotopyCategory) :
    ∃ (P : C _⦋0⦌) (inl inr : X ⟶ mk P),
      (∀ Y : C.HomotopyCategory, Function.Bijective (fun f : mk P ⟶ Y ↦ (inl ≫ f, inr ≫ f))) ∧
      Function.Bijective (fun x : F.obj (op (mk P)) ↦ (F.map inl.op x, F.map inr.op x)) := by
  obtain ⟨P, ι, hP, hFP⟩ :=
    exists_coproduct_and_bijective hColim hF (ULift.{u} Bool) (fun _ ↦ X)
  let inl : X ⟶ mk P := ι (ULift.up false)
  let inr : X ⟶ mk P := ι (ULift.up true)
  refine ⟨P, inl, inr, fun Y ↦ ?_, ?_⟩
  · let eY : (ULift.{u} Bool → (X ⟶ Y)) ≃ (X ⟶ Y) × (X ⟶ Y) :=
      { toFun := fun f ↦ (f (ULift.up false), f (ULift.up true))
        invFun := fun p b ↦ if b.down then p.2 else p.1
        left_inv := fun f ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact eY.bijective.comp (hP Y)
  · let eF : (ULift.{u} Bool → F.obj (op X)) ≃ F.obj (op X) × F.obj (op X) :=
      { toFun := fun f ↦ (f (ULift.up false), f (ULift.up true))
        invFun := fun p b ↦ if b.down then p.2 else p.1
        left_inv := fun f ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact eF.bijective.comp hFP

/-- Ternary self-coproduct of an object in `hC`, preserved by `F`. -/
private theorem exists_ternarySelfCoproduct
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (X : C.HomotopyCategory) :
    ∃ (Q : C _⦋0⦌) (i₀ i₁ i₂ : X ⟶ mk Q),
      (∀ Y : C.HomotopyCategory,
        Function.Bijective (fun f : mk Q ⟶ Y ↦ (i₀ ≫ f, i₁ ≫ f, i₂ ≫ f))) ∧
      Function.Bijective
        (fun x : F.obj (op (mk Q)) ↦ (F.map i₀.op x, F.map i₁.op x, F.map i₂.op x)) := by
  obtain ⟨Q, ι, hQ, hFQ⟩ :=
    exists_coproduct_and_bijective hColim hF (ULift.{u} (Fin 3)) (fun _ ↦ X)
  let i₀ : X ⟶ mk Q := ι (ULift.up 0)
  let i₁ : X ⟶ mk Q := ι (ULift.up 1)
  let i₂ : X ⟶ mk Q := ι (ULift.up 2)
  refine ⟨Q, i₀, i₁, i₂, fun Y ↦ ?_, ?_⟩
  · let eY : (ULift.{u} (Fin 3) → (X ⟶ Y)) ≃ (X ⟶ Y) × (X ⟶ Y) × (X ⟶ Y) :=
      { toFun := fun f ↦ (f (ULift.up 0), f (ULift.up 1), f (ULift.up 2))
        invFun := fun p k ↦ match k.down with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2.1
          | ⟨2, _⟩ => p.2.2
        left_inv := fun f ↦ funext fun ⟨k⟩ ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact eY.bijective.comp (hQ Y)
  · let eF : (ULift.{u} (Fin 3) → F.obj (op X)) ≃
        F.obj (op X) × F.obj (op X) × F.obj (op X) :=
      { toFun := fun f ↦ (f (ULift.up 0), f (ULift.up 1), f (ULift.up 2))
        invFun := fun p k ↦ match k.down with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2.1
          | ⟨2, _⟩ => p.2.2
        left_inv := fun f ↦ funext fun ⟨k⟩ ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact eF.bijective.comp hFQ

/-- A functor preserving small coproducts sends every zero object to a singleton. -/
private theorem existsUnique_of_isZero
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {z : C _⦋0⦌} (hz : IsZero C z) : ∃! _ : F.obj (op (mk z)), True := by
  obtain ⟨P, κ, hP, hFP⟩ :=
    exists_coproduct_and_bijective hColim hF PEmpty.{u + 1} (fun i ↦ i.elim)
  obtain ⟨Z⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hz.1).isInitial_homotopyCategory
  let ι : ∀ i : PEmpty.{u + 1}, i.elim ⟶ mk z := fun i ↦ i.elim
  have hBij := mapCoproduct_bijective F ι κ
    (fun Y ↦ ⟨fun f g _ ↦ Z.hom_ext f g, fun _ ↦ ⟨Z.to Y, funext fun i ↦ i.elim⟩⟩) hP hFP
  obtain ⟨a, _⟩ := hBij.2 (fun i ↦ i.elim)
  exact ⟨a, trivial, fun b _ ↦ hBij.1 (funext fun i ↦ i.elim)⟩

/-- Characterization of zero elements: if `F` preserves small coproducts, an element is zero iff
it is the image of every element over every zero object along every map. -/
private theorem isZeroElement_iff_forall
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {x : C _⦋0⦌} (a : F.obj (op (mk x))) :
    IsZeroElement F a ↔
      ∀ (z : C _⦋0⦌), IsZero C z →
        ∀ (t : mk x ⟶ mk z) (u : F.obj (op (mk z))), F.map t.op u = a := by
  constructor
  · rintro ⟨z₀, hz₀, t₀, u₀, rfl⟩ z hz t u
    obtain ⟨Z₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz₀.2).isTerminal_homotopyCategory
    let k := Z₀.from (mk z)
    have ht : t ≫ k = t₀ := Z₀.hom_ext _ _
    obtain ⟨_, _, hu⟩ := existsUnique_of_isZero hColim hF hz
    have hk : u = F.map k.op u₀ := (hu u trivial).trans (hu _ trivial).symm
    rw [← ht, op_comp, F.map_comp]
    exact congrArg (fun b ↦ F.map t.op b) hk
  · intro h
    obtain ⟨z, hz⟩ := hPt
    obtain ⟨Z⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz.2).isTerminal_homotopyCategory
    obtain ⟨u, _, _⟩ := existsUnique_of_isZero hColim hF hz
    exact ⟨z, hz, Z.from (mk x), u, h z hz _ u⟩

/-- Every object has a unique zero element in `F(x)`. -/
private theorem existsUnique_isZeroElement
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (x : C _⦋0⦌) : ∃! a : F.obj (op (mk x)), IsZeroElement F a := by
  rcases hPt with ⟨z, hz⟩
  obtain ⟨Z⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz.2).isTerminal_homotopyCategory
  obtain ⟨u, _, _⟩ := existsUnique_of_isZero hColim hF hz
  let t := Z.from (mk x)
  exact ⟨F.map t.op u, ⟨z, hz, t, u, rfl⟩,
    fun a ha ↦ ((isZeroElement_iff_forall ⟨z, hz⟩ hColim hF a).1 ha z hz t u).symm⟩

/-- The unique zero element of `F(x)`. -/
private noncomputable def zeroElem
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (x : C _⦋0⦌) : F.obj (op (mk x)) :=
  (existsUnique_isZeroElement hPt hColim hF x).choose

private theorem isZeroElement_iff_eq_zeroElem
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {x : C _⦋0⦌} (a : F.obj (op (mk x))) :
    IsZeroElement F a ↔ a = zeroElem hPt hColim hF x := by
  constructor
  · intro ha
    exact (existsUnique_isZeroElement hPt hColim hF x).choose_spec.2 a ha
  · rintro rfl
    exact (existsUnique_isZeroElement hPt hColim hF x).choose_spec.1

/-- Any morphism factoring through a zero object sends every element to the zero element. -/
private theorem map_eq_zeroElem_of_factors_zero
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {x y z : C _⦋0⦌} (hz : IsZero C z) {f : mk x ⟶ mk y}
    (t : mk x ⟶ mk z) (u : mk z ⟶ mk y) (hfac : f = t ≫ u) (a : F.obj (op (mk y))) :
    F.map f.op a = zeroElem hPt hColim hF x := by
  rw [← isZeroElement_iff_eq_zeroElem hPt hColim hF]
  refine ⟨z, hz, t, F.map u.op a, ?_⟩
  rw [hfac, op_comp, F.map_comp]
  rfl

private noncomputable def chosenBinCoprod
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (X : C _⦋0⦌) : BinCoprodData F X :=
  let h := exists_binarySelfCoproduct hColim hF (mk X)
  { apex := h.choose
    inl := h.choose_spec.choose
    inr := h.choose_spec.choose_spec.choose
    homBij := h.choose_spec.choose_spec.choose_spec.1
    valEquiv := Equiv.ofBijective _ h.choose_spec.choose_spec.choose_spec.2
    valEquiv_apply := fun _ ↦ rfl }

/-- Multiplication on `F(S)` induced by the cogroup structure of a suspension square `hs`. -/
private noncomputable def suspensionMul
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q)
    (a b : F.obj (op (mk S))) : F.obj (op (mk S)) :=
  let d := chosenBinCoprod hColim hF S
  let μ : mk S ⟶ mk d.apex := (hs.group d.apex).mul d.inl d.inr
  F.map μ.op (d.valEquiv.symm (a, b))

private theorem suspensionMul_assoc
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) (a b c : F.obj (op (mk S))) :
    suspensionMul hColim hF hs (suspensionMul hColim hF hs a b) c =
      suspensionMul hColim hF hs a (suspensionMul hColim hF hs b c) := by
  let d := chosenBinCoprod hColim hF S
  let μ : mk S ⟶ mk d.apex := (hs.group d.apex).mul d.inl d.inr
  obtain ⟨Q, i₀, i₁, i₂, _, hFQ⟩ := exists_ternarySelfCoproduct hColim hF (mk S)
  let eQ : F.obj (op (mk Q)) ≃
      F.obj (op (mk S)) × F.obj (op (mk S)) × F.obj (op (mk S)) := Equiv.ofBijective _ hFQ
  obtain ⟨p₀₁, hp₀₁⟩ := (d.homBij (mk Q)).2 (i₀, i₁)
  have hp₀₁_l : d.inl ≫ p₀₁ = i₀ := congrArg Prod.fst hp₀₁
  have hp₀₁_r : d.inr ≫ p₀₁ = i₁ := congrArg Prod.snd hp₀₁
  obtain ⟨p₁₂, hp₁₂⟩ := (d.homBij (mk Q)).2 (i₁, i₂)
  have hp₁₂_l : d.inl ≫ p₁₂ = i₁ := congrArg Prod.fst hp₁₂
  have hp₁₂_r : d.inr ≫ p₁₂ = i₂ := congrArg Prod.snd hp₁₂
  obtain ⟨kL, hkL⟩ := (d.homBij (mk Q)).2 (μ ≫ p₀₁, i₂)
  have hkL_l : d.inl ≫ kL = μ ≫ p₀₁ := congrArg Prod.fst hkL
  have hkL_r : d.inr ≫ kL = i₂ := congrArg Prod.snd hkL
  obtain ⟨kR, hkR⟩ := (d.homBij (mk Q)).2 (i₀, μ ≫ p₁₂)
  have hkR_l : d.inl ≫ kR = i₀ := congrArg Prod.fst hkR
  have hkR_r : d.inr ≫ kR = μ ≫ p₁₂ := congrArg Prod.snd hkR
  have hEq : μ ≫ kL = μ ≫ kR := by
    let gQ := hs.group Q
    have hμ (h : mk d.apex ⟶ mk Q) : μ ≫ h = gQ.mul (d.inl ≫ h) (d.inr ≫ h) :=
      hs.mul_comp d.inl d.inr h
    calc μ ≫ kL
        = gQ.mul (d.inl ≫ kL) (d.inr ≫ kL) := hμ kL
      _ = gQ.mul (μ ≫ p₀₁) i₂ := by rw [hkL_l, hkL_r]
      _ = gQ.mul (gQ.mul (d.inl ≫ p₀₁) (d.inr ≫ p₀₁)) i₂ := by rw [hμ p₀₁]
      _ = gQ.mul (gQ.mul i₀ i₁) i₂ := by rw [hp₀₁_l, hp₀₁_r]
      _ = gQ.mul i₀ (gQ.mul i₁ i₂) := gQ.mul_assoc _ _ _
      _ = gQ.mul i₀ (gQ.mul (d.inl ≫ p₁₂) (d.inr ≫ p₁₂)) := by rw [hp₁₂_l, hp₁₂_r]
      _ = gQ.mul i₀ (μ ≫ p₁₂) := by rw [← hμ p₁₂]
      _ = gQ.mul (d.inl ≫ kR) (d.inr ≫ kR) := by rw [hkR_l, hkR_r]
      _ = μ ≫ kR := (hμ kR).symm
  let w := eQ.symm (a, b, c)
  have hw : (F.map i₀.op w, F.map i₁.op w, F.map i₂.op w) = (a, b, c) :=
    Equiv.apply_symm_apply eQ (a, b, c)
  have hw₀ : F.map i₀.op w = a := congrArg Prod.fst hw
  have hw₁ : F.map i₁.op w = b := congrArg (fun p ↦ p.2.1) hw
  have hw₂ : F.map i₂.op w = c := congrArg (fun p ↦ p.2.2) hw
  have hp₀₁_w : F.map p₀₁.op w = d.valEquiv.symm (a, b) := binCoprodData_eq_symm d
    (by rw [← Functor.map_comp_apply, ← op_comp, hp₀₁_l, hw₀])
    (by rw [← Functor.map_comp_apply, ← op_comp, hp₀₁_r, hw₁])
  have hp₁₂_w : F.map p₁₂.op w = d.valEquiv.symm (b, c) := binCoprodData_eq_symm d
    (by rw [← Functor.map_comp_apply, ← op_comp, hp₁₂_l, hw₁])
    (by rw [← Functor.map_comp_apply, ← op_comp, hp₁₂_r, hw₂])
  have hkL_w : F.map kL.op w = d.valEquiv.symm (F.map μ.op (d.valEquiv.symm (a, b)), c) :=
    binCoprodData_eq_symm d
      (by rw [← Functor.map_comp_apply, ← op_comp, hkL_l, op_comp, Functor.map_comp_apply,
        hp₀₁_w])
      (by rw [← Functor.map_comp_apply, ← op_comp, hkL_r, hw₂])
  have hkR_w : F.map kR.op w = d.valEquiv.symm (a, F.map μ.op (d.valEquiv.symm (b, c))) :=
    binCoprodData_eq_symm d
      (by rw [← Functor.map_comp_apply, ← op_comp, hkR_l, hw₀])
      (by rw [← Functor.map_comp_apply, ← op_comp, hkR_r, op_comp, Functor.map_comp_apply,
        hp₁₂_w])
  change F.map μ.op (d.valEquiv.symm (F.map μ.op (d.valEquiv.symm (a, b)), c)) =
    F.map μ.op (d.valEquiv.symm (a, F.map μ.op (d.valEquiv.symm (b, c))))
  calc F.map μ.op (d.valEquiv.symm (F.map μ.op (d.valEquiv.symm (a, b)), c))
      = F.map μ.op (F.map kL.op w) := by rw [hkL_w]
    _ = F.map (μ ≫ kL).op w := by rw [op_comp, Functor.map_comp_apply]
    _ = F.map (μ ≫ kR).op w := by rw [hEq]
    _ = F.map μ.op (F.map kR.op w) := by rw [op_comp, Functor.map_comp_apply]
    _ = F.map μ.op (d.valEquiv.symm (a, F.map μ.op (d.valEquiv.symm (b, c)))) := by rw [hkR_w]

private theorem suspensionMul_one_mul
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) (a : F.obj (op (mk S))) :
    suspensionMul hColim hF hs (zeroElem hPt hColim hF S) a = a := by
  let d := chosenBinCoprod hColim hF S
  let μ : mk S ⟶ mk d.apex := (hs.group d.apex).mul d.inl d.inr
  let one : F.obj (op (mk S)) := zeroElem hPt hColim hF S
  have hF_one : F.map ((hs.group S).one).op a = one := by
    obtain ⟨z, hz, t, u, htu⟩ := one_factors_zero hPt hs (Y := S)
    exact map_eq_zeroElem_of_factors_zero hPt hColim hF hz t u htu a
  obtain ⟨h, hh⟩ := (d.homBij (mk S)).2 ((hs.group S).one, 𝟙 (mk S))
  have hh_l : d.inl ≫ h = (hs.group S).one := congrArg Prod.fst hh
  have hh_r : d.inr ≫ h = 𝟙 (mk S) := congrArg Prod.snd hh
  have hμh : μ ≫ h = 𝟙 (mk S) := by
    let gS := hs.group S
    calc μ ≫ h
        = gS.mul (d.inl ≫ h) (d.inr ≫ h) := hs.mul_comp d.inl d.inr h
      _ = gS.mul gS.one (𝟙 (mk S)) := by rw [hh_l, hh_r]
      _ = 𝟙 (mk S) := gS.one_mul _
  have ha : F.map h.op a = d.valEquiv.symm (one, a) := binCoprodData_eq_symm d
    (by rw [← Functor.map_comp_apply, ← op_comp, hh_l, hF_one])
    (by rw [← Functor.map_comp_apply, ← op_comp, hh_r, op_id, F.map_id]; rfl)
  change F.map μ.op (d.valEquiv.symm (one, a)) = a
  calc F.map μ.op (d.valEquiv.symm (one, a))
      = F.map μ.op (F.map h.op a) := by rw [ha]
    _ = F.map (μ ≫ h).op a := by rw [op_comp, Functor.map_comp_apply]
    _ = F.map (𝟙 (mk S)).op a := by rw [hμh]
    _ = a := by rw [op_id, F.map_id]; rfl

private theorem suspensionMul_mul_one
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) (a : F.obj (op (mk S))) :
    suspensionMul hColim hF hs a (zeroElem hPt hColim hF S) = a := by
  let d := chosenBinCoprod hColim hF S
  let μ : mk S ⟶ mk d.apex := (hs.group d.apex).mul d.inl d.inr
  let one : F.obj (op (mk S)) := zeroElem hPt hColim hF S
  have hF_one : F.map ((hs.group S).one).op a = one := by
    obtain ⟨z, hz, t, u, htu⟩ := one_factors_zero hPt hs (Y := S)
    exact map_eq_zeroElem_of_factors_zero hPt hColim hF hz t u htu a
  obtain ⟨h, hh⟩ := (d.homBij (mk S)).2 (𝟙 (mk S), (hs.group S).one)
  have hh_l : d.inl ≫ h = 𝟙 (mk S) := congrArg Prod.fst hh
  have hh_r : d.inr ≫ h = (hs.group S).one := congrArg Prod.snd hh
  have hμh : μ ≫ h = 𝟙 (mk S) := by
    let gS := hs.group S
    calc μ ≫ h
        = gS.mul (d.inl ≫ h) (d.inr ≫ h) := hs.mul_comp d.inl d.inr h
      _ = gS.mul (𝟙 (mk S)) gS.one := by rw [hh_l, hh_r]
      _ = 𝟙 (mk S) := gS.mul_one _
  have ha : F.map h.op a = d.valEquiv.symm (a, one) := binCoprodData_eq_symm d
    (by rw [← Functor.map_comp_apply, ← op_comp, hh_l, op_id, F.map_id]; rfl)
    (by rw [← Functor.map_comp_apply, ← op_comp, hh_r, hF_one])
  change F.map μ.op (d.valEquiv.symm (a, one)) = a
  calc F.map μ.op (d.valEquiv.symm (a, one))
      = F.map μ.op (F.map h.op a) := by rw [ha]
    _ = F.map (μ ≫ h).op a := by rw [op_comp, Functor.map_comp_apply]
    _ = F.map (𝟙 (mk S)).op a := by rw [hμh]
    _ = a := by rw [op_id, F.map_id]; rfl

private theorem suspensionMul_inv_mul
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) (a : F.obj (op (mk S))) :
    suspensionMul hColim hF hs (suspensionInv hs a) a = zeroElem hPt hColim hF S := by
  let d := chosenBinCoprod hColim hF S
  let μ : mk S ⟶ mk d.apex := (hs.group d.apex).mul d.inl d.inr
  let one : F.obj (op (mk S)) := zeroElem hPt hColim hF S
  let ι : mk S ⟶ mk S := (hs.group S).inv (𝟙 (mk S))
  have hF_one : F.map ((hs.group S).one).op a = one := by
    obtain ⟨z, hz, t, u, htu⟩ := one_factors_zero hPt hs (Y := S)
    exact map_eq_zeroElem_of_factors_zero hPt hColim hF hz t u htu a
  obtain ⟨h, hh⟩ := (d.homBij (mk S)).2 (ι, 𝟙 (mk S))
  have hh_l : d.inl ≫ h = ι := congrArg Prod.fst hh
  have hh_r : d.inr ≫ h = 𝟙 (mk S) := congrArg Prod.snd hh
  have hμh : μ ≫ h = (hs.group S).one := by
    let gS := hs.group S
    calc μ ≫ h
        = gS.mul (d.inl ≫ h) (d.inr ≫ h) := hs.mul_comp d.inl d.inr h
      _ = gS.mul (gS.inv (𝟙 (mk S))) (𝟙 (mk S)) := by rw [hh_l, hh_r]
      _ = gS.one := gS.inv_mul_cancel _
  have ha : F.map h.op a = d.valEquiv.symm (suspensionInv hs a, a) := binCoprodData_eq_symm d
    (by rw [← Functor.map_comp_apply, ← op_comp, hh_l]; rfl)
    (by rw [← Functor.map_comp_apply, ← op_comp, hh_r, op_id, F.map_id]; rfl)
  change F.map μ.op (d.valEquiv.symm (suspensionInv hs a, a)) = one
  calc F.map μ.op (d.valEquiv.symm (suspensionInv hs a, a))
      = F.map μ.op (F.map h.op a) := by rw [ha]
    _ = F.map (μ ≫ h).op a := by rw [op_comp, Functor.map_comp_apply]
    _ = F.map ((hs.group S).one).op a := by rw [hμh]
    _ = one := hF_one

/-- A functor preserving small coproducts carries a natural group structure on the value at any
suspension object `S`. -/
private noncomputable def suspensionRawGroup
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) :
    RawGroup (F.obj (op (mk S))) :=
  { mul := suspensionMul hColim hF hs
    one := zeroElem hPt hColim hF S
    inv := suspensionInv hs
    mul_assoc := suspensionMul_assoc hColim hF hs
    one_mul := suspensionMul_one_mul hPt hColim hF hs
    mul_one := suspensionMul_mul_one hPt hColim hF hs
    inv_mul_cancel := suspensionMul_inv_mul hPt hColim hF hs }

/-- Naturality of `suspensionMul`: any map of suspension squares preserves multiplication on `F`. -/
private theorem suspensionMul_map
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {F : C.HomotopyCategoryᵒᵖ ⥤ Type w}
    (hF : ∀ (I : Type u) (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C),
      IsColimitDiagram c → Function.Bijective
        (fun x : F.obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ F.map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    {X S X' S' : C _⦋0⦌}
    {q q' : ((ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hs : IsSuspensionSquare X S q) (hs' : IsSuspensionSquare X' S' q')
    {φ : mk X' ⟶ mk X} {ψ : mk S' ⟶ mk S} (hψ : HasSquareMap q' q φ ψ)
    (a b : F.obj (op (mk S))) :
    F.map ψ.op (suspensionMul hColim hF hs a b) =
      suspensionMul hColim hF hs' (F.map ψ.op a) (F.map ψ.op b) := by
  let d := chosenBinCoprod hColim hF S
  let μ : mk S ⟶ mk d.apex := (hs.group d.apex).mul d.inl d.inr
  let d' := chosenBinCoprod hColim hF S'
  let μ' : mk S' ⟶ mk d'.apex := (hs'.group d'.apex).mul d'.inl d'.inr
  obtain ⟨k, hk⟩ := (d'.homBij (mk d.apex)).2 (ψ ≫ d.inl, ψ ≫ d.inr)
  have hk_l : d'.inl ≫ k = ψ ≫ d.inl := congrArg Prod.fst hk
  have hk_r : d'.inr ≫ k = ψ ≫ d.inr := congrArg Prod.snd hk
  have hEq : ψ ≫ μ = μ' ≫ k := by
    let gS' := hs'.group d.apex
    calc ψ ≫ μ
        = gS'.mul (ψ ≫ d.inl) (ψ ≫ d.inr) := hs.comp_mul hs' hψ d.inl d.inr
      _ = gS'.mul (d'.inl ≫ k) (d'.inr ≫ k) := by rw [hk_l, hk_r]
      _ = μ' ≫ k := (hs'.mul_comp d'.inl d'.inr k).symm
  let w := d.valEquiv.symm (a, b)
  have hw : (F.map d.inl.op w, F.map d.inr.op w) = (a, b) :=
    (d.valEquiv_apply w).symm.trans (Equiv.apply_symm_apply d.valEquiv (a, b))
  have hw₁ : F.map d.inl.op w = a := congrArg Prod.fst hw
  have hw₂ : F.map d.inr.op w = b := congrArg Prod.snd hw
  have hkw : F.map k.op w = d'.valEquiv.symm (F.map ψ.op a, F.map ψ.op b) :=
    binCoprodData_eq_symm d'
      (by rw [← Functor.map_comp_apply, ← op_comp, hk_l, op_comp, Functor.map_comp_apply, hw₁])
      (by rw [← Functor.map_comp_apply, ← op_comp, hk_r, op_comp, Functor.map_comp_apply, hw₂])
  change F.map ψ.op (F.map μ.op w) = F.map μ'.op (d'.valEquiv.symm (F.map ψ.op a, F.map ψ.op b))
  rw [← hkw, ← Functor.map_comp_apply, ← op_comp, hEq, op_comp, Functor.map_comp_apply]

/-- `suspensionEquiv` maps `zeroElem` to `zeroElem`. -/
private theorem suspensionEquiv_zeroElem
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective
        (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (n : ℤ) (X : C _⦋0⦌) :
    suspensionEquiv H δ n X (zeroElem hPt hColim (hCoprod n) X) =
      zeroElem hPt hColim (hCoprod (n + 1)) ((suspension s).app (op ⦋0⦌) X) := by
  have hPush : AdmitsPushouts C := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{max v u}) := LocalMorphismClasses.small_horn20
    exact fun p ↦ hColim p
  have hCofiber := hasCofiber_of_admitsPushouts hPt hPush
  obtain ⟨z, hz, t, u, hu⟩ := (existsUnique_isZeroElement hPt hColim (hCoprod n) X).choose_spec.1
  rw [← isZeroElement_iff_eq_zeroElem hPt hColim (hCoprod (n + 1))]
  refine ⟨(suspension s).app (op ⦋0⦌) z, hs.isZero_app hPt hCofiber hz,
    mapSusp (s := s) t, ((δ n).hom.app (op (mk z))) u, ?_⟩
  exact (suspensionEquiv_naturality H δ n t u).symm.trans (congrArg (suspensionEquiv H δ n X) hu)

end CoproductsAndGroup

section PushoutAmalgamation

variable {C : SSet.{max v u}} [C.Quasicategory]

/-- Steps 1–2 of Mayer–Vietoris: given pasted cofiber sequences `K` (bottom) and `M` (outer)
with a square map `M ⟶ K` over `g` and `𝟙 E`, any compatible pair `(α, β)` allows lifting `β`
along `f'`. -/
private theorem cohomology_lift_from_bottom
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    (hCofiber : ∀ f : (Δ[1] : SSet.{max v u}) ⟶ C, HasCofiber f)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective
        (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (hExact : ∀ n : ℤ, ExactOnCofiber.{max v u, w} (H n))
    (n : ℤ) {x a b c E : C _⦋0⦌}
    {f : mk x ⟶ mk a} {g : mk x ⟶ mk b} {g' : mk a ⟶ mk c} {f' : mk b ⟶ mk c} {q : mk c ⟶ mk E}
    {K M : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C}
    (hK : RepresentsCofiberSequence K f' q) (hM : RepresentsCofiberSequence M f (g' ≫ q))
    (hMK : HasSquareMap (SSet.functionSpaceVertexEquiv _ C M)
      (SSet.functionSpaceVertexEquiv _ C K) g (𝟙 (mk E)))
    (α : (H n).obj (op (mk a))) (β : (H n).obj (op (mk b)))
    (hαβ : (H n).map f.op α = (H n).map g.op β) :
    ∃ γ₀ : (H n).obj (op (mk c)), (H n).map f'.op γ₀ = β := by
  have hsx := isSuspensionSquare_suspension hs x
  have hsb := isSuspensionSquare_suspension hs b
  obtain ⟨df, hdf, -⟩ := hM.existsUnique_isBoundaryMap hsx.toIsZeroSquare
  obtain ⟨df', hdf', -⟩ := hK.existsUnique_isBoundaryMap hsb.toIsZeroSquare
  have hBdry : df' = df ≫ mapSusp (s := s) g := by
    have h := hdf.comp_eq_comp hM.isCofiberSequence hsb.toIsZeroSquare hdf' hMK
      (hasSquareMap_suspension hs g)
    exact (Category.id_comp df').symm.trans h
  obtain ⟨νa, _, A_M, hA_M⟩ := exists_rotated_cofiberSequence hCofiber hs ⟨M, hM, hdf⟩
  obtain ⟨νc, _, A_K, hA_K⟩ := exists_rotated_cofiberSequence hCofiber hs ⟨K, hK, hdf'⟩
  have hBdry_zero :
      IsZeroElement (H (n + 1)) ((H (n + 1)).map df'.op (suspensionEquiv H δ n b β)) := by
    have hnat_g := suspensionEquiv_naturality H δ n g β
    have hnat_f := suspensionEquiv_naturality H δ n f α
    have hcalc : (H (n + 1)).map df'.op (suspensionEquiv H δ n b β) =
        (H (n + 1)).map (df ≫ mapSusp (s := s) f).op (suspensionEquiv H δ n a α) := by
      rw [hBdry, op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply,
        ← hnat_g, ← hαβ, hnat_f]
    rw [hcalc]
    obtain ⟨z₀, hz₀, t₀, u₀, hfac⟩ := representsCofiberSequence_comp_factors_zero hA_M
    have hfac' : df ≫ mapSusp (s := s) f = t₀ ≫ (u₀ ≫ inv νa) := by
      calc df ≫ mapSusp (s := s) f
          = (df ≫ mapSusp (s := s) f ≫ νa) ≫ inv νa := by
            simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        _ = (t₀ ≫ u₀) ≫ inv νa := congrArg (· ≫ inv νa) hfac
        _ = t₀ ≫ (u₀ ≫ inv νa) := Category.assoc _ _ _
    rw [isZeroElement_iff_eq_zeroElem hPt hColim (hCoprod (n + 1))]
    exact map_eq_zeroElem_of_factors_zero hPt hColim (hCoprod (n + 1)) hz₀ t₀ (u₀ ≫ inv νa) hfac' _
  obtain ⟨ξ, hξ⟩ := hExact (n + 1) A_K hA_K (suspensionEquiv H δ n b β) hBdry_zero
  refine ⟨(suspensionEquiv H δ n c).symm ((H (n + 1)).map νc.op ξ), ?_⟩
  apply (suspensionEquiv H δ n b).injective
  rw [suspensionEquiv_naturality H δ n f', Equiv.apply_symm_apply,
    ← Functor.map_comp_apply, ← op_comp]
  exact hξ

/-- Kernel-lifting step of Mayer–Vietoris: any element in `H^{n+1}(Σ a)` mapping to zero in
`H^{n+1}(Σ x)` lifts to an element in `H^{n+1}(Σ c)` mapping to zero in `H^{n+1}(Σ b)`. -/
private theorem cohomology_lift_kernel_element
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective
        (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (hExact : ∀ n : ℤ, ExactOnCofiber.{max v u, w} (H n))
    (n : ℤ) {x a b c E : C _⦋0⦌}
    {f : mk x ⟶ mk a} {g' : mk a ⟶ mk c} {f' : mk b ⟶ mk c} {q : mk c ⟶ mk E}
    {K M : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C}
    (hK : RepresentsCofiberSequence K f' q) (hM : RepresentsCofiberSequence M f (g' ≫ q))
    (d' : (H (n + 1)).obj (op (mk ((suspension s).app (op ⦋0⦌) a))))
    (hd' : (H (n + 1)).map (mapSusp (s := s) f).op d' =
      zeroElem hPt hColim (hCoprod (n + 1)) ((suspension s).app (op ⦋0⦌) x)) :
    ∃ u' : (H (n + 1)).obj (op (mk ((suspension s).app (op ⦋0⦌) c))),
      (H (n + 1)).map (mapSusp (s := s) g').op u' = d' ∧
      (H (n + 1)).map (mapSusp (s := s) f').op u' =
        zeroElem hPt hColim (hCoprod (n + 1)) ((suspension s).app (op ⦋0⦌) b) := by
  let d := (suspensionEquiv H δ n a).symm d'
  have hd_zero : IsZeroElement (H n) ((H n).map f.op d) := by
    rw [isZeroElement_iff_eq_zeroElem hPt hColim (hCoprod n)]
    apply (suspensionEquiv H δ n x).injective
    rw [suspensionEquiv_naturality H δ n f d, Equiv.apply_symm_apply,
      suspensionEquiv_zeroElem hPt hColim hs H δ hCoprod n x]
    exact hd'
  obtain ⟨w, hw⟩ := hExact n M hM d hd_zero
  refine ⟨suspensionEquiv H δ n c ((H n).map q.op w), ?_, ?_⟩
  · rw [← suspensionEquiv_naturality H δ n g', ← Functor.map_comp_apply, ← op_comp, hw,
      Equiv.apply_symm_apply]
  · rw [← suspensionEquiv_naturality H δ n f', ← Functor.map_comp_apply, ← op_comp]
    obtain ⟨z₀, hz₀, t₀, u₀, hfac⟩ := representsCofiberSequence_comp_factors_zero hK
    rw [map_eq_zeroElem_of_factors_zero hPt hColim (hCoprod n) hz₀ t₀ u₀ hfac w]
    exact suspensionEquiv_zeroElem hPt hColim hs H δ hCoprod n b

/-- Group-chase step of Mayer–Vietoris in `H^{n+1}(Σ _)`, pulled back along `δ n`. -/
private theorem cohomology_chase_step
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective
        (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (n : ℤ) {x a b c : C _⦋0⦌}
    {f : mk x ⟶ mk a} {g : mk x ⟶ mk b} {g' : mk a ⟶ mk c} {f' : mk b ⟶ mk c}
    (hsq : f ≫ g' = g ≫ f')
    {α : (H n).obj (op (mk a))} {β : (H n).obj (op (mk b))}
    (hαβ : (H n).map f.op α = (H n).map g.op β)
    {γ₀ : (H n).obj (op (mk c))} (hγ₀_b : (H n).map f'.op γ₀ = β)
    (hLift : ∀ d' : (H (n + 1)).obj (op (mk ((suspension s).app (op ⦋0⦌) a))),
      (H (n + 1)).map (mapSusp (s := s) f).op d' =
        zeroElem hPt hColim (hCoprod (n + 1)) ((suspension s).app (op ⦋0⦌) x) →
      ∃ u' : (H (n + 1)).obj (op (mk ((suspension s).app (op ⦋0⦌) c))),
        (H (n + 1)).map (mapSusp (s := s) g').op u' = d' ∧
        (H (n + 1)).map (mapSusp (s := s) f').op u' =
          zeroElem hPt hColim (hCoprod (n + 1)) ((suspension s).app (op ⦋0⦌) b)) :
    ∃ γ : (H n).obj (op (mk c)), (H n).map g'.op γ = α ∧ (H n).map f'.op γ = β := by
  have hsx := isSuspensionSquare_suspension hs x
  have hsa := isSuspensionSquare_suspension hs a
  have hsb := isSuspensionSquare_suspension hs b
  have hsc := isSuspensionSquare_suspension hs c
  obtain ⟨γ', hγ'_a, hγ'_b⟩ := group_chase
    (suspensionRawGroup hPt hColim (hCoprod (n + 1)) hsx)
    (suspensionRawGroup hPt hColim (hCoprod (n + 1)) hsa)
    (suspensionRawGroup hPt hColim (hCoprod (n + 1)) hsb)
    (suspensionRawGroup hPt hColim (hCoprod (n + 1)) hsc)
    ((H (n + 1)).map (mapSusp (s := s) f).op)
    ((H (n + 1)).map (mapSusp (s := s) g).op)
    ((H (n + 1)).map (mapSusp (s := s) g').op)
    ((H (n + 1)).map (mapSusp (s := s) f').op)
    (suspensionMul_map.{u, v, w} hColim (hCoprod (n + 1)) hsa hsx (hasSquareMap_suspension hs f))
    (suspensionMul_map.{u, v, w} hColim (hCoprod (n + 1)) hsc hsa (hasSquareMap_suspension hs g'))
    (suspensionMul_map.{u, v, w} hColim (hCoprod (n + 1)) hsc hsb (hasSquareMap_suspension hs f'))
    (fun z ↦ by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        ← mapSusp_comp, ← mapSusp_comp, hsq])
    (α := suspensionEquiv H δ n a α) (β := suspensionEquiv H δ n b β)
    (by rw [← suspensionEquiv_naturality H δ n f α, ← suspensionEquiv_naturality H δ n g β, hαβ])
    (γ₀ := suspensionEquiv H δ n c γ₀)
    (by rw [← suspensionEquiv_naturality H δ n f' γ₀, hγ₀_b])
    hLift
  refine ⟨(suspensionEquiv H δ n c).symm γ', ?_, ?_⟩
  · apply (suspensionEquiv H δ n a).injective
    rw [suspensionEquiv_naturality H δ n g', Equiv.apply_symm_apply]
    exact hγ'_a
  · apply (suspensionEquiv H δ n b).injective
    rw [suspensionEquiv_naturality H δ n f', Equiv.apply_symm_apply]
    exact hγ'_b

/-- **Higher Algebra, Remark 1.4.1.9 (Mayer–Vietoris / pushout amalgamation).**
In a pointed quasicategory admitting small colimits, every functor `H n` of a cohomology theory
sends every pushout square to a weak pullback square of sets. -/
public theorem cohomology_pushout_amalgamation
    (hPt : IsPointed C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max v u} C)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type w)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective
        (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (hExact : ∀ n : ℤ, ExactOnCofiber.{max v u, w} (H n))
    (n : ℤ)
    {σ : (Δ[1] : SSet.{max v u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hσ : IsPushoutSquare σ) (hsides : IsSquareWithSides σ xa xb ac bc)
    (α : (H n).obj (op (mk a))) (β : (H n).obj (op (mk b)))
    (hαβ : (H n).map (homMk xa).op α = (H n).map (homMk xb).op β) :
    ∃ γ : (H n).obj (op (mk c)),
      (H n).map (homMk ac).op γ = α ∧ (H n).map (homMk bc).op γ = β := by
  have hPush : AdmitsPushouts C := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{max v u}) := LocalMorphismClasses.small_horn20
    exact fun p ↦ hColim p
  have hCofiber := hasCofiber_of_admitsPushouts hPt hPush
  let f : mk x ⟶ mk a := homMk xa
  let g : mk x ⟶ mk b := homMk xb
  let g' : mk a ⟶ mk c := homMk ac
  let f' : mk b ⟶ mk c := homMk bc
  have hf : Represents (squareTopEdge σ) f := ⟨xa, hsides.left, rfl⟩
  have hg : Represents (squareLeftEdge σ) g := ⟨xb, hsides.top, rfl⟩
  have hg' : Represents (squareRightEdge σ) g' := ⟨ac, hsides.bottom, rfl⟩
  have hf' : Represents (squareBottomEdge σ) f' := ⟨bc, hsides.right, rfl⟩
  obtain ⟨E, q, K, M, hK, hM, hMK⟩ :=
    exists_pasted_cofiberSequences hCofiber hσ hf hg hg' hf'
  obtain ⟨γ₀, hγ₀_b⟩ :=
    cohomology_lift_from_bottom hPt hColim hCofiber hs H δ hCoprod hExact n hK hM hMK α β hαβ
  exact cohomology_chase_step hPt hColim hs H δ hCoprod n (Represents.comp_eq_comp hf hg' hg hf')
    hαβ hγ₀_b (cohomology_lift_kernel_element hPt hColim hs H δ hCoprod hExact n hK hM)

/-- **Higher Algebra, Corollary 1.4.1.10.**
If `C` is a presentable pointed quasicategory generated under small colimits by compact objects
which are cogroup objects of `hC`, then every functor `H n` of a cohomology theory on `C` is
representable by an object of `C`. -/
public theorem exists_bijective_cohomologyTheory
    (hPres : IsPresentableQuasicategory.{u, max v u} C) (hPt : IsPointed C)
    (hGen : GeneratesUnderSmallColimits.{u, max v u}
      {x : C _⦋0⦌ | IsCompactObject.{max v u, u} x ∧
        ∃ _ : ∀ Z : C.HomotopyCategory, Group (mk x ⟶ Z),
          ∀ ⦃Z Z' : C.HomotopyCategory⦄ (f g : mk x ⟶ Z) (h : Z ⟶ Z'),
            (f * g) ≫ h = (f ≫ h) * (g ≫ h)})
    {s : C ⟶ (ihom ((Δ[1] : SSet.{max v u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    (H : ℤ → C.HomotopyCategoryᵒᵖ ⥤ Type u)
    (δ : ∀ n : ℤ, H n ≅ (SSet.mapHomotopyCategory (suspension s)).op ⋙ H (n + 1))
    (hCoprod : ∀ (n : ℤ) (I : Type u)
      (c : simplicialRightCone (nerve (Discrete (ULift.{v} I))) ⟶ C), IsColimitDiagram c →
      Function.Bijective
        (fun x : (H n).obj (op (mk (colimitConeApex c))) ↦
          fun i : I ↦ (H n).map (homMk (colimitConeLeg c (discreteVertex (ULift.up i)))).op x))
    (hExact : ∀ n : ℤ, ExactOnCofiber.{max v u, u} (H n))
    (n : ℤ) :
    ∃ (E : C _⦋0⦌) (η : (H n).obj (op (mk E))),
      ∀ Y : C.HomotopyCategory, Function.Bijective (fun f : Y ⟶ mk E ↦ (H n).map f.op η) := by
  let S₀ : Set (C _⦋0⦌) :=
    {x : C _⦋0⦌ | IsCompactObject.{max v u, u} x ∧
      ∃ _ : ∀ Z : C.HomotopyCategory, Group (mk x ⟶ Z),
        ∀ ⦃Z Z' : C.HomotopyCategory⦄ (f g : mk x ⟶ Z) (h : Z ⟶ Z'),
          (f * g) ≫ h = (f ≫ h) * (g ≫ h)}
  obtain ⟨A, S, hSmem, hSgen⟩ :=
    HigherAlgebra.Presentable.exists_small_generating_family_of_compact C hPres.1 S₀
      (fun _ hx ↦ hx.1) hGen
  obtain ⟨X, η, hη⟩ := (exists_bijective_iff hPres S (fun a ↦ (hSmem a).2)
    (fun a ↦ (hSmem a).1) hSgen (H n)).2
    ⟨fun I q hq ↦ hCoprod n I q hq,
     fun hσ hsides α β hαβ ↦
      cohomology_pushout_amalgamation hPt hPres.2 hs H δ hCoprod hExact n hσ hsides α β hαβ⟩
  induction X using SSet.HomotopyCategory.rec with | _ E
  exact ⟨E, η, hη⟩

end PushoutAmalgamation

end HigherAlgebra.BrownRepresentability
