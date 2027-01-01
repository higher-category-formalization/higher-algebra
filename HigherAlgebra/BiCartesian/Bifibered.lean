module

public import HigherAlgebra.BiCartesian.SimplicialStructure
public import HigherAlgebra.MarkedSimplicialSet.Cofibrations
public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
public import HigherAlgebra.MarkedSimplicialSet.Tensor
public import HigherAlgebra.SimplicialCategory.LocalEquivalences
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
import HigherToposTheory.Appendix.TerminalExtension
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.MarkedOpposite
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCore
import LeanFormalizations.Quasicategories.EquivalenceCoreKan

/-!
# Bifibered doubly marked simplicial sets and marked anodyne localization

We define the forgetful functors from `DoublyMarkedOver S` to singly marked simplicial sets over
`S`, characterize `S`-bifibered objects (`IsBifibered`) as the local objects with respect to the
images of marked anodyne and left marked anodyne generators (`isLocal_iff_isBifibered`), and prove
that those generators induce trivial Kan fibrations on mapping spaces into bifibered objects.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MorphismProperty Opposite SSet
open HigherAlgebra (MarkedOver)
open HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsCartesianEdge IsCartesianFibration IsCocartesianEdge
  IsCocartesianFibration MarkedSSet MarkedSSetOver)
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (kanComplex_equivalenceCore)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.BiCartesian.DoublyMarkedOver

variable {S : SSet.{u}}

/-! ### Forgetful functors to marked simplicial sets and bifibered objects -/

/-- Forget the second marking, landing in `MarkedSSetOver S`. -/
def forgetCocart : DoublyMarkedOver S ⥤ MarkedSSetOver S where
  obj X := MarkedSSetOver.mk ⟨X.left.obj, X.left.cart, X.left.const_mem_cart⟩ X.baseMap
  map f := Over.homMk ⟨f.left.hom, fun h ↦ f.left.map_mem_cart h⟩
    (MarkedSSet.hom_ext (baseMap_comp f))

/-- Forget the first marking, landing in `MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))`. -/
def forgetCart :
    DoublyMarkedOver S ⥤ MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)) where
  obj X := ⟨MarkedSSetOver.mk ⟨X.left.obj, X.left.cocart, X.left.const_mem_cocart⟩ X.baseMap,
    fun _ _ ↦ trivial⟩
  map f := ObjectProperty.homMk (Over.homMk ⟨f.left.hom, fun h ↦ f.left.map_mem_cocart h⟩
    (MarkedSSet.hom_ext (baseMap_comp f)))

/-- Left adjoint to `forgetCocart`, adding only degenerate edges in the second marking. -/
def leftCart : MarkedSSetOver S ⥤ DoublyMarkedOver S where
  obj X := Over.mk (f := (⟨X.hom.hom, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨X.left.obj, X.left.marked, {e | ∃ x : X.left.obj _⦋0⦌, e = SSet.const x},
      X.left.const_mem, fun x ↦ ⟨x, rfl⟩⟩ ⟶ DoublyMarkedSSet.sharpSharp.obj S))
  map f := homMk f.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f))
    (fun h ↦ f.left.map_mem h)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, SSet.const_comp x f.left.hom⟩)

/-- Left adjoint to `forgetCart`, adding only degenerate edges in the first marking. -/
def leftCocart :
    MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)) ⥤ DoublyMarkedOver S where
  obj X := Over.mk (f := (⟨X.obj.hom.hom, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨X.obj.left.obj, {e | ∃ x : X.obj.left.obj _⦋0⦌, e = SSet.const x}, X.obj.left.marked,
      fun x ↦ ⟨x, rfl⟩, X.obj.left.const_mem⟩ ⟶ DoublyMarkedSSet.sharpSharp.obj S))
  map f := homMk f.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f.hom))
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, SSet.const_comp x f.hom.left.hom⟩)
    (fun h ↦ f.hom.left.map_mem h)

/-- `leftCart ⊣ forgetCocart`. -/
def leftCartAdjunction : leftCart (S := S) ⊣ forgetCocart (S := S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := Over.homMk ⟨f.left.hom, fun h ↦ f.left.map_mem_cart h⟩
            (MarkedSSet.hom_ext (baseMap_comp f))
          invFun g := homMk g.left.hom (congrArg MarkedSSet.Hom.hom (Over.w g))
            (fun h ↦ g.left.map_mem h)
            (by
              rintro _ ⟨x, rfl⟩
              change SSet.const x ≫ g.left.hom ∈ Y.left.cocart
              rw [SSet.const_comp]
              exact Y.left.const_mem_cocart _)
          left_inv _ := hom_ext rfl
          right_inv _ := Over.OverMorphism.ext (MarkedSSet.hom_ext rfl) } }

/-- `leftCocart ⊣ forgetCart`. -/
def leftCocartAdjunction : leftCocart (S := S) ⊣ forgetCart (S := S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ObjectProperty.homMk (Over.homMk ⟨f.left.hom, fun h ↦ f.left.map_mem_cocart h⟩
            (MarkedSSet.hom_ext (baseMap_comp f)))
          invFun g := homMk g.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w g.hom))
            (by
              rintro _ ⟨x, rfl⟩
              change SSet.const x ≫ g.hom.left.hom ∈ Y.left.cart
              rw [SSet.const_comp]
              exact Y.left.const_mem_cart _)
            (fun h ↦ g.hom.left.map_mem h)
          left_inv _ := hom_ext rfl
          right_inv _ := MarkedOver.hom_ext rfl } }

/-- Right adjoint to `forgetCocart` adding all edges to the second marking. -/
def rightCart : MarkedSSetOver S ⥤ DoublyMarkedOver S where
  obj X := Over.mk (f := (⟨X.hom.hom, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨X.left.obj, X.left.marked, Set.univ, X.left.const_mem, fun _ ↦ trivial⟩ ⟶
    DoublyMarkedSSet.sharpSharp.obj S))
  map f := homMk f.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f))
    (fun h ↦ f.left.map_mem h) (fun _ ↦ trivial)

/-- `forgetCocart ⊣ rightCart`. -/
def forgetCocartAdjunction : forgetCocart (S := S) ⊣ rightCart (S := S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := homMk f.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f))
            (fun h ↦ f.left.map_mem h) (fun _ ↦ trivial)
          invFun g := Over.homMk ⟨g.left.hom, fun h ↦ g.left.map_mem_cart h⟩
            (MarkedSSet.hom_ext (baseMap_comp g))
          left_inv _ := Over.OverMorphism.ext (MarkedSSet.hom_ext rfl)
          right_inv _ := hom_ext rfl } }

/-- Right adjoint to `forgetCart` adding all edges to the first marking. -/
def rightCocart :
    MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)) ⥤ DoublyMarkedOver S where
  obj X := Over.mk (f := (⟨X.obj.hom.hom, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨X.obj.left.obj, Set.univ, X.obj.left.marked, fun _ ↦ trivial, X.obj.left.const_mem⟩ ⟶
    DoublyMarkedSSet.sharpSharp.obj S))
  map f := homMk f.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f.hom))
    (fun _ ↦ trivial) (fun h ↦ f.hom.left.map_mem h)

/-- `forgetCart ⊣ rightCocart`. -/
def forgetCartAdjunction : forgetCart (S := S) ⊣ rightCocart (S := S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := homMk f.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w f.hom))
            (fun _ ↦ trivial) (fun h ↦ f.hom.left.map_mem h)
          invFun g := ObjectProperty.homMk
            (Over.homMk ⟨g.left.hom, fun h ↦ g.left.map_mem_cocart h⟩
              (MarkedSSet.hom_ext (baseMap_comp g)))
          left_inv _ := MarkedOver.hom_ext rfl
          right_inv _ := hom_ext rfl } }

/-- An object `Z` of `DoublyMarkedOver S` is `S`-bifibered if its structure map is both a Cartesian
and a coCartesian fibration, with its two markings equal to the Cartesian and coCartesian edges. -/
def IsBifibered (Z : DoublyMarkedOver S) : Prop :=
  IsCartesianFibration Z.baseMap ∧ IsCocartesianFibration Z.baseMap ∧
    Z.left.cart = {e | IsCartesianEdge Z.baseMap e} ∧
    Z.left.cocart = {e | IsCocartesianEdge Z.baseMap e}

/-- Over a degenerate edge of the base, a Cartesian edge of a biCartesian fibration is coCartesian. -/
theorem isCocartesianEdge_of_isCartesianEdge_const {Z : SSet.{u}} {q : Z ⟶ S}
    (hq_cart : IsCartesianFibration q) (hq_cocart : IsCocartesianFibration q)
    {s : S _⦋0⦌} {u : (Δ[1] : SSet.{u}) ⟶ Z} (hu : u ≫ q = SSet.const s)
    (hcart : IsCartesianEdge q u) : IsCocartesianEdge q u := by
  have : InnerFibration q := hq_cart.innerFibration
  let pb := IsPullback.of_hasPullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let Zs := pullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let ι : Zs ⟶ Z := pullback.fst q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let ps : Zs ⟶ Δ[0] := pullback.snd q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have : InnerFibration ps := (innerFibration_iff _).2
    (innerFibrations.of_isPullback pb (mem_innerFibrations q))
  have : Zs.Quasicategory := quasicategory_of_innerFibration ps
  let u₀ : (Δ[1] : SSet.{u}) ⟶ Zs := pb.lift u (stdSimplex.isTerminalObj₀.from Δ[1]) (by
    rw [hu, SSet.comp_const])
  have hu₀_ι : u₀ ≫ ι = u := pb.lift_fst _ _ _
  have hcart₀ : IsCartesianEdge ps u₀ :=
    HigherToposTheory.isCartesianEdge_of_isPullback pb u₀ (hu₀_ι.symm ▸ hcart)
  have hinv₀ : Nonempty (Edge.mk' (SSet.yonedaEquiv u₀)).InvStruct := by
    apply LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map ps
    · rw [Edge.mk'_edge, Equiv.symm_apply_apply]
      exact (HigherToposTheory.isCartesianEdge_iff_shared _ _).1 hcart₀
    · refine ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm 0)).ofEq ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hmem : SSet.yonedaEquiv u₀ ∈ (equivalenceCore Zs).obj (op ⦋1⦌) :=
    edge_mem_equivalenceCore_iff.2 hinv₀
  let K : SSet.{u} := (equivalenceCore Zs : SSet.{u})
  have : K.KanComplex := kanComplex_equivalenceCore Zs
  have : K.op.KanComplex := inferInstance
  have hlma : leftMarkedAnodyne (flatToSharp.app K) := by
    have h1 : markedAnodyne (flatToSharp.app K.op) := markedAnodyne_flatToSharp K.op
    have e : Arrow.mk (oppositeFunctor.map (flatToSharp.app K)) ≅ Arrow.mk (flatToSharp.app K.op) :=
      Arrow.isoMk (MarkedSSet.flatOppositeIso K) (MarkedSSet.sharpOppositeIso K)
        (MarkedSSet.hom_ext rfl)
    exact (markedAnodyne.arrow_mk_iso_iff e).2 h1
  let Z' : MarkedSSet.{u} := ⟨Z, {e | IsCocartesianEdge q e},
    fun x ↦ IsCartesianFibration.isCartesianEdge_const hq_cocart (opObjEquiv.symm x)⟩
  let q' : Z' ⟶ sharp.obj S := ⟨q, fun _ ↦ trivial⟩
  have hrlp : leftMarkedAnodyne.rlp q' := by
    refine (leftMarkedAnodyne_rlp_iff q').2 ⟨hq_cart.innerFibration, fun e ↦ ⟨fun h ↦ ⟨trivial, h⟩,
      fun h ↦ h.2⟩, fun x e _ hx ↦ ?_⟩
    obtain ⟨e', h1, h2, h3⟩ :=
      ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq_cocart).2
        e x hx.symm
    exact ⟨e', h3, h1, h2⟩
  have := hrlp (flatToSharp.app K) hlma
  let top : flat.obj K ⟶ Z' := ⟨(equivalenceCore Zs).ι ≫ ι, by
    rintro _ ⟨x, rfl⟩; rw [SSet.const_comp]; exact Z'.const_mem _⟩
  let bot : sharp.obj K ⟶ sharp.obj S := ⟨SSet.const s, fun _ ↦ trivial⟩
  have sq : CommSq top (flatToSharp.app K) q' bot := ⟨MarkedSSet.hom_ext (by
    change ((equivalenceCore Zs).ι ≫ ι) ≫ q = SSet.const s
    rw [Category.assoc, pb.w, ← Category.assoc, SSet.comp_const])⟩
  have hl : sq.lift.hom = (equivalenceCore Zs).ι ≫ ι :=
    (Category.id_comp _).symm.trans (congrArg MarkedSSet.Hom.hom sq.fac_left)
  let uK : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv u₀, hmem⟩
  have huK : uK ≫ sq.lift.hom = u := by
    rw [hl, ← Category.assoc]
    have : uK ≫ (equivalenceCore Zs).ι = u₀ := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
    rw [this, hu₀_ι]
  rw [← huK]
  exact sq.lift.map_mem (show uK ∈ (sharp.obj K).marked from trivial)

/-- Over a degenerate edge of the base, a coCartesian edge of a biCartesian fibration is Cartesian. -/
theorem isCartesianEdge_of_isCocartesianEdge_const {Z : SSet.{u}} {q : Z ⟶ S}
    (hq_cart : IsCartesianFibration q) (hq_cocart : IsCocartesianFibration q)
    {s : S _⦋0⦌} {u : (Δ[1] : SSet.{u}) ⟶ Z} (hu : u ≫ q = SSet.const s)
    (hcocart : IsCocartesianEdge q u) : IsCartesianEdge q u := by
  have hq_cart_op : IsCocartesianFibration (opFunctor.map q) := by
    change IsCartesianFibration (opFunctor.map (opFunctor.map q))
    have pb : IsPullback (opFunctorCompOpFunctorIso.hom.app Z)
        (opFunctor.map (opFunctor.map q)) q (opFunctorCompOpFunctorIso.hom.app S) :=
      IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality q).symm⟩
    exact HigherToposTheory.isCartesianFibration_of_isPullback pb hq_cart
  have hu_op : LeanFormalizations.Quasicategories.opEdgeMap u ≫ opFunctor.map q =
      SSet.const (opObjEquiv.symm s) := by
    rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp, hu]
    apply SSet.yonedaEquiv.injective
    rw [LeanFormalizations.Quasicategories.opEdgeMap,
      LeanFormalizations.Quasicategories.yonedaEquiv_map_op,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) (z := s),
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) (z := opObjEquiv.symm s),
      stdSimplex.yonedaEquiv_σ_comp, stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    have hσ : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
        SimplexCategory.σ (0 : Fin 1) := by
      ext x; fin_cases x <;> rfl
    exact (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ opObjEquiv.symm (S.map f.op s)) hσ).symm
  have h := isCocartesianEdge_of_isCartesianEdge_const hq_cocart hq_cart_op hu_op hcocart
  exact (HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op q u).2 h

/-! ### Characterization of local objects and trivial Kan fibrations -/

/-- The terminal object `(S, Set.univ, Set.univ)` over `S`. -/
def baseObj : DoublyMarkedOver S :=
  Over.mk (𝟙 (DoublyMarkedSSet.sharpSharp.obj S))

noncomputable def isTerminalBaseObj : IsTerminal (baseObj (S := S)) :=
  Over.mkIdTerminal

theorem rlp_markedAnodyne_forgetCocart_iff (Z : DoublyMarkedOver S) :
    markedAnodyne.rlp (forgetCocart.obj Z).hom ↔
      IsCartesianFibration Z.baseMap ∧ Z.left.cart = {e | IsCartesianEdge Z.baseMap e} := by
  rw [rlp_markedAnodyne_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hm : Z.left.cart = {e | IsCartesianEdge Z.baseMap e} := by
      ext e
      exact (h2 e).trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
    refine ⟨⟨h1, fun e y hy ↦ ?_⟩, hm⟩
    obtain ⟨e', he', h4, h5⟩ := h3 y e trivial hy.symm
    exact ⟨e', h4, h5, by change e' ∈ Z.left.cart at he'; rwa [hm] at he'⟩
  · rintro ⟨⟨h1, h3⟩, hm⟩
    refine ⟨h1, fun e ↦ ?_, fun y e _ hy ↦ ?_⟩
    · change e ∈ Z.left.cart ↔ _
      rw [hm]; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    · obtain ⟨e', h4, h5, he'⟩ := h3 e y hy.symm
      exact ⟨e', by change e' ∈ Z.left.cart; rwa [hm], h4, h5⟩

theorem isLocal_iff_isBifibered [HasTerminal (DoublyMarkedOver S)]
    {G₁ : MorphismProperty MarkedSSet.{u}} (hG₁ : G₁.rlp = markedAnodyne.{u}.rlp)
    {G₂ : MorphismProperty MarkedSSet.{u}} (hG₂ : G₂.rlp = leftMarkedAnodyne.{u}.rlp)
    {Z : DoublyMarkedOver S} :
    IsLocal
      ((MorphismProperty.ofHoms fun f : (G₁.inverseImage (Over.forget (sharp.obj S))).toSet ↦
          leftCart.map f.1.hom) ⊔
        (MorphismProperty.ofHoms fun f :
          (G₂.inverseImage (MarkedOver.forgetBase
            (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)))).toSet ↦ leftCocart.map f.1.hom)) Z ↔
      IsBifibered Z := by
  let G₁' := G₁.inverseImage (Over.forget (sharp.obj S))
  let G₂' := G₂.inverseImage (MarkedOver.forgetBase (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)))
  let J : MorphismProperty (DoublyMarkedOver S) :=
    (MorphismProperty.ofHoms fun f : G₁'.toSet ↦ leftCart.map f.1.hom) ⊔
      (MorphismProperty.ofHoms fun f : G₂'.toSet ↦ leftCocart.map f.1.hom)
  change IsLocal J Z ↔ IsBifibered Z
  have hterm : (isTerminalBaseObj.from Z).left.hom = Z.baseMap :=
    (Category.comp_id _).symm.trans (baseMap_comp (isTerminalBaseObj.from Z))
  have hbase : ∀ (A B : DoublyMarkedOver S) (i : A ⟶ B),
      HasLiftingProperty i (terminal.from Z) ↔ HasLiftingProperty i (isTerminalBaseObj.from Z) :=
    fun _ _ i ↦ HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_of_isTerminal i _ _
      terminalIsTerminal isTerminalBaseObj
  have hJ1 : (MorphismProperty.ofHoms fun f : G₁'.toSet ↦ leftCart.map f.1.hom).rlp
      (terminal.from Z) ↔ markedAnodyne.rlp (forgetCocart.obj Z).hom := by
    constructor
    · intro h
      rw [← hG₁]
      intro A B i hi
      refine ⟨fun {f g} sq ↦ ?_⟩
      let A' : MarkedSSetOver S := Over.mk (i ≫ g)
      let B' : MarkedSSetOver S := Over.mk g
      let i' : A' ⟶ B' := Over.homMk i rfl
      have hi' : G₁' i' := hi
      let idx : G₁'.toSet := ⟨Arrow.mk i', hi'⟩
      have hli : HasLiftingProperty (leftCart.map i') (terminal.from Z) :=
        h (leftCart.map i') (MorphismProperty.ofHoms.mk idx)
      rw [hbase, leftCartAdjunction.hasLiftingProperty_iff] at hli
      have sq' : CommSq (Over.homMk f sq.w : A' ⟶ forgetCocart.obj Z)
          i' (forgetCocart.map (isTerminalBaseObj.from Z))
          (Over.homMk g (Category.comp_id g) : B' ⟶ forgetCocart.obj baseObj) :=
        ⟨Over.OverMorphism.ext (MarkedSSet.hom_ext (by
          change f.hom ≫ (isTerminalBaseObj.from Z).left.hom = i.hom ≫ g.hom
          rw [hterm]
          exact congrArg MarkedSSet.Hom.hom sq.w))⟩
      exact ⟨⟨⟨sq'.lift.left, congrArg CommaMorphism.left sq'.fac_left,
        MarkedSSet.hom_ext (by
          have hfr := congrArg (fun k ↦ k.left.hom) sq'.fac_right
          change sq'.lift.left.hom ≫ (isTerminalBaseObj.from Z).left.hom = g.hom at hfr
          rwa [hterm] at hfr)⟩⟩⟩
    · intro h
      rw [← hG₁] at h
      rintro _ _ _ ⟨⟨⟨A, B, i⟩, hi⟩⟩
      rw [hbase, leftCartAdjunction.hasLiftingProperty_iff]
      refine ⟨fun {f g} sq ↦ ?_⟩
      have := h i.left hi
      have hg_hom : g.left.hom = B.hom.hom := by
        have h0 := congrArg MarkedSSet.Hom.hom (Over.w g)
        exact (Category.comp_id g.left.hom).symm.trans h0
      have sq' : CommSq f.left i.left (forgetCocart.obj Z).hom B.hom :=
        ⟨(Over.w f).trans (Over.w i).symm⟩
      refine ⟨⟨⟨Over.homMk sq'.lift sq'.fac_right,
        Over.OverMorphism.ext sq'.fac_left,
        Over.OverMorphism.ext (MarkedSSet.hom_ext (by
          have h1 := congrArg MarkedSSet.Hom.hom sq'.fac_right
          have h2 : (sq'.lift ≫ (forgetCocart.map (isTerminalBaseObj.from Z)).left).hom =
              sq'.lift.hom ≫ Z.baseMap := congrArg (sq'.lift.hom ≫ ·) hterm
          exact h2.trans (h1.trans hg_hom.symm)))⟩⟩⟩
  have hJ2 : (MorphismProperty.ofHoms fun f : G₂'.toSet ↦ leftCocart.map f.1.hom).rlp
      (terminal.from Z) ↔ leftMarkedAnodyne.rlp (forgetCart.obj Z).obj.hom := by
    constructor
    · intro h
      rw [← hG₂]
      intro A B i hi
      refine ⟨fun {f g} sq ↦ ?_⟩
      let A' : MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)) :=
        ⟨Over.mk (i ≫ g), fun _ _ ↦ trivial⟩
      let B' : MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S)) :=
        ⟨Over.mk g, fun _ _ ↦ trivial⟩
      let i' : A' ⟶ B' := ObjectProperty.homMk (Over.homMk i rfl)
      have hi' : G₂' i' := hi
      let idx : G₂'.toSet := ⟨Arrow.mk i', hi'⟩
      have hli : HasLiftingProperty (leftCocart.map i') (terminal.from Z) :=
        h (leftCocart.map i') (MorphismProperty.ofHoms.mk idx)
      rw [hbase, leftCocartAdjunction.hasLiftingProperty_iff] at hli
      have sq' : CommSq (ObjectProperty.homMk (Over.homMk f sq.w) : A' ⟶ forgetCart.obj Z)
          i' (forgetCart.map (isTerminalBaseObj.from Z))
          (ObjectProperty.homMk (Over.homMk g (Category.comp_id g)) : B' ⟶ forgetCart.obj baseObj) :=
        ⟨MarkedOver.hom_ext (by
          change f.hom ≫ (isTerminalBaseObj.from Z).left.hom = i.hom ≫ g.hom
          rw [hterm]
          exact congrArg MarkedSSet.Hom.hom sq.w)⟩
      exact ⟨⟨⟨sq'.lift.hom.left, congrArg (fun k ↦ k.hom.left) sq'.fac_left,
        MarkedSSet.hom_ext (by
          have hfr := congrArg (fun k ↦ k.hom.left.hom) sq'.fac_right
          change sq'.lift.hom.left.hom ≫ (isTerminalBaseObj.from Z).left.hom = g.hom at hfr
          rwa [hterm] at hfr)⟩⟩⟩
    · intro h
      rw [← hG₂] at h
      rintro _ _ _ ⟨⟨⟨A, B, i⟩, hi⟩⟩
      rw [hbase, leftCocartAdjunction.hasLiftingProperty_iff]
      refine ⟨fun {f g} sq ↦ ?_⟩
      have := h i.hom.left hi
      have hg_hom : g.hom.left.hom = B.obj.hom.hom := by
        have h0 := congrArg MarkedSSet.Hom.hom (Over.w g.hom)
        exact (Category.comp_id g.hom.left.hom).symm.trans h0
      have sq' : CommSq f.hom.left i.hom.left (forgetCart.obj Z).obj.hom B.obj.hom :=
        ⟨(Over.w f.hom).trans (Over.w i.hom).symm⟩
      refine ⟨⟨⟨ObjectProperty.homMk (Over.homMk sq'.lift sq'.fac_right),
        MarkedOver.hom_ext (congrArg MarkedSSet.Hom.hom sq'.fac_left),
        MarkedOver.hom_ext (by
          have h1 := congrArg MarkedSSet.Hom.hom sq'.fac_right
          have h2 : (sq'.lift ≫ (forgetCart.map (isTerminalBaseObj.from Z)).hom.left).hom =
              sq'.lift.hom ≫ Z.baseMap := congrArg (sq'.lift.hom ≫ ·) hterm
          exact h2.trans (h1.trans hg_hom.symm))⟩⟩⟩
  have hsup : IsLocal J Z ↔ markedAnodyne.rlp (forgetCocart.obj Z).hom ∧
      leftMarkedAnodyne.rlp (forgetCart.obj Z).obj.hom := by
    rw [← hJ1, ← hJ2, IsLocal]
    exact ⟨fun H ↦ ⟨fun _ _ i hi ↦ H i (Or.inl hi), fun _ _ i hi ↦ H i (Or.inr hi)⟩,
      fun H _ _ i hi ↦ hi.elim (H.1 i) (H.2 i)⟩
  rw [hsup]
  have hcocart_iff : leftMarkedAnodyne.rlp (forgetCart.obj Z).obj.hom ↔
      IsCocartesianFibration Z.baseMap ∧ Z.left.cocart = {e | IsCocartesianEdge Z.baseMap e} := by
    rw [leftMarkedAnodyne_rlp_iff,
      HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hm : Z.left.cocart = {e | IsCocartesianEdge Z.baseMap e} := by
        ext e
        exact (h2 e).trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
      refine ⟨⟨h1, fun e x hx ↦ ?_⟩, hm⟩
      obtain ⟨e', he', h4, h5⟩ := h3 x e trivial hx.symm
      exact ⟨e', h4, h5, by change e' ∈ Z.left.cocart at he'; rwa [hm] at he'⟩
    · rintro ⟨⟨h1, h3⟩, hm⟩
      refine ⟨h1, fun e ↦ ?_, fun x e _ hx ↦ ?_⟩
      · change e ∈ Z.left.cocart ↔ _
        rw [hm]; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
      · obtain ⟨e', h4, h5, he'⟩ := h3 e x hx.symm
        exact ⟨e', by change e' ∈ Z.left.cocart; rwa [hm], h4, h5⟩
  rw [rlp_markedAnodyne_forgetCocart_iff, hcocart_iff, IsBifibered]
  tauto

/-- Comparison isomorphism `(forgetCocart (X ⊗ K)).left ≅ (forgetCocart X).left ⊗ sharp K`. -/
def forgetCocartTensorIso (X : DoublyMarkedOver S) (K : SSet.{u}) :
    ((forgetCocart (S := S) ⋙ Over.forget (sharp.obj S)).obj (((tensor S).obj X).obj K)) ≅
      (forgetCocart.obj X).left ⊗ sharp.obj K where
  hom := ⟨𝟙 _, fun h ↦ ⟨h, trivial⟩⟩
  inv := ⟨𝟙 _, fun h ↦ h.1⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

/-- Comparison isomorphism `(forgetCart (X ⊗ K)).left ≅ (forgetCart X).left ⊗ sharp K`. -/
def forgetCartTensorIso (X : DoublyMarkedOver S) (K : SSet.{u}) :
    ((forgetCart (S := S) ⋙ MarkedOver.forgetBase (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))).obj
      (((tensor S).obj X).obj K)) ≅ (forgetCart.obj X).obj.left ⊗ sharp.obj K where
  hom := ⟨𝟙 _, fun h ↦ ⟨h, trivial⟩⟩
  inv := ⟨𝟙 _, fun h ↦ h.1⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
  inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _)

/-- For a marked anodyne map `i` over `S` and an `S`-bifibered object `Z`, `leftCart i` induces
a trivial Kan fibration on mapping spaces into `Z`. -/
theorem trivialKanFibration_precomp_leftCart [HasFiniteColimits (DoublyMarkedOver S)]
    [HasFiniteLimits (DoublyMarkedOver S)] {A B : MarkedSSetOver S} (i : A ⟶ B)
    (hi : markedAnodyne i.left) {Z : DoublyMarkedOver S} (hZ : IsBifibered Z) :
    HigherToposTheory.trivialKanFibrations (precomp (leftCart.map i) Z) := by
  rintro _ _ _ ⟨n⟩
  rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor S)]
  rw [HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_of_isTerminal _
    (terminal.from Z) (isTerminalBaseObj.from Z) terminalIsTerminal isTerminalBaseObj]
  let P := Functor.PushoutObjObj.ofHasPushout (tensor S) (leftCart.map i) (boundary.{u} n).ι
  have hL : (forgetCocart (S := S) ⋙ Over.forget (sharp.obj S)).IsLeftAdjoint := by
    have := (forgetCocartAdjunction (S := S)).isLeftAdjoint
    have := (Over.forgetAdjStar (sharp.obj S)).isLeftAdjoint
    infer_instance
  let F := forgetCocart (S := S) ⋙ Over.forget (sharp.obj S)
  let eAK := forgetCocartTensorIso (leftCart.obj A) (boundary.{u} n)
  let eBK := forgetCocartTensorIso (leftCart.obj B) (boundary.{u} n)
  let eAL := forgetCocartTensorIso (leftCart.obj A) Δ[n]
  let eBL := forgetCocartTensorIso (leftCart.obj B) Δ[n]
  let Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj i.left (sharp.map (boundary.{u} n).ι) :=
    { pt := F.obj P.pt
      inl := eBK.inv ≫ F.map P.inl
      inr := eAL.inv ≫ F.map P.inr
      isPushout := IsPushout.of_iso (P.isPushout.map F) eAK eBK eAL (Iso.refl _)
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (by
          change (F.map P.inl).hom = 𝟙 _ ≫ (F.map P.inl).hom; exact (Category.id_comp _).symm)))
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (by
          change (F.map P.inr).hom = 𝟙 _ ≫ (F.map P.inr).hom; exact (Category.id_comp _).symm)))
      ι := F.map P.ι ≫ eBL.hom
      inl_ι := MarkedSSet.hom_ext (by
        have h1 := congrArg (fun k ↦ k.left.hom) P.inl_ι
        change (𝟙 _ ≫ P.inl.left.hom) ≫ P.ι.left.hom ≫ 𝟙 _ = _ ◁ (boundary.{u} n).ι
        simp only [Category.id_comp, Category.comp_id]
        exact h1)
      inr_ι := MarkedSSet.hom_ext (by
        have h1 := congrArg (fun k ↦ k.left.hom) P.inr_ι
        change (𝟙 _ ≫ P.inr.left.hom) ≫ P.ι.left.hom ≫ 𝟙 _ = i.left.hom ▷ Δ[n]
        simp only [Category.id_comp, Category.comp_id]
        exact h1) }
  have hma : markedAnodyne Q.ι :=
    markedAnodyne_pushoutObjObj_ι hi ((MarkedSSet.cofibrations_iff _).2
      (inferInstanceAs (Mono (boundary.{u} n).ι))) Q
  have hZcart : markedAnodyne.rlp (forgetCocart.obj Z).hom :=
    (rlp_markedAnodyne_forgetCocart_iff Z).2 ⟨hZ.1, hZ.2.2.1⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq (F.map f) Q.ι (forgetCocart.obj Z).hom
      (eBL.inv ≫ F.map g ≫ (forgetCocart.obj baseObj).hom) :=
    ⟨MarkedSSet.hom_ext (by
      change f.left.hom ≫ Z.baseMap = (P.ι.left.hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ g.left.hom ≫ 𝟙 S
      simp only [Category.id_comp, Category.comp_id]
      have hg : g.left.hom = (((tensor S).obj (leftCart.obj B)).obj Δ[n]).baseMap :=
        (Category.comp_id g.left.hom).symm.trans (baseMap_comp g)
      exact (baseMap_comp f).trans
        ((baseMap_comp P.ι).symm.trans (congrArg (P.ι.left.hom ≫ ·) hg.symm)))⟩
  have : sq'.HasLift := (hZcart Q.ι hma).sq_hasLift sq'
  let lh : B.left.obj ⊗ Δ[n] ⟶ Z.left.obj := sq'.lift.hom
  have hlift_proj : lh ≫ Z.baseMap = fst B.left.obj Δ[n] ≫ B.hom.hom := by
    have h1 := congrArg MarkedSSet.Hom.hom sq'.fac_right
    have h2 : (eBL.inv ≫ F.map g ≫ (forgetCocart.obj baseObj).hom).hom =
        g.left.hom ≫ (baseObj (S := S)).baseMap := by
      change 𝟙 _ ≫ g.left.hom ≫ 𝟙 S = g.left.hom ≫ 𝟙 S; rw [Category.id_comp]
    exact h1.trans (h2.trans (baseMap_comp g))
  refine ⟨⟨⟨homMk lh hlift_proj
    (fun {e} he ↦ sq'.lift.map_mem ⟨he, trivial⟩)
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ B.left.obj ⊗ Δ[n] := e
      rcases he with ⟨b, hb⟩
      have hb' : e' ≫ fst B.left.obj Δ[n] = SSet.const b := hb
      have hcart : e' ≫ lh ∈ Z.left.cart :=
        sq'.lift.map_mem ⟨hb'.symm ▸ B.left.const_mem b, trivial⟩
      have hconst : (e' ≫ lh) ≫ Z.baseMap = SSet.const (B.hom.hom.app (op ⦋0⦌) b) := by
        rw [Category.assoc, hlift_proj, ← Category.assoc, hb', SSet.const_comp]
      rw [hZ.2.2.2]
      exact isCocartesianEdge_of_isCartesianEdge_const hZ.1 hZ.2.1 hconst
        (by rwa [hZ.2.2.1] at hcart)),
    hom_ext (by
      have h1 := congrArg MarkedSSet.Hom.hom sq'.fac_left
      change (P.ι.left.hom ≫ 𝟙 _) ≫ lh = f.left.hom at h1
      rwa [Category.comp_id] at h1),
    isTerminalBaseObj.hom_ext _ _⟩⟩⟩

/-- For a left marked anodyne map `i` over `S` and an `S`-bifibered object `Z`, `leftCocart i`
induces a trivial Kan fibration on mapping spaces into `Z`. -/
theorem trivialKanFibration_precomp_leftCocart [HasFiniteColimits (DoublyMarkedOver S)]
    [HasFiniteLimits (DoublyMarkedOver S)]
    {A B : MarkedOver (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))} (i : A ⟶ B)
    (hi : leftMarkedAnodyne i.hom.left) {Z : DoublyMarkedOver S} (hZ : IsBifibered Z) :
    HigherToposTheory.trivialKanFibrations (precomp (leftCocart.map i) Z) := by
  rintro _ _ _ ⟨n⟩
  rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor S)]
  rw [HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_of_isTerminal _
    (terminal.from Z) (isTerminalBaseObj.from Z) terminalIsTerminal isTerminalBaseObj]
  let P := Functor.PushoutObjObj.ofHasPushout (tensor S) (leftCocart.map i) (boundary.{u} n).ι
  have hL : (forgetCart (S := S) ⋙
      MarkedOver.forgetBase (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))).IsLeftAdjoint := by
    have := (forgetCartAdjunction (S := S)).isLeftAdjoint
    have := MarkedOver.forgetBase_isLeftAdjoint (S := S) (T := Set.univ) (fun _ ↦ trivial)
    infer_instance
  let F := forgetCart (S := S) ⋙ MarkedOver.forgetBase (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ S))
  let eAK := forgetCartTensorIso (leftCocart.obj A) (boundary.{u} n)
  let eBK := forgetCartTensorIso (leftCocart.obj B) (boundary.{u} n)
  let eAL := forgetCartTensorIso (leftCocart.obj A) Δ[n]
  let eBL := forgetCartTensorIso (leftCocart.obj B) Δ[n]
  let Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj i.hom.left (sharp.map (boundary.{u} n).ι) :=
    { pt := F.obj P.pt
      inl := eBK.inv ≫ F.map P.inl
      inr := eAL.inv ≫ F.map P.inr
      isPushout := IsPushout.of_iso (P.isPushout.map F) eAK eBK eAL (Iso.refl _)
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (by
          change (F.map P.inl).hom = 𝟙 _ ≫ (F.map P.inl).hom; exact (Category.id_comp _).symm)))
        (MarkedSSet.hom_ext ((Category.comp_id _).trans (by
          change (F.map P.inr).hom = 𝟙 _ ≫ (F.map P.inr).hom; exact (Category.id_comp _).symm)))
      ι := F.map P.ι ≫ eBL.hom
      inl_ι := MarkedSSet.hom_ext (by
        have h1 := congrArg (fun k ↦ k.left.hom) P.inl_ι
        change (𝟙 _ ≫ P.inl.left.hom) ≫ P.ι.left.hom ≫ 𝟙 _ = _ ◁ (boundary.{u} n).ι
        simp only [Category.id_comp, Category.comp_id]
        exact h1)
      inr_ι := MarkedSSet.hom_ext (by
        have h1 := congrArg (fun k ↦ k.left.hom) P.inr_ι
        change (𝟙 _ ≫ P.inr.left.hom) ≫ P.ι.left.hom ≫ 𝟙 _ = i.hom.left.hom ▷ Δ[n]
        simp only [Category.id_comp, Category.comp_id]
        exact h1) }
  have hlma : leftMarkedAnodyne Q.ι :=
    leftMarkedAnodyne_pushoutObjObj hi ((MarkedSSet.cofibrations_iff _).2
      (inferInstanceAs (Mono (boundary.{u} n).ι))) Q
  have hZcocart : leftMarkedAnodyne.rlp (forgetCart.obj Z).obj.hom := by
    rw [leftMarkedAnodyne_rlp_iff]
    refine ⟨hZ.1.innerFibration, fun e ↦ ?_, fun x e _ hx ↦ ?_⟩
    · change e ∈ Z.left.cocart ↔ _
      rw [hZ.2.2.2]; exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    · obtain ⟨e', h1, h2, h3⟩ :=
        ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hZ.2.1).2
          e x hx.symm
      exact ⟨e', by change e' ∈ Z.left.cocart; rwa [hZ.2.2.2], h1, h2⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq (F.map f) Q.ι (forgetCart.obj Z).obj.hom
      (eBL.inv ≫ F.map g ≫ (forgetCart.obj baseObj).obj.hom) :=
    ⟨MarkedSSet.hom_ext (by
      change f.left.hom ≫ Z.baseMap = (P.ι.left.hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ g.left.hom ≫ 𝟙 S
      simp only [Category.id_comp, Category.comp_id]
      have hg : g.left.hom = (((tensor S).obj (leftCocart.obj B)).obj Δ[n]).baseMap :=
        (Category.comp_id g.left.hom).symm.trans (baseMap_comp g)
      exact (baseMap_comp f).trans
        ((baseMap_comp P.ι).symm.trans (congrArg (P.ι.left.hom ≫ ·) hg.symm)))⟩
  have : sq'.HasLift := (hZcocart Q.ι hlma).sq_hasLift sq'
  let lh : B.obj.left.obj ⊗ Δ[n] ⟶ Z.left.obj := sq'.lift.hom
  have hlift_proj : lh ≫ Z.baseMap = fst B.obj.left.obj Δ[n] ≫ B.obj.hom.hom := by
    have h1 := congrArg MarkedSSet.Hom.hom sq'.fac_right
    have h2 : (eBL.inv ≫ F.map g ≫ (forgetCart.obj baseObj).obj.hom).hom =
        g.left.hom ≫ (baseObj (S := S)).baseMap := by
      change 𝟙 _ ≫ g.left.hom ≫ 𝟙 S = g.left.hom ≫ 𝟙 S; rw [Category.id_comp]
    exact h1.trans (h2.trans (baseMap_comp g))
  refine ⟨⟨⟨homMk lh hlift_proj
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ B.obj.left.obj ⊗ Δ[n] := e
      rcases he with ⟨b, hb⟩
      have hb' : e' ≫ fst B.obj.left.obj Δ[n] = SSet.const b := hb
      have hcocart : e' ≫ lh ∈ Z.left.cocart :=
        sq'.lift.map_mem ⟨hb'.symm ▸ B.obj.left.const_mem b, trivial⟩
      have hconst : (e' ≫ lh) ≫ Z.baseMap =
          SSet.const (B.obj.hom.hom.app (op ⦋0⦌) b) := by
        rw [Category.assoc, hlift_proj, ← Category.assoc, hb', SSet.const_comp]
      rw [hZ.2.2.1]
      exact isCartesianEdge_of_isCocartesianEdge_const hZ.1 hZ.2.1 hconst
        (by rwa [hZ.2.2.2] at hcocart))
    (fun {e} he ↦ sq'.lift.map_mem ⟨he, trivial⟩),
    hom_ext (by
      have h1 := congrArg MarkedSSet.Hom.hom sq'.fac_left
      change (P.ι.left.hom ≫ 𝟙 _) ≫ lh = f.left.hom at h1
      rwa [Category.comp_id] at h1),
    isTerminalBaseObj.hom_ext _ _⟩⟩⟩

end HigherAlgebra.BiCartesian.DoublyMarkedOver
