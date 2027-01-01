module

public import HigherAlgebra.BiCartesian.DoublyMarked
public import HigherAlgebra.SimplicialCategory.Cotensor
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Simplicial enrichment, tensors, and cotensors on doubly marked simplicial sets over a base

We endow `DoublyMarkedOver S` with its simplicial tensor `X ⊗ K`, simplicial mapping spaces
`Map(X, Y)`, and cotensors `Z ^ K`, assembling them into `SimplicialTensorCotensor`
(`DoublyMarkedOver.tensorCotensor`). We also prove that pushout tensors of cofibrations with
monomorphisms of simplicial sets are cofibrations (`cofibrations_pushoutObjObj`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (SimplicialTensorCotensor)
open scoped Simplicial

universe u

namespace HigherAlgebra.BiCartesian.DoublyMarkedOver

variable {S : SSet.{u}}

/-! ### Simplicial tensor, enrichment, and cotensor -/

/-- The tensor object `X ⊗ K = (X × K, fst⁻¹(E), fst⁻¹(E'))` over `S`. -/
abbrev tensorObj (X : DoublyMarkedOver S) (K : SSet.{u}) : DoublyMarkedOver S :=
  Over.mk (f := (⟨fst X.left.obj K ≫ X.baseMap, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨X.left.obj ⊗ K,
      {e | e ≫ fst X.left.obj K ∈ X.left.cart},
      {e | e ≫ fst X.left.obj K ∈ X.left.cocart},
      fun x ↦ show SSet.const x ≫ fst X.left.obj K ∈ X.left.cart by
        rw [SSet.const_comp]; exact X.left.const_mem_cart _,
      fun x ↦ show SSet.const x ≫ fst X.left.obj K ∈ X.left.cocart by
        rw [SSet.const_comp]; exact X.left.const_mem_cocart _⟩ ⟶
    DoublyMarkedSSet.sharpSharp.obj S))

variable (S) in
/-- The tensor functor `DoublyMarkedOver S ⥤ SSet ⥤ DoublyMarkedOver S`. -/
def tensor : DoublyMarkedOver S ⥤ SSet.{u} ⥤ DoublyMarkedOver S where
  obj X :=
    { obj K := tensorObj X K
      map k := homMk (X.left.obj ◁ k) (whiskerLeft_fst_assoc _ _ _)
        (fun {e} he ↦ show (e ≫ (X.left.obj ◁ k)) ≫ fst _ _ ∈ X.left.cart by
          rwa [Category.assoc, whiskerLeft_fst])
        (fun {e} he ↦ show (e ≫ (X.left.obj ◁ k)) ≫ fst _ _ ∈ X.left.cocart by
          rwa [Category.assoc, whiskerLeft_fst])
      map_id K := hom_ext (MonoidalCategory.whiskerLeft_id X.left.obj K)
      map_comp k l := hom_ext (MonoidalCategory.whiskerLeft_comp X.left.obj k l) }
  map {X Y} g :=
    { app K := homMk (g.left.hom ▷ K)
        ((whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) (baseMap_comp g)))
        (fun {e} he ↦ show (e ≫ (g.left.hom ▷ K)) ≫ fst Y.left.obj K ∈ Y.left.cart by
          rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
          exact g.left.map_mem_cart he)
        (fun {e} he ↦ show (e ≫ (g.left.hom ▷ K)) ≫ fst Y.left.obj K ∈ Y.left.cocart by
          rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
          exact g.left.map_mem_cocart he)
      naturality _ _ k := hom_ext (whisker_exchange g.left.hom k) }
  map_id X := by
    ext K : 2
    exact hom_ext (MonoidalCategory.id_whiskerRight X.left.obj K)
  map_comp g h := by
    ext K : 2
    exact hom_ext (MonoidalCategory.comp_whiskerRight g.left.hom h.left.hom K)

/-- The projection `X ⊗ K ⟶ X`. -/
def tensorFst (X : DoublyMarkedOver S) (K : SSet.{u}) : ((tensor S).obj X).obj K ⟶ X :=
  homMk (fst X.left.obj K) rfl (fun he ↦ he) (fun he ↦ he)

/-- The diagonal map `X ⊗ K ⟶ (X ⊗ K) ⊗ K`. -/
def tensorDiag (X : DoublyMarkedOver S) (K : SSet.{u}) :
    ((tensor S).obj X).obj K ⟶ ((tensor S).obj (((tensor S).obj X).obj K)).obj K :=
  let f : X.left.obj ⊗ K ⟶ (X.left.obj ⊗ K) ⊗ K := lift (𝟙 (X.left.obj ⊗ K)) (snd X.left.obj K)
  homMk (X := ((tensor S).obj X).obj K) (Y := ((tensor S).obj (((tensor S).obj X).obj K)).obj K)
    f
    (show f ≫ fst (X.left.obj ⊗ K) K ≫ fst X.left.obj K ≫ X.baseMap =
        fst X.left.obj K ≫ X.baseMap by
      simp [f])
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K := e
      have he' : e' ≫ fst X.left.obj K ∈ X.left.cart := he
      show ((e' ≫ f) ≫ fst (X.left.obj ⊗ K) K) ≫ fst X.left.obj K ∈ X.left.cart
      simpa [f] using he')
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K := e
      have he' : e' ≫ fst X.left.obj K ∈ X.left.cocart := he
      show ((e' ≫ f) ≫ fst (X.left.obj ⊗ K) K) ≫ fst X.left.obj K ∈ X.left.cocart
      simpa [f] using he')

@[reassoc]
theorem tensor_map_app_comp_tensorFst {X Y : DoublyMarkedOver S} (f : X ⟶ Y) (K : SSet.{u}) :
    ((tensor S).map f).app K ≫ tensorFst Y K = tensorFst X K ≫ f :=
  hom_ext (whiskerRight_fst f.left.hom K)

@[reassoc (attr := simp)]
theorem tensorDiag_comp_tensorFst (X : DoublyMarkedOver S) (K : SSet.{u}) :
    tensorDiag X K ≫ tensorFst (((tensor S).obj X).obj K) K = 𝟙 _ :=
  hom_ext (lift_fst (𝟙 (X.left.obj ⊗ K)) (snd X.left.obj K))

/-- Rebracketing `(X ⊗ K) ⊗ L ≅ X ⊗ (K × L)`. -/
def tensorAssocIso (X : DoublyMarkedOver S) (K L : SSet.{u}) :
    ((tensor S).obj (((tensor S).obj X).obj K)).obj L ≅ ((tensor S).obj X).obj (K ⊗ L) where
  hom := homMk (α_ X.left.obj K L).hom
    (by
      change (α_ X.left.obj K L).hom ≫ fst X.left.obj (K ⊗ L) ≫ X.baseMap =
        fst (X.left.obj ⊗ K) L ≫ fst X.left.obj K ≫ X.baseMap
      rw [associator_hom_fst_assoc])
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ (X.left.obj ⊗ K) ⊗ L := e
      show (e' ≫ (α_ X.left.obj K L).hom) ≫ fst X.left.obj (K ⊗ L) ∈ X.left.cart
      rw [Category.assoc, associator_hom_fst]
      exact he)
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ (X.left.obj ⊗ K) ⊗ L := e
      show (e' ≫ (α_ X.left.obj K L).hom) ≫ fst X.left.obj (K ⊗ L) ∈ X.left.cocart
      rw [Category.assoc, associator_hom_fst]
      exact he)
  inv := homMk (α_ X.left.obj K L).inv
    (by
      change (α_ X.left.obj K L).inv ≫ fst (X.left.obj ⊗ K) L ≫ fst X.left.obj K ≫ X.baseMap =
        fst X.left.obj (K ⊗ L) ≫ X.baseMap
      rw [associator_inv_fst_fst_assoc])
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ (K ⊗ L) := e
      show ((e' ≫ (α_ X.left.obj K L).inv) ≫ fst (X.left.obj ⊗ K) L) ≫ fst X.left.obj K ∈ X.left.cart
      rw [Category.assoc, Category.assoc, associator_inv_fst_fst]
      exact he)
    (fun {e} he ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ (K ⊗ L) := e
      show ((e' ≫ (α_ X.left.obj K L).inv) ≫ fst (X.left.obj ⊗ K) L) ≫ fst X.left.obj K ∈ X.left.cocart
      rw [Category.assoc, Category.assoc, associator_inv_fst_fst]
      exact he)
  hom_inv_id := hom_ext (Iso.hom_inv_id _)
  inv_hom_id := hom_ext (Iso.inv_hom_id _)

/-- The projection `X ⊗ Δ[0] ≅ X`. -/
def tensorPointIso (X : DoublyMarkedOver S) : ((tensor S).obj X).obj Δ[0] ≅ X where
  hom := tensorFst X Δ[0]
  inv := homMk (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from X.left.obj))
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _))
    (fun {e} he ↦ show (e ≫ lift (𝟙 _) _) ≫ fst _ _ ∈ X.left.cart by
      rw [Category.assoc, lift_fst, Category.comp_id]; exact he)
    (fun {e} he ↦ show (e ≫ lift (𝟙 _) _) ≫ fst _ _ ∈ X.left.cocart by
      rw [Category.assoc, lift_fst, Category.comp_id]; exact he)
  hom_inv_id := hom_ext (by
    change fst X.left.obj Δ[0] ≫ lift (𝟙 X.left.obj) (stdSimplex.isTerminalObj₀.from X.left.obj) =
      𝟙 (X.left.obj ⊗ Δ[0])
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := hom_ext (lift_fst _ _)

/-- The pushout tensor of a cofibration and a monomorphism of simplicial sets is a cofibration. -/
theorem cofibrations_pushoutObjObj {A B : DoublyMarkedOver S} {K L : SSet.{u}} {i : A ⟶ B}
    {j : K ⟶ L} (hi : cofibrations S i) [Mono j] (P : (tensor S).PushoutObjObj i j) :
    cofibrations S P.ι := by
  have : Mono ((underlying S).map i) := hi
  let Q : (curriedTensor SSet.{u}).PushoutObjObj ((underlying S).map i) j :=
    { pt := (underlying S).obj P.pt
      inl := (underlying S).map P.inl
      inr := (underlying S).map P.inr
      isPushout := P.isPushout.map (underlying S)
      ι := (underlying S).map P.ι
      inl_ι := ((underlying S).map_comp _ _).symm.trans (congrArg (underlying S).map P.inl_ι)
      inr_ι := ((underlying S).map_comp _ _).symm.trans (congrArg (underlying S).map P.inr_ι) }
  exact SSet.mono_pushoutProduct Q

/-- Simplicial mapping space `Map(X, Y)` whose `n`-simplices are morphisms `X ⊗ Δ[n] ⟶ Y`. -/
abbrev mappingSpace (X Y : DoublyMarkedOver S) : SSet.{u} :=
  (SSet.stdSimplex ⋙ (tensor S).obj X).op ⋙ yoneda.obj Y

/-- The simplicial enrichment on `DoublyMarkedOver S`. -/
@[instance_reducible]
def enrichedCategory : EnrichedCategory SSet.{u} (DoublyMarkedOver S) where
  Hom X Y := mappingSpace X Y
  id X :=
    { app n := TypeCat.ofHom fun _ ↦ tensorFst X (SSet.stdSimplex.obj n.unop)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ ↦ hom_ext
        (whiskerLeft_fst X.left.obj (stdSimplex.map θ.unop)).symm }
  comp X Y Z :=
    { app n := TypeCat.ofHom fun p ↦
        tensorDiag X (SSet.stdSimplex.obj n.unop) ≫
          ((tensor S).map p.1).app (SSet.stdSimplex.obj n.unop) ≫ p.2
      naturality m n θ := ConcreteCategory.hom_ext _ _ fun p ↦ hom_ext (by
        rcases (p : (X.mappingSpace Y).obj m × (Y.mappingSpace Z).obj m) with ⟨f, g⟩
        let fh : X.left.obj ⊗ stdSimplex.obj m.unop ⟶ Y.left.obj := f.left.hom
        let gh : Y.left.obj ⊗ stdSimplex.obj m.unop ⟶ Z.left.obj := g.left.hom
        change lift (𝟙 (X.left.obj ⊗ stdSimplex.obj n.unop)) (snd _ _) ≫
          (((X.left.obj ◁ stdSimplex.map θ.unop) ≫ fh) ▷ _) ≫
            (Y.left.obj ◁ stdSimplex.map θ.unop) ≫ gh =
          (X.left.obj ◁ stdSimplex.map θ.unop) ≫
            lift (𝟙 (X.left.obj ⊗ stdSimplex.obj m.unop)) (snd _ _) ≫ (fh ▷ _) ≫ gh
        have h1 : lift (𝟙 (X.left.obj ⊗ stdSimplex.obj n.unop)) (snd _ _) ≫
            ((X.left.obj ◁ stdSimplex.map θ.unop) ▷ stdSimplex.obj n.unop) ≫
            ((X.left.obj ⊗ stdSimplex.obj m.unop) ◁ stdSimplex.map θ.unop) =
            (X.left.obj ◁ stdSimplex.map θ.unop) ≫
              lift (𝟙 (X.left.obj ⊗ stdSimplex.obj m.unop)) (snd _ _) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, whiskerLeft_fst, whiskerRight_fst,
              lift_fst_assoc, Category.id_comp, Category.assoc, lift_fst, Category.comp_id]
          · rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerRight_snd_assoc,
              lift_snd_assoc, Category.assoc, lift_snd, whiskerLeft_snd]
        rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc, reassoc_of% h1]) }
  id_comp X Y := NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ hom_ext (by
    let fh : X.left.obj ⊗ stdSimplex.obj n.unop ⟶ Y.left.obj := f.left.hom
    change lift (𝟙 _) (snd _ _) ≫ (fst X.left.obj _ ▷ _) ≫ fh = fh
    have h : lift (𝟙 (X.left.obj ⊗ stdSimplex.obj n.unop)) (snd _ _) ≫
        (fst X.left.obj _ ▷ _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% h])
  comp_id X Y := NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
    let f' : ((tensor S).obj X).obj (stdSimplex.obj n.unop) ⟶ Y := f
    change tensorDiag X (stdSimplex.obj n.unop) ≫
      ((tensor S).map f').app (stdSimplex.obj n.unop) ≫ tensorFst Y (stdSimplex.obj n.unop) = f'
    rw [tensor_map_app_comp_tensorFst, tensorDiag_comp_tensorFst_assoc]
  assoc W X Y Z := NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    rcases (p : (W.mappingSpace X).obj n × ((X.mappingSpace Y).obj n × (Y.mappingSpace Z).obj n))
      with ⟨f, g, k⟩
    let K := stdSimplex.obj n.unop
    let fh : W.left.obj ⊗ K ⟶ X.left.obj := f.left.hom
    let gh : X.left.obj ⊗ K ⟶ Y.left.obj := g.left.hom
    let kh : Y.left.obj ⊗ K ⟶ Z.left.obj := k.left.hom
    refine hom_ext ?_
    change lift (𝟙 (W.left.obj ⊗ K)) (snd W.left.obj K) ≫
        ((lift (𝟙 (W.left.obj ⊗ K)) (snd W.left.obj K) ≫ (fh ▷ K) ≫ gh) ▷ K) ≫ kh =
      lift (𝟙 (W.left.obj ⊗ K)) (snd W.left.obj K) ≫ (fh ▷ K) ≫
        lift (𝟙 (X.left.obj ⊗ K)) (snd X.left.obj K) ≫ (gh ▷ K) ≫ kh
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    have h : lift (𝟙 (W.left.obj ⊗ K)) (snd W.left.obj K) ≫
        (lift (𝟙 (W.left.obj ⊗ K)) (snd W.left.obj K) ▷ K) ≫ ((fh ▷ K) ▷ K) =
        lift (𝟙 (W.left.obj ⊗ K)) (snd W.left.obj K) ≫ (fh ▷ K) ≫
          lift (𝟙 (X.left.obj ⊗ K)) (snd X.left.obj K) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc,
          lift_fst_assoc, Category.id_comp, Category.assoc, Category.assoc, lift_fst,
          Category.comp_id]
      · rw [Category.assoc, Category.assoc, whiskerRight_snd, whiskerRight_snd, lift_snd,
          Category.assoc, Category.assoc, lift_snd, whiskerRight_snd, lift_snd]
    rw [reassoc_of% h]

/-- The simplicial enriched ordinary category structure on `DoublyMarkedOver S`. -/
instance : EnrichedOrdinaryCategory SSet.{u} (DoublyMarkedOver S) where
  toEnrichedCategory := enrichedCategory
  homEquiv {X Y} :=
    { toFun f :=
        { app n := TypeCat.ofHom fun _ ↦ tensorFst X (SSet.stdSimplex.obj n.unop) ≫ f
          naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ ↦ hom_ext
            (whiskerLeft_fst_assoc X.left.obj (stdSimplex.map θ.unop) f.left.hom).symm }
      invFun g := (tensorPointIso X).inv ≫ g.app (op ⦋0⦌) PUnit.unit
      left_inv f := by
        change (tensorPointIso X).inv ≫ (tensorPointIso X).hom ≫ f = f
        rw [Iso.inv_hom_id_assoc]
      right_inv g := NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ by
        have hn := ConcreteCategory.congr_hom
          (g.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
        apply hom_ext
        have hnat : ((tensor S).obj X).map (stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0)) ≫
            g.app (op ⦋0⦌) PUnit.unit = g.app n PUnit.unit := hn.symm
        rw [← hnat]
        let φ : X.left.obj ⊗ Δ[0] ⟶ Y.left.obj := (g.app (op ⦋0⦌) PUnit.unit).left.hom
        change fst X.left.obj _ ≫ lift (𝟙 X.left.obj) (stdSimplex.isTerminalObj₀.from X.left.obj) ≫
            φ =
          (X.left.obj ◁ stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0)) ≫ φ
        rw [← Category.assoc]
        refine congrArg (· ≫ φ) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  homEquiv_id X := NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦
    hom_ext (Category.comp_id _)
  homEquiv_comp {X Y Z} f g := NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ by
    change tensorFst X (stdSimplex.obj n.unop) ≫ (f ≫ g) =
      tensorDiag X (stdSimplex.obj n.unop) ≫
        ((tensor S).map (tensorFst X (stdSimplex.obj n.unop) ≫ f)).app (stdSimplex.obj n.unop) ≫
          (tensorFst Y (stdSimplex.obj n.unop) ≫ g)
    rw [tensor_map_app_comp_tensorFst_assoc, tensorDiag_comp_tensorFst_assoc, Category.assoc]

/-- Maps `K ⟶ Map(X, Y)` correspond to morphisms `X ⊗ K ⟶ Y`. -/
def tensorHomEquiv (K : SSet.{u}) (X Y : DoublyMarkedOver S) :
    (K ⟶ (X ⟶[SSet.{u}] Y)) ≃ (((tensor S).obj X).obj K ⟶ Y) where
  toFun g :=
    let g' : K ⟶ mappingSpace X Y := g
    let appHom {m : SimplexCategoryᵒᵖ} (k : K.obj m) :
        X.left.obj ⊗ stdSimplex.obj m.unop ⟶ Y.left.obj :=
      (g'.app m k).left.hom
    let raw : X.left.obj ⊗ K ⟶ Y.left.obj :=
      { app n := TypeCat.ofHom fun p ↦
          (appHom p.2).app n (p.1, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))
        naturality m n θ := ConcreteCategory.hom_ext _ _ fun ⟨x, k⟩ ↦ by
          rcases m with ⟨m⟩; rcases n with ⟨n⟩; rcases θ with ⟨θ⟩
          have hnat : g'.app (op n) (K.map θ.op k) =
              ((tensor S).obj X).map (stdSimplex.map θ) ≫ g'.app (op m) k :=
            ConcreteCategory.congr_hom (g'.naturality θ.op) k
          have hnat' : appHom (K.map θ.op k) =
              (X.left.obj ◁ stdSimplex.map θ) ≫ appHom k :=
            congrArg (fun φ ↦ φ.left.hom) hnat
          change (appHom (K.map θ.op k)).app (op n) (X.left.obj.map θ.op x, SSet.yonedaEquiv (𝟙 _)) =
            Y.left.obj.map θ.op ((appHom k).app (op m) (x, SSet.yonedaEquiv (𝟙 _)))
          rw [hnat']
          let p : (X.left.obj ⊗ stdSimplex.obj m).obj (op m) :=
            (x, SSet.yonedaEquiv (𝟙 (stdSimplex.obj m)))
          have h2 := ConcreteCategory.congr_hom ((appHom k).naturality θ.op) p
          refine Eq.trans ?_ h2
          refine congrArg ((appHom k).app (op n)) (Prod.ext rfl ?_)
          change (stdSimplex.map θ).app (op n) (SSet.yonedaEquiv (𝟙 _)) =
            (stdSimplex.obj m).map θ.op (SSet.yonedaEquiv (𝟙 _))
          rw [← SSet.yonedaEquiv_comp, Category.id_comp, DoublyMarkedSSet.yonedaEquiv_stdSimplex_map]
          have hθ := congrArg SSet.yonedaEquiv
            (SSet.yonedaEquiv_symm_naturality_left θ
              (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m))))
          simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Category.comp_id,
            DoublyMarkedSSet.yonedaEquiv_stdSimplex_map] using hθ }
    have hcomp (e : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K) :
        e ≫ raw = lift (e ≫ fst X.left.obj K) (𝟙 Δ[1]) ≫
          appHom (SSet.yonedaEquiv (e ≫ snd X.left.obj K)) := by
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp]
      rfl
    homMk (X := ((tensor S).obj X).obj K) (Y := Y) raw
      (NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        rcases (p : X.left.obj.obj n × K.obj n) with ⟨x, k⟩
        have hbm : appHom k ≫ Y.baseMap = fst X.left.obj (stdSimplex.obj n.unop) ≫ X.baseMap :=
          baseMap_comp (g'.app n k)
        let q : (X.left.obj ⊗ stdSimplex.obj n.unop).obj n :=
          (x, SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)))
        exact ConcreteCategory.congr_hom (congr_app hbm n) q)
      (fun {e} he ↦ by
        let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K := e
        have he' : e' ≫ fst X.left.obj K ∈ X.left.cart := he
        change e' ≫ raw ∈ Y.left.cart
        rw [hcomp e']
        exact (g'.app (op ⦋1⦌) (SSet.yonedaEquiv (e' ≫ snd X.left.obj K))).left.map_mem_cart
          (show (lift (e' ≫ fst X.left.obj K) (𝟙 Δ[1])) ≫ fst X.left.obj Δ[1] ∈ X.left.cart by
            simpa using he'))
      (fun {e} he ↦ by
        let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K := e
        have he' : e' ≫ fst X.left.obj K ∈ X.left.cocart := he
        change e' ≫ raw ∈ Y.left.cocart
        rw [hcomp e']
        exact (g'.app (op ⦋1⦌) (SSet.yonedaEquiv (e' ≫ snd X.left.obj K))).left.map_mem_cocart
          (show (lift (e' ≫ fst X.left.obj K) (𝟙 Δ[1])) ≫ fst X.left.obj Δ[1] ∈ X.left.cocart by
            simpa using he'))
  invFun f :=
    let fh : X.left.obj ⊗ K ⟶ Y.left.obj := f.left.hom
    ({ app n := TypeCat.ofHom fun k ↦ ((tensor S).obj X).map (SSet.yonedaEquiv.symm k) ≫ f
       naturality m n θ := ConcreteCategory.hom_ext _ _ fun k ↦ hom_ext (by
         change (X.left.obj ◁ SSet.yonedaEquiv.symm (K.map θ k)) ≫ fh =
           (X.left.obj ◁ stdSimplex.map θ.unop) ≫ (X.left.obj ◁ SSet.yonedaEquiv.symm k) ≫ fh
         rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
           SSet.yonedaEquiv_symm_naturality_left]
         rfl) } : K ⟶ mappingSpace X Y)
  left_inv g := NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ by
    let g' : K ⟶ mappingSpace X Y := g
    let appHom {m : SimplexCategoryᵒᵖ} (l : K.obj m) :
        X.left.obj ⊗ stdSimplex.obj m.unop ⟶ Y.left.obj :=
      (g'.app m l).left.hom
    refine hom_ext <| NatTrans.ext <| funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    rcases (p : X.left.obj.obj m × (stdSimplex.obj n.unop).obj m) with ⟨x, a⟩
    have hk : (SSet.yonedaEquiv.symm k).app m a = K.map (stdSimplex.objEquiv a).op k := by
      have := SSet.yonedaEquiv_symm_naturality_left (stdSimplex.objEquiv a) k
      have h1 := congrArg SSet.yonedaEquiv this
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        DoublyMarkedSSet.yonedaEquiv_stdSimplex_map, Equiv.symm_apply_apply] at h1
      exact h1
    have hnat : appHom (K.map (stdSimplex.objEquiv a).op k) =
        (X.left.obj ◁ stdSimplex.map (stdSimplex.objEquiv a)) ≫ appHom k :=
      congrArg (fun φ ↦ φ.left.hom)
        (ConcreteCategory.congr_hom (g'.naturality (stdSimplex.objEquiv a).op) k)
    change (appHom ((SSet.yonedaEquiv.symm k).app m a)).app m (x, SSet.yonedaEquiv (𝟙 _)) =
      (appHom k).app m (x, a)
    rw [hk, hnat]
    change (appHom k).app m
        (x, (stdSimplex.map (stdSimplex.objEquiv a)).app m (SSet.yonedaEquiv (𝟙 _))) =
      (appHom k).app m (x, a)
    congr 2
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, DoublyMarkedSSet.yonedaEquiv_stdSimplex_map]
    exact Equiv.symm_apply_apply _ _
  right_inv f := hom_ext <| NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    rcases (p : X.left.obj.obj n × K.obj n) with ⟨x, k⟩
    let fh : X.left.obj ⊗ K ⟶ Y.left.obj := f.left.hom
    change fh.app n (x, (SSet.yonedaEquiv.symm k).app n (SSet.yonedaEquiv (𝟙 _))) =
      fh.app n (x, k)
    congr 2
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

theorem tensorHomEquiv_symm_app (K : SSet.{u}) (X Y : DoublyMarkedOver S)
    (f : ((tensor S).obj X).obj K ⟶ Y) (n : SimplexCategoryᵒᵖ) (k : K.obj n) :
    ((tensorHomEquiv K X Y).symm f).app n k =
      ((tensor S).obj X).map (SSet.yonedaEquiv.symm k) ≫ f :=
  rfl

theorem tensorHomEquiv_comp_left {K L : SSet.{u}} (j : K ⟶ L) (X Y : DoublyMarkedOver S)
    (g : L ⟶ (X ⟶[SSet.{u}] Y)) :
    tensorHomEquiv K X Y (j ≫ g) = ((tensor S).obj X).map j ≫ tensorHomEquiv L X Y g := by
  apply (tensorHomEquiv K X Y).symm.injective
  rw [Equiv.symm_apply_apply]
  refine NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  change g.app n (j.app n k) = _
  rw [tensorHomEquiv_symm_app]
  have h : ((tensor S).obj X).map (SSet.yonedaEquiv.symm k) ≫
      ((tensor S).obj X).map j = ((tensor S).obj X).map (SSet.yonedaEquiv.symm (j.app n k)) := by
    rw [← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  rw [← Category.assoc, h, ← tensorHomEquiv_symm_app, Equiv.symm_apply_apply]

theorem tensorHomEquiv_comp_right (K : SSet.{u}) (X : DoublyMarkedOver S)
    {Y Z : DoublyMarkedOver S} (g : K ⟶ (X ⟶[SSet.{u}] Y)) (f : Y ⟶ Z) :
    tensorHomEquiv K X Z (g ≫ eHomWhiskerLeft SSet.{u} X f) = tensorHomEquiv K X Y g ≫ f := by
  apply (tensorHomEquiv K X Z).symm.injective
  rw [Equiv.symm_apply_apply]
  refine NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  rw [tensorHomEquiv_symm_app, ← Category.assoc, ← tensorHomEquiv_symm_app, Equiv.symm_apply_apply]
  apply hom_ext
  let φ : ((tensor S).obj X).obj (stdSimplex.obj n.unop) ⟶ Y := g.app n k
  let φh : X.left.obj ⊗ stdSimplex.obj n.unop ⟶ Y.left.obj := φ.left.hom
  change lift (𝟙 _) (snd _ _) ≫ (φh ▷ _) ≫ fst _ _ ≫ f.left.hom = φh ≫ f.left.hom
  rw [whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]

theorem tensorHomEquiv_naturality_left (K : SSet.{u}) {X X' : DoublyMarkedOver S}
    (f : X ⟶ X') (Y : DoublyMarkedOver S) (g : K ⟶ (X' ⟶[SSet.{u}] Y)) :
    tensorHomEquiv K X Y (g ≫ eHomWhiskerRight SSet.{u} f Y) =
      ((tensor S).map f).app K ≫ tensorHomEquiv K X' Y g := by
  apply (tensorHomEquiv K X Y).symm.injective
  rw [Equiv.symm_apply_apply]
  refine NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  rw [tensorHomEquiv_symm_app]
  have h1 : ((tensor S).obj X).map (SSet.yonedaEquiv.symm k) ≫ ((tensor S).map f).app K =
      ((tensor S).map f).app (stdSimplex.obj n.unop) ≫
        ((tensor S).obj X').map (SSet.yonedaEquiv.symm k) :=
    ((tensor S).map f).naturality (SSet.yonedaEquiv.symm k)
  rw [← Category.assoc, h1, Category.assoc, ← tensorHomEquiv_symm_app, Equiv.symm_apply_apply]
  apply hom_ext
  let φ : ((tensor S).obj X').obj (stdSimplex.obj n.unop) ⟶ Y := g.app n k
  let φh : X'.left.obj ⊗ stdSimplex.obj n.unop ⟶ Y.left.obj := φ.left.hom
  change lift (𝟙 _) (snd _ _) ≫ ((fst X.left.obj _ ≫ f.left.hom) ▷ _) ≫ φh =
    (f.left.hom ▷ _) ≫ φh
  rw [← Category.assoc]
  congr 1

/-- `K ↦ X ⊗ K` is left adjoint to `Y ↦ Map(X, Y)`. -/
def tensorObjAdjunction (X : DoublyMarkedOver S) :
    (tensor S).obj X ⊣ (eHomFunctor SSet.{u} (DoublyMarkedOver S)).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv K Y := (tensorHomEquiv K X Y).symm
      homEquiv_naturality_left_symm j g := tensorHomEquiv_comp_left j X _ g
      homEquiv_naturality_right {K _ _} f g := (Equiv.symm_apply_eq _).2
        ((congrArg (· ≫ g) (Equiv.apply_symm_apply _ f)).symm.trans
          (tensorHomEquiv_comp_right K X _ g).symm) }

variable (S) in
/-- Parametrized adjunction between tensor and mapping spaces. -/
def tensorHomAdjunction : tensor S ⊣₂ eHomFunctor SSet.{u} (DoublyMarkedOver S) :=
  ParametrizedAdjunction.mk' tensorObjAdjunction fun {X Y} i {K Z} g ↦ by
    rw [tensorObjAdjunction, tensorObjAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      Adjunction.mkOfHomEquiv_homEquiv]
    change (tensorHomEquiv K X Z).symm _ = (tensorHomEquiv K Y Z).symm g ≫ eHomWhiskerRight SSet.{u} i Z
    rw [Equiv.symm_apply_eq, tensorHomEquiv_naturality_left]
    exact congrArg (((tensor S).map i).app K ≫ ·) (Equiv.apply_symm_apply _ _).symm

theorem isIso_tensorComparison (X Y : DoublyMarkedOver S) (K : SSet.{u}) :
    IsIso (curry (((((tensorHomAdjunction S).adj X).unit.app K) ⊗ₘ
      𝟙 ((((tensor S).obj X).obj K) ⟶[SSet.{u}] Y)) ≫
        eComp SSet.{u} X (((tensor S).obj X).obj K) Y)) := by
  set c := ((((tensorHomAdjunction S).adj X).unit.app K) ⊗ₘ
    𝟙 ((((tensor S).obj X).obj K) ⟶[SSet.{u}] Y)) ≫
      eComp SSet.{u} X (((tensor S).obj X).obj K) Y with hc
  apply isIso_of_yoneda_map_bijective
  intro L
  let E : (L ⟶ ((((tensor S).obj X).obj K) ⟶[SSet.{u}] Y)) ≃
      (L ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y)) :=
    (tensorHomEquiv L _ Y).trans ((tensorAssocIso X K L).homFromEquiv.trans
      ((tensorHomEquiv (K ⊗ L) X Y).symm.trans ((ihom.adjunction K).homEquiv L _)))
  have h : (fun a ↦ a ≫ curry c) = E := by
    funext a
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hEa : uncurry (E a) = (tensorHomEquiv (K ⊗ L) X Y).symm
        ((tensorAssocIso X K L).inv ≫ tensorHomEquiv L _ Y a) :=
      Equiv.symm_apply_apply ((ihom.adjunction K).homEquiv L _) _
    rw [hEa]
    refine NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    rcases (p : K.obj n × L.obj n) with ⟨k, l⟩
    let k' : K.obj n := k
    have hunit : (((tensorHomAdjunction S).adj X).unit.app K).app n k' =
        ((tensor S).obj X).map (SSet.yonedaEquiv.symm k') := by
      change ((tensorHomEquiv K X _).symm (𝟙 _)).app n k' = _
      rw [tensorHomEquiv_symm_app, Category.comp_id]
    have ha : a.app n l = ((tensor S).obj (((tensor S).obj X).obj K)).map (SSet.yonedaEquiv.symm l) ≫
        tensorHomEquiv L _ Y a :=
      congrArg (fun φ ↦ φ.app n l) ((tensorHomEquiv L _ Y).symm_apply_apply a).symm
    change tensorDiag X (stdSimplex.obj n.unop) ≫
        ((tensor S).map ((((tensorHomAdjunction S).adj X).unit.app K).app n k')).app _ ≫
          a.app n l =
      ((tensor S).obj X).map (SSet.yonedaEquiv.symm ((k', l) : (K ⊗ L).obj n)) ≫
        (tensorAssocIso X K L).inv ≫ tensorHomEquiv L _ Y a
    rw [hunit, ha]
    apply hom_ext
    let ah : (X.left.obj ⊗ K) ⊗ L ⟶ Y.left.obj := (tensorHomEquiv L _ Y a).left.hom
    change lift (𝟙 _) (snd _ _) ≫ ((X.left.obj ◁ SSet.yonedaEquiv.symm k') ▷ _) ≫
        ((X.left.obj ⊗ K) ◁ SSet.yonedaEquiv.symm l) ≫ ah =
      (X.left.obj ◁ SSet.yonedaEquiv.symm ((k', l) : (K ⊗ L).obj n)) ≫ (α_ X.left.obj K L).inv ≫ ah
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  exact h ▸ E.bijective

/-- Underlying simplicial set of the cotensor `Z ^ K`. -/
def cotensorSSet (K : SSet.{u}) (Z : DoublyMarkedOver S) : SSet.{u} where
  obj n :=
    { p : S.obj n × ((SSet.stdSimplex.obj n.unop ⊗ K) ⟶ Z.left.obj) //
        p.2 ≫ Z.baseMap = fst _ _ ≫ SSet.yonedaEquiv.symm p.1 ∧
        (∀ e : (Δ[1] : SSet.{u}) ⟶ SSet.stdSimplex.obj n.unop ⊗ K,
          (∃ x, e ≫ fst _ _ = SSet.const x) → e ≫ p.2 ∈ Z.left.cart) ∧
        (∀ e : (Δ[1] : SSet.{u}) ⟶ SSet.stdSimplex.obj n.unop ⊗ K,
          (∃ x, e ≫ fst _ _ = SSet.const x) → e ≫ p.2 ∈ Z.left.cocart) }
  map {m n} θ := TypeCat.ofHom fun p ↦
    ⟨(S.map θ p.1.1, (stdSimplex.map θ.unop ▷ K) ≫ p.1.2),
      by
        rw [Category.assoc, p.2.1, whiskerRight_fst_assoc,
          SSet.yonedaEquiv_symm_naturality_left]; rfl,
      fun e ⟨x, hx⟩ ↦ by
        rw [← Category.assoc]
        exact p.2.2.1 _ ⟨_, by
          rw [Category.assoc, whiskerRight_fst, ← Category.assoc, hx, SSet.const_comp]⟩,
      fun e ⟨x, hx⟩ ↦ by
        rw [← Category.assoc]
        exact p.2.2.2 _ ⟨_, by
          rw [Category.assoc, whiskerRight_fst, ← Category.assoc, hx, SSet.const_comp]⟩⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext (by simp) (by
    change (stdSimplex.map (𝟙 _) ▷ K) ≫ p.1.2 = p.1.2; simp))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext (by simp) (by
    change (stdSimplex.map (_ ≫ _) ▷ K) ≫ p.1.2 =
      (stdSimplex.map _ ▷ K) ≫ (stdSimplex.map _ ▷ K) ≫ p.1.2
    simp [Category.assoc]))

/-- The map on underlying simplicial sets induced by `g : Y ⟶ Z` on cotensors. -/
def cotensorObjMap (K : SSet.{u}) {Y Z : DoublyMarkedOver S} (g : Y ⟶ Z) :
    cotensorSSet K Y ⟶ cotensorSSet K Z where
  app n := TypeCat.ofHom fun p ↦
    ⟨(p.1.1, p.1.2 ≫ g.left.hom),
      by rw [Category.assoc, baseMap_comp g, p.2.1],
      fun e he ↦ by rw [← Category.assoc]; exact g.left.map_mem_cart (p.2.2.1 e he),
      fun e he ↦ by rw [← Category.assoc]; exact g.left.map_mem_cocart (p.2.2.2 e he)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext rfl
    (Category.assoc _ _ _))

/-- The cotensor object `Z ^ K` in `DoublyMarkedOver S`. -/
abbrev cotensorObjAt (K : SSet.{u}) (Z : DoublyMarkedOver S) : DoublyMarkedOver S :=
  Over.mk (f := (⟨{ app n := TypeCat.ofHom fun p ↦ p.1.1 }, fun _ ↦ trivial, fun _ ↦ trivial⟩ :
    ⟨cotensorSSet K Z,
      { e | ∀ α : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ K, α ≫ (SSet.yonedaEquiv e).1.2 ∈ Z.left.cart },
      { e | ∀ α : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ K, α ≫ (SSet.yonedaEquiv e).1.2 ∈ Z.left.cocart },
      fun x α ↦ by
        have hx : (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ cotensorSSet K Z)).1.2 =
            (stdSimplex.σ (0 : Fin 1) ▷ K) ≫ x.1.2 := by
          rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
            SSet.yonedaEquiv_const]
          rfl
        rw [hx, ← Category.assoc]
        exact x.2.2.1 _ ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
      fun x α ↦ by
        have hx : (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ cotensorSSet K Z)).1.2 =
            (stdSimplex.σ (0 : Fin 1) ▷ K) ≫ x.1.2 := by
          rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
            SSet.yonedaEquiv_const]
          rfl
        rw [hx, ← Category.assoc]
        exact x.2.2.2 _ ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩ ⟶
    DoublyMarkedSSet.sharpSharp.obj S))

/-- The cotensor functor `Z ↦ Z ^ K` in `DoublyMarkedOver S`. -/
def cotensorObj (K : SSet.{u}) : DoublyMarkedOver S ⥤ DoublyMarkedOver S where
  obj Z := cotensorObjAt K Z
  map {Y Z} g := homMk (cotensorObjMap K g) rfl
    (fun {e} he α ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ cotensorSSet K Y := e
      have h1 : (SSet.yonedaEquiv (e' ≫ cotensorObjMap K g)).1.2 =
          (SSet.yonedaEquiv e').1.2 ≫ g.left.hom := by
        rw [SSet.yonedaEquiv_comp]; rfl
      show α ≫ (SSet.yonedaEquiv (e' ≫ cotensorObjMap K g)).1.2 ∈ Z.left.cart
      rw [h1, ← Category.assoc]
      exact g.left.map_mem_cart (he α))
    (fun {e} he α ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ cotensorSSet K Y := e
      have h1 : (SSet.yonedaEquiv (e' ≫ cotensorObjMap K g)).1.2 =
          (SSet.yonedaEquiv e').1.2 ≫ g.left.hom := by
        rw [SSet.yonedaEquiv_comp]; rfl
      show α ≫ (SSet.yonedaEquiv (e' ≫ cotensorObjMap K g)).1.2 ∈ Z.left.cocart
      rw [h1, ← Category.assoc]
      exact g.left.map_mem_cocart (he α))
  map_id Z := hom_ext <| NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (Prod.ext rfl (Category.comp_id _))
  map_comp _ _ := hom_ext <| NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (Prod.ext rfl (Category.assoc _ _ _).symm)

/-- The cotensor `cotensorObj K` is right adjoint to `X ↦ X ⊗ K`. -/
def cotensorObjAdjunction (K : SSet.{u}) :
    (tensor S).flip.obj K ⊣ cotensorObj (S := S) K :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Z :=
        { toFun f :=
            let fh : X.left.obj ⊗ K ⟶ Z.left.obj := f.left.hom
            have hfh_base : fh ≫ Z.baseMap = fst X.left.obj K ≫ X.baseMap := baseMap_comp f
            have hfh_cart : ∀ {e : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K},
                e ≫ fst X.left.obj K ∈ X.left.cart → e ≫ fh ∈ Z.left.cart :=
              fun he ↦ f.left.map_mem_cart he
            have hfh_cocart : ∀ {e : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K},
                e ≫ fst X.left.obj K ∈ X.left.cocart → e ≫ fh ∈ Z.left.cocart :=
              fun he ↦ f.left.map_mem_cocart he
            let m : X.left.obj ⟶ cotensorSSet K Z :=
              { app n := TypeCat.ofHom fun x ↦
                  ⟨(X.baseMap.app n x, (SSet.yonedaEquiv.symm x ▷ K) ≫ fh),
                    by
                      dsimp only
                      rw [Category.assoc, hfh_base, whiskerRight_fst_assoc,
                        SSet.yonedaEquiv_symm_comp],
                    fun e ⟨a, ha⟩ ↦ by
                      dsimp only
                      rw [← Category.assoc]
                      refine hfh_cart ?_
                      rw [Category.assoc, whiskerRight_fst, ← Category.assoc, ha, SSet.const_comp]
                      exact X.left.const_mem_cart _,
                    fun e ⟨a, ha⟩ ↦ by
                      dsimp only
                      rw [← Category.assoc]
                      refine hfh_cocart ?_
                      rw [Category.assoc, whiskerRight_fst, ← Category.assoc, ha, SSet.const_comp]
                      exact X.left.const_mem_cocart _⟩
                naturality m n θ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext
                  (ConcreteCategory.congr_hom (X.baseMap.naturality θ) x)
                  (by
                    change (SSet.yonedaEquiv.symm (X.left.obj.map θ x) ▷ K) ≫ fh =
                      (stdSimplex.map θ.unop ▷ K) ≫ (SSet.yonedaEquiv.symm x ▷ K) ≫ fh
                    rw [← Category.assoc, ← comp_whiskerRight,
                      SSet.yonedaEquiv_symm_naturality_left]
                    rfl)) }
            homMk m rfl
              (fun {e} he α ↦ by
                have h1 : (SSet.yonedaEquiv (e ≫ m)).1.2 = (e ▷ K) ≫ fh := by
                  rw [SSet.yonedaEquiv_comp]
                  change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ▷ K) ≫ fh = _
                  rw [Equiv.symm_apply_apply]
                show α ≫ (SSet.yonedaEquiv (e ≫ m)).1.2 ∈ Z.left.cart
                rw [h1, ← Category.assoc]
                refine hfh_cart ?_
                rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
                exact DoublyMarkedSSet.comp_mem_of_const_mem X.left.const_mem_cart he _)
              (fun {e} he α ↦ by
                have h1 : (SSet.yonedaEquiv (e ≫ m)).1.2 = (e ▷ K) ≫ fh := by
                  rw [SSet.yonedaEquiv_comp]
                  change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ▷ K) ≫ fh = _
                  rw [Equiv.symm_apply_apply]
                show α ≫ (SSet.yonedaEquiv (e ≫ m)).1.2 ∈ Z.left.cocart
                rw [h1, ← Category.assoc]
                refine hfh_cocart ?_
                rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
                exact DoublyMarkedSSet.comp_mem_of_const_mem X.left.const_mem_cocart he _)
          invFun g :=
            let ghom : X.left.obj ⟶ cotensorSSet K Z := g.left.hom
            let raw : X.left.obj ⊗ K ⟶ Z.left.obj :=
              { app n := TypeCat.ofHom fun p ↦
                  ((ghom.app n p.1).1.2.app n)
                    (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)), p.2)
                naturality m n θ := ConcreteCategory.hom_ext _ _ fun ⟨x, k⟩ ↦ by
                  rcases m with ⟨m⟩; rcases n with ⟨n⟩; rcases θ with ⟨θ⟩
                  have hnat : (ghom.app (op n) (X.left.obj.map θ.op x)).1.2 =
                      (stdSimplex.map θ ▷ K) ≫ (ghom.app (op m) x).1.2 :=
                    congrArg (fun q ↦ q.1.2) (ConcreteCategory.congr_hom (ghom.naturality θ.op) x)
                  change ((ghom.app (op n) (X.left.obj.map θ.op x)).1.2.app (op n))
                      (SSet.yonedaEquiv (𝟙 _), K.map θ.op k) =
                    Z.left.obj.map θ.op (((ghom.app (op m) x).1.2.app (op m)) (SSet.yonedaEquiv (𝟙 _), k))
                  rw [hnat]
                  let p : (stdSimplex.obj m ⊗ K).obj (op m) :=
                    (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m)), k)
                  have h2 := ConcreteCategory.congr_hom ((ghom.app (op m) x).1.2.naturality θ.op) p
                  refine Eq.trans ?_ h2
                  refine congrArg ((ghom.app (op m) x).1.2.app (op n)) (Prod.ext ?_ rfl)
                  change (stdSimplex.map θ).app (op n) (SSet.yonedaEquiv (𝟙 _)) =
                    (stdSimplex.obj m).map θ.op (SSet.yonedaEquiv (𝟙 _))
                  rw [← SSet.yonedaEquiv_comp, Category.id_comp,
                    DoublyMarkedSSet.yonedaEquiv_stdSimplex_map]
                  have hθ := congrArg SSet.yonedaEquiv
                    (SSet.yonedaEquiv_symm_naturality_left θ
                      (SSet.yonedaEquiv (𝟙 (stdSimplex.obj m))))
                  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Category.comp_id,
                    DoublyMarkedSSet.yonedaEquiv_stdSimplex_map] using hθ }
            have hcomp (e : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K) :
                e ≫ raw = lift (𝟙 Δ[1]) (e ≫ snd X.left.obj K) ≫
                  (SSet.yonedaEquiv ((e ≫ fst X.left.obj K) ≫ ghom)).1.2 := by
              apply SSet.yonedaEquiv.injective
              simp only [SSet.yonedaEquiv_comp]
              rfl
            homMk (X := ((tensor S).flip.obj K).obj X) (Y := Z) raw
              (NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
                rcases (p : X.left.obj.obj n × K.obj n) with ⟨x, k⟩
                let q : (stdSimplex.obj n.unop ⊗ K).obj n :=
                  (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n.unop)), k)
                have hw := ConcreteCategory.congr_hom (congr_app (ghom.app n x).2.1 n) q
                have hg := ConcreteCategory.congr_hom (congr_app (baseMap_comp g) n) x
                refine hw.trans ?_
                change (SSet.yonedaEquiv.symm (ghom.app n x).1.1).app n (SSet.yonedaEquiv (𝟙 _)) =
                  X.baseMap.app n x
                rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
                exact hg)
              (fun {e} he ↦ by
                let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K := e
                change e' ≫ raw ∈ Z.left.cart
                rw [hcomp e']; exact g.left.map_mem_cart he _)
              (fun {e} he ↦ by
                let e' : (Δ[1] : SSet.{u}) ⟶ X.left.obj ⊗ K := e
                change e' ≫ raw ∈ Z.left.cocart
                rw [hcomp e']; exact g.left.map_mem_cocart he _)
          left_inv f := hom_ext <| NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
            rcases (p : X.left.obj.obj n × K.obj n) with ⟨x, k⟩
            let fh : X.left.obj ⊗ K ⟶ Z.left.obj := f.left.hom
            change fh.app n ((SSet.yonedaEquiv.symm x).app n (SSet.yonedaEquiv (𝟙 _)), k) =
              fh.app n (x, k)
            congr 2
            rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
          right_inv g := hom_ext <| NatTrans.ext <| funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
            let ghom : X.left.obj ⟶ cotensorSSet K Z := g.left.hom
            refine Subtype.ext (Prod.ext ?_
              (NatTrans.ext <| funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, k⟩ ↦ ?_))
            · exact (ConcreteCategory.congr_hom (congr_app (baseMap_comp g) n) x).symm
            have hx : (SSet.yonedaEquiv.symm x).app m a =
                X.left.obj.map (stdSimplex.objEquiv a).op x := by
              have := SSet.yonedaEquiv_symm_naturality_left (stdSimplex.objEquiv a) x
              have h1 := congrArg SSet.yonedaEquiv this
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
                DoublyMarkedSSet.yonedaEquiv_stdSimplex_map, Equiv.symm_apply_apply] at h1
              exact h1
            have hnat : (ghom.app m (X.left.obj.map (stdSimplex.objEquiv a).op x)).1.2 =
                (stdSimplex.map (stdSimplex.objEquiv a) ▷ K) ≫ (ghom.app n x).1.2 :=
              congrArg (fun q ↦ q.1.2)
                (ConcreteCategory.congr_hom (ghom.naturality (stdSimplex.objEquiv a).op) x)
            change ((ghom.app m ((SSet.yonedaEquiv.symm x).app m a)).1.2.app m)
                (SSet.yonedaEquiv (𝟙 _), k) =
              (ghom.app n x).1.2.app m (a, k)
            rw [hx, hnat]
            change (ghom.app n x).1.2.app m
                ((stdSimplex.map (stdSimplex.objEquiv a)).app m (SSet.yonedaEquiv (𝟙 _)), k) =
              (ghom.app n x).1.2.app m (a, k)
            congr 2
            rw [← SSet.yonedaEquiv_comp, Category.id_comp,
              DoublyMarkedSSet.yonedaEquiv_stdSimplex_map]
            exact Equiv.symm_apply_apply _ _ }
      homEquiv_naturality_left_symm f g := hom_ext <| NatTrans.ext <| funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      homEquiv_naturality_right f g := hom_ext <| NatTrans.ext <| funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl (Category.assoc _ _ _).symm) }

variable (S) in
/-- The simplicial tensor and cotensor structure on `DoublyMarkedOver S`. -/
noncomputable def tensorCotensor : SimplicialTensorCotensor (C := DoublyMarkedOver S) :=
  SimplicialTensorCotensor.ofAdjunctions (cotensorObjAdjunction (S := S))
    (tensorHomAdjunction S) isIso_tensorComparison

end HigherAlgebra.BiCartesian.DoublyMarkedOver
