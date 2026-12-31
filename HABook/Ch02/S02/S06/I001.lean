module

public import HASpec.Ch02.S02.S06.I001
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.GeneralizedHypercoverings
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all HigherToposTheory.Chapter1.MappingSpaces
import all HigherToposTheory.Chapter1.SimplicialJoin

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HABook

private noncomputable abbrev pointSlice {B : SSet.{u}} (b : B _⦋0⦌) :=
  leftJoinExtensions (SSet.const b : Δ[0] ⟶ B)

private noncomputable abbrev pointSliceProjection {B : SSet.{u}} (b : B _⦋0⦌) :
    pointSlice b ⟶ B := leftJoinExtensionsProjection (SSet.const b)

private noncomputable def sliceArrow {B : SSet.{u}} {b : B _⦋0⦌} (z : (pointSlice b) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ B :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (leftJoinExtensionsSimplexEquiv (SSet.const b) ⦋0⦌ z).val

set_option backward.isDefEq.respectTransparency false in
private theorem sliceArrow_equivalence_iff_final {B : SSet.{u}} [B.Quasicategory] (b : B _⦋0⦌)
    (z : (pointSlice b) _⦋0⦌) :
    IsEquivalenceEdge (sliceArrow z) ↔ IsFinal (pointSlice b) z := by
  let p : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  let i := simplicialOvercategoryIsoShared p
  have hz : i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) z) = z := i.inv_hom_id_app_apply (op ⦋0⦌) z
  obtain ⟨a, e, he⟩ := exists_overcategoryVertex_eq (i.inv.app (op ⦋0⦌) z)
  have hc : sliceArrow z = SSet.yonedaEquiv.symm e.edge := by
    unfold sliceArrow
    rw [← hz, ← he]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ (i.hom.app (op ⦋0⦌) (overcategoryVertex e)).right = _
    let w := overcategoryVertex e
    let j := SSet.yonedaEquiv.symm w
    let adj := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk p)
    have hw := simplicialJoinUnderRight_homEquiv_app_right (adj.symm (j ≫ i.hom))
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    change ((adj (adj.symm (j ≫ i.hom))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).right = _ at hw
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
      SSet.yonedaEquiv_comp, show SSet.yonedaEquiv j = w from Equiv.apply_symm_apply _ _,
      Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hw
    change ((i.hom.app (op ⦋0⦌) w)).right = (adj.symm (j ≫ i.hom)).right at hw
    rw [simplicialOvercategoryIsoShared_homEquiv p j, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex] at hw
    rw [hw]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm e.edge = _
    exact Iso.inv_hom_id_assoc _ _
  rw [hc, EdgeClass.isEquivalenceEdge_edge_iff]
  refine (isFinal_overcategoryVertex_iff e).symm.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [he] at h
    exact hz ▸ IsFinal.map_iso h i
  · exact he ▸ IsFinal.map_iso h i.symm

private noncomputable abbrev finalPart (B : SSet.{u}) := fullSubcategory B (stronglyFinal B)

set_option backward.isDefEq.respectTransparency false in
private theorem choices_contractible {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (Φ : A ⟶ B) (hΦ : categoricalEquivalences Φ) (b : B _⦋0⦌) :
    let E := fullSubcategory (pointSlice b) fun z ↦
      IsEquivalenceEdge (sliceArrow (HomotopyCategory.objEquiv z))
    let P := pullback Φ (E.ι ≫ pointSliceProjection b)
    P.KanComplex ∧ HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from P) := by
  dsimp only
  have hEq : (fun z : (pointSlice b).HomotopyCategory ↦
      IsEquivalenceEdge (sliceArrow (HomotopyCategory.objEquiv z))) = stronglyFinal (pointSlice b) :=
    funext fun z ↦ propext ((sliceArrow_equivalence_iff_final b _).trans
      (stronglyFinal_iff_isFinal z).symm)
  rw [hEq]
  let D := pointSlice b
  let E := finalPart D
  let t : D ⟶ B := pointSliceProjection b
  let g : (E : SSet.{u}) ⟶ B := E.ι ≫ t
  have ht : quasicategoryIsofibrations t := quasicategoryIsofibrations_of_isRightFibration
    ((isRightFibration_iff_rightFibrations _).2 (rightFibrations_leftJoinExtensionsProjection _))
  let : InnerFibration t := ((quasicategoryIsofibrations_iff _).1 ht).1
  let : D.Quasicategory := quasicategory_of_innerFibration t
  let v := (simplicialOvercategoryIsoShared (SSet.const b : Δ[0] ⟶ B)).hom.app
    (op ⦋0⦌) (overcategoryVertex (Edge.id b))
  have hid : IsIso (HomotopyCategory.homMk (Edge.id b)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hv : IsFinal D v :=
    ((isFinal_overcategoryVertex_iff (Edge.id b)).2 hid).map_iso (simplicialOvercategoryIsoShared _)
  obtain ⟨hEK, hET⟩ := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk v, (stronglyFinal_iff_isFinal _).2 hv⟩
  let : (E : SSet.{u}).KanComplex := hEK
  let : (stronglyFinal D).IsClosedUnderIsomorphisms :=
    { of_iso := fun {x y} i hx ↦
        (stronglyFinal_iff_isFinal y).2
          (isFinal_of_nonempty_iso ((stronglyFinal_iff_isFinal x).1 hx) ⟨i⟩) }
  have hg : quasicategoryIsofibrations g :=
    quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_fullSubcategory_ι _) ht
  let P := pullback Φ g
  let q := pullback.snd Φ g
  let sq := IsPullback.of_hasPullback Φ g
  -- Compare the pullbacks using the equivalence on cores and the slice isofibration.
  have hq : categoricalEquivalences q :=
    categoricalEquivalences_of_pullbackMap sq (IsPullback.id_vert g) hg hg
      ((Category.comp_id _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      hΦ (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      sq.w.symm (Category.comp_id _).symm
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq.flip hg).1
  have hPK : P.KanComplex := (categoricalEquivalences_iff_kanComplex_and_isIso q).1 hq |>.1
  let : P.KanComplex := hPK
  refine ⟨hPK, ?_⟩
  let η : (E : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let tIso := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  have hη : η ≫ tIso.hom = terminal.from _ := terminal.hom_ext _ _
  have hηe : categoricalEquivalences η :=
    categoricalEquivalences.of_postcomp η tIso.hom (categoricalEquivalences.of_isIso _)
      (hη.symm ▸ categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hET))
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from P) (q ≫ η)]
  exact categoricalEquivalences.comp_mem _ _ hq hηe

set_option backward.isDefEq.respectTransparency false in
private theorem sliceArrow_iso {B : SSet.{u}} [B.Quasicategory] {b : B _⦋0⦌}
    {z : (pointSlice b) _⦋0⦌} (hz : IsEquivalenceEdge (sliceArrow z)) :
    Nonempty (HomotopyCategory.mk ((pointSliceProjection b).app (op ⦋0⦌) z) ≅
      HomotopyCategory.mk b) := by
  let t := (leftJoinExtensionsSimplexEquiv (SSet.const b : Δ[0] ⟶ B) ⦋0⦌ z)
  let i := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have hs : stdSimplex.δ (1 : Fin 2) ≫ sliceArrow z =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ t.val := by
    change stdSimplex.δ _ ≫ i.inv ≫ t.val = _
    rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
  have ht : stdSimplex.δ (0 : Fin 2) ≫ sliceArrow z = SSet.const b := by
    change stdSimplex.δ _ ≫ i.inv ≫ t.val = _
    rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
    exact t.property
  let e : Edge ((pointSliceProjection b).app (op ⦋0⦌) z) b :=
    Edge.mk (SSet.yonedaEquiv (sliceArrow z)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hs]
      rfl) (by rw [← stdSimplex.yonedaEquiv_δ_comp, ht, SSet.yonedaEquiv_const])
  have he : IsIso (HomotopyCategory.homMk e) := (EdgeClass.isEquivalenceEdge_edge_iff e).1 (by
    change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (sliceArrow z)))
    simpa only [Equiv.symm_apply_apply] using hz)
  exact ⟨asIso (HomotopyCategory.homMk e)⟩

private noncomputable abbrev Alg {P X S : SSet.{u}} (r : S ⟶ FinitePointed.nerve.{u})
    (a : P ⟶ S) (q : X ⟶ S) := relativeAlgebraSubcomplex r a q

private noncomputable abbrev mapOf {P X S : SSet.{u}} {a : P ⟶ S} {q : X ⟶ S}
    (v : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) : P ⟶ X :=
  (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) v).left

private theorem mapOf_over {P X S : SSet.{u}} {a : P ⟶ S} {q : X ⟶ S}
    (v : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) : mapOf v ≫ q = a :=
  Over.w (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) v)

private theorem mapOf_injective {P X S : SSet.{u}} {a : P ⟶ S} {q : X ⟶ S} :
    Function.Injective (mapOf (a := a) (q := q)) := by
  intro x y h
  apply (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q)).injective
  exact Over.OverMorphism.ext h

private noncomputable def pullbackFamily {O C P X K : SSet.{u}} (p : C ⟶ O)
    (a : P ⟶ O) (q : X ⟶ O) (ev : { f : P ⊗ K ⟶ X // f ≫ q = fst P K ≫ a }) :
    pullback a p ⊗ K ⟶ pullback q p :=
  pullback.lift ((pullback.fst a p ▷ K) ≫ ev.val)
    (fst (pullback a p) K ≫ pullback.snd a p) (by
      rw [Category.assoc, ev.property, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        Category.assoc, Category.assoc, pullback.condition])

-- This is the evaluation formula in the reviewed statement.
private noncomputable def compFun {O C Ct Ot P : SSet.{u}} (p : C ⟶ O) (qC : Ct ⟶ C) (qO : Ot ⟶ O)
    (α : pullback qO p ⟶ Ct) (hα : α ≫ qC = pullback.snd qO p) (f : P ⟶ O) :
    overMappingSpace (Over.mk f) (Over.mk qO) ⟶ overMappingSpace (Over.mk (pullback.snd f p)) (Over.mk qC) :=
  let Fun := overMappingSpace (Over.mk f) (Over.mk qO)
  let ev := overMappingSpaceHomEquiv (Over.mk f) (Over.mk qO) Fun (𝟙 _)
  let toPb := pullbackFamily p f qO ev
  (overMappingSpaceHomEquiv (Over.mk (pullback.snd f p)) (Over.mk qC) Fun).symm
    ⟨toPb ≫ α, by
      dsimp only [Over.mk_left, Over.mk_hom]
      rw [Category.assoc, hα]
      exact pullback.lift_snd _ _ _⟩

private noncomputable def baseChangeMap {O C P X : SSet.{u}} (p : C ⟶ O)
    {a : P ⟶ O} {q : X ⟶ O} (k : P ⟶ X) (hk : k ≫ q = a) : pullback a p ⟶ pullback q p :=
  pullback.lift (pullback.fst a p ≫ k) (pullback.snd a p)
    (by rw [Category.assoc, hk, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
private theorem family_naturality {S A X K L : SSet.{u}} (a : A ⟶ S) (q : X ⟶ S)
    (g : K ⟶ overMappingSpace (Over.mk a) (Over.mk q)) (k : L ⟶ K) :
    (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) L (k ≫ g)).val =
      A ◁ k ≫ (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) K g).val :=
  sectionSpaceHomEquiv_comp_parameter q a g k

private theorem family_vertex {S A X : SSet.{u}} (a : A ⟶ S) (q : X ⟶ S)
    (v : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) :
    (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) Δ[0] (SSet.yonedaEquiv.symm v)).val =
      fst A Δ[0] ≫ mapOf v := by
  change _ = fst (Over.mk a).left Δ[0] ≫
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) v).left
  simpa only [Equiv.symm_apply_apply] using overMappingSpaceVertexEquiv_symm_apply
    (Over.mk a) (Over.mk q) (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk q) v)

set_option backward.isDefEq.respectTransparency false in
private theorem compFun_vertex {O C Ct X P : SSet.{u}} (p : C ⟶ O) (qC : Ct ⟶ C) (q : X ⟶ O)
    (α : pullback q p ⟶ Ct) (hα : α ≫ qC = pullback.snd q p) (a : P ⟶ O)
    (v : (overMappingSpace (Over.mk a) (Over.mk q)) _⦋0⦌) :
    mapOf ((compFun p qC q α hα a).app (op ⦋0⦌) v) =
      baseChangeMap p (mapOf v) (mapOf_over v) ≫ α := by
  let K := overMappingSpace (Over.mk a) (Over.mk q)
  let l := SSet.yonedaEquiv.symm v
  let ev := (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) K (𝟙 _)).val
  let f := compFun p qC q α hα a
  let Q := pullback a p
  let b := pullback.snd a p
  have he : P ◁ l ≫ ev = fst P Δ[0] ≫ mapOf v := by
    rw [← family_naturality, Category.comp_id]
    exact family_vertex _ _ _
  have H := family_naturality b qC f l
  rw [SSet.yonedaEquiv_symm_comp, family_vertex] at H
  change fst Q Δ[0] ≫ mapOf (f.app (op ⦋0⦌) v) = _ at H
  let T := pullbackFamily p a q (overMappingSpaceHomEquiv (Over.mk a) (Over.mk q) K (𝟙 _))
  have hr : (overMappingSpaceHomEquiv (Over.mk b) (Over.mk qC) K f).val = T ≫ α := by
    dsimp only [f, compFun]
    rw [Equiv.apply_symm_apply]
  rw [hr, ← Category.assoc] at H
  have : Epi (fst Q Δ[0]) := epi_of_epi_fac (CartesianMonoidalCategory.lift_fst
    (𝟙 Q) (stdSimplex.isTerminalObj₀.from Q))
  apply (cancel_epi (fst Q Δ[0])).1
  rw [H, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · unfold T pullbackFamily baseChangeMap
    simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc (Q ◁ l) (pullback.fst a p ▷ K),
      whisker_exchange, Category.assoc, he, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · unfold T pullbackFamily baseChangeMap
    simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private abbrev Compatible {O C Ct X P : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
    (p : C ⟶ O) (qC : Ct ⟶ C) (q : X ⟶ O)
    (α : pullback q p ⟶ Ct) (hα : α ≫ qC = pullback.snd q p) (a : P ⟶ O)
    (F : (Alg r a q : SSet.{u}) ⟶ (Alg (p ≫ r) (pullback.snd a p) qC : SSet.{u})) : Prop :=
  F ≫ (Alg (p ≫ r) (pullback.snd a p) qC).ι = (Alg r a q).ι ≫ compFun p qC q α hα a

private theorem compatible_vertex {O C Ct X P : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {p : C ⟶ O} {qC : Ct ⟶ C} {q : X ⟶ O}
    {α : pullback q p ⟶ Ct} {hα : α ≫ qC = pullback.snd q p} {a : P ⟶ O}
    {F : (Alg r a q : SSet.{u}) ⟶ (Alg (p ≫ r) (pullback.snd a p) qC : SSet.{u})}
    (hF : Compatible r p qC q α hα a F) (v : (Alg r a q : SSet.{u}) _⦋0⦌) :
    mapOf (F.app (op ⦋0⦌) v).val = baseChangeMap p (mapOf v.val) (mapOf_over v.val) ≫ α := by
  have h := ConcreteCategory.congr_hom (congr_app hF (op ⦋0⦌)) v
  change (F.app (op ⦋0⦌) v).val = (compFun p qC q α hα a).app (op ⦋0⦌) v.val at h
  rw [h, compFun_vertex]

private theorem algMap_injective {S A X : SSet.{u}} {r : S ⟶ FinitePointed.nerve.{u}}
    {a : A ⟶ S} {q : X ⟶ S} :
    Function.Injective (fun v : (Alg r a q : SSet.{u}) _⦋0⦌ ↦ mapOf v.val) :=
  fun _ _ h ↦ Subtype.ext (mapOf_injective h)

private theorem algMap_property {S A X : SSet.{u}} {r : S ⟶ FinitePointed.nerve.{u}}
    {a : A ⟶ S} {q : X ⟶ S} (v : (Alg r a q : SSet.{u}) _⦋0⦌) :
    IsOperadMap (a ≫ r) (q ≫ r) (mapOf v.val) := by
  let P : ObjectProperty (overMappingSpace (Over.mk a) (Over.mk q)).HomotopyCategory :=
    fun z ↦ IsOperadMap (a ≫ r) (q ≫ r) (mapOf (HomotopyCategory.objEquiv z))
  exact (HigherToposTheory.mem_fullSubcategory_obj_zero P v.val).1 v.property

private theorem exists_algVertex {S A X : SSet.{u}} {r : S ⟶ FinitePointed.nerve.{u}}
    {a : A ⟶ S} {q : X ⟶ S} {k : A ⟶ X}
    (hk : k ≫ q = a) (hop : IsOperadMap (a ≫ r) (q ≫ r) k) :
    ∃ v : (Alg r a q : SSet.{u}) _⦋0⦌, mapOf v.val = k := by
  obtain ⟨v, -, hv⟩ := exists_mapsOverInclusion_app_eq k hk hop
  exact ⟨v, hv⟩

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_vertex {S A B X : SSet.{u}} (k : A ⟶ B) (b : B ⟶ S) (q : X ⟶ S)
    (v : (overMappingSpace (Over.mk b) (Over.mk q)) _⦋0⦌) :
    mapOf ((sectionSpaceRestriction k q b).app (op ⦋0⦌) v) = k ≫ mapOf v := by
  have h := sectionSpaceHomEquiv_comp_restriction q b k (SSet.yonedaEquiv.symm v)
  change (overMappingSpaceHomEquiv (Over.mk (k ≫ b)) (Over.mk q) Δ[0]
      (SSet.yonedaEquiv.symm v ≫ sectionSpaceRestriction k q b)).val =
    k ▷ Δ[0] ≫ (overMappingSpaceHomEquiv (Over.mk b) (Over.mk q) Δ[0]
      (SSet.yonedaEquiv.symm v)).val at h
  rw [SSet.yonedaEquiv_symm_comp, family_vertex, family_vertex,
    CartesianMonoidalCategory.whiskerRight_fst_assoc] at h
  have : Epi (fst A (Δ[0] : SSet.{u})) := epi_of_epi_fac
    (CartesianMonoidalCategory.lift_fst (𝟙 A) (stdSimplex.isTerminalObj₀.from A))
  exact (cancel_epi _).1 h

set_option backward.isDefEq.respectTransparency false in
private theorem algIso_restrict {S A B X : SSet.{u}} {r : S ⟶ FinitePointed.nerve.{u}}
    {a : A ⟶ S} {b : B ⟶ S} {q : X ⟶ S} [InnerFibration q] (k : A ⟶ B) (hk : k ≫ b = a)
    {x y : (Alg r b q : SSet.{u}) _⦋0⦌} {x' y' : (Alg r a q : SSet.{u}) _⦋0⦌}
    (hx : mapOf x'.val = k ≫ mapOf x.val) (hy : mapOf y'.val = k ≫ mapOf y.val)
    (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    Nonempty (HomotopyCategory.mk x' ≅ HomotopyCategory.mk y') := by
  subst a
  let R := sectionSpaceRestriction k q b
  have hx' : R.app (op ⦋0⦌) x.val = x'.val :=
    mapOf_injective ((restrict_vertex k b q x.val).trans hx.symm)
  have hy' : R.app (op ⦋0⦌) y.val = y'.val :=
    mapOf_injective ((restrict_vertex k b q y.val).trans hy.symm)
  let : (overMappingSpace (Over.mk (k ≫ b)) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q _
  let P : ObjectProperty (overMappingSpace (Over.mk (k ≫ b)) (Over.mk q)).HomotopyCategory :=
    fun z ↦ IsOperadMap ((k ≫ b) ≫ r) (q ≫ r) (mapOf (HomotopyCategory.objEquiv z))
  let FF := (HigherToposTheory.isFullyFaithful_fullSubcategory_ι P).ordinary.some
  obtain ⟨i⟩ := h
  have j := (mapHomotopyCategory R).mapIso ((mapHomotopyCategory (Alg r b q).ι).mapIso i)
  change HomotopyCategory.mk (R.app (op ⦋0⦌) x.val) ≅
    HomotopyCategory.mk (R.app (op ⦋0⦌) y.val) at j
  rw [hx', hy'] at j
  exact ⟨FF.preimageIso j⟩

private theorem baseChangeMap_comp {O C A B D : SSet.{u}} (p : C ⟶ O)
    {a : A ⟶ O} {b : B ⟶ O} {d : D ⟶ O} (k : A ⟶ B) (l : B ⟶ D)
    (hk : k ≫ b = a) (hl : l ≫ d = b) :
    baseChangeMap p (k ≫ l) (show (k ≫ l) ≫ d = a from by rw [Category.assoc, hl, hk]) =
      baseChangeMap p k hk ≫ baseChangeMap p l hl := by
  apply pullback.hom_ext <;> simp [baseChangeMap]

private theorem baseChangeMap_congr {O C A B : SSet.{u}} (p : C ⟶ O)
    {a : A ⟶ O} {b : B ⟶ O} {k l : A ⟶ B} (hk : k ≫ b = a) (hl : l ≫ b = a)
    (h : k = l) : baseChangeMap p k hk = baseChangeMap p l hl := by
  subst l
  rfl

private theorem baseChangeMap_id {O C A : SSet.{u}} (p : C ⟶ O) (a : A ⟶ O) :
    baseChangeMap p (𝟙 A) (Category.id_comp a) = 𝟙 (pullback a p) := by
  apply pullback.hom_ext <;> simp [baseChangeMap]

private theorem algIso_class {S A X : SSet.{u}} {r : S ⟶ FinitePointed.nerve.{u}}
    {a : A ⟶ S} {q : X ⟶ S} {x y : (Alg r a q : SSet.{u}) _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    functionSpaceIsoClass (mapOf x.val) = functionSpaceIsoClass (mapOf y.val) := by
  let K := mapsOverInclusion a q (IsOperadMap (a ≫ r) (q ≫ r))
  have hx : K.app (op ⦋0⦌) x = functionSpaceVertexEquiv A X (mapOf x.val) :=
    (Equiv.symm_apply_eq _).1 (functionSpaceVertexEquiv_symm_mapsOverInclusion x)
  have hy : K.app (op ⦋0⦌) y = functionSpaceVertexEquiv A X (mapOf y.val) :=
    (Equiv.symm_apply_eq _).1 (functionSpaceVertexEquiv_symm_mapsOverInclusion y)
  unfold functionSpaceIsoClass
  rw [← hx, ← hy]
  obtain ⟨i⟩ := h
  exact Quotient.sound ⟨(mapHomotopyCategory K).mapIso i⟩

private noncomputable abbrev NormValues {O C Ct A : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
    (p : C ⟶ O) (qC : Ct ⟶ C) (a : A ⟶ O) :=
  (Alg (p ≫ r) (pullback.snd a p) qC : SSet.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem composite_class {O C Ct A B : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
    {qC : Ct ⟶ C} {a : A ⟶ O} {b : B ⟶ O} [InnerFibration qC]
    {α : pullback a p ⟶ Ct} {β : pullback b p ⟶ Ct}
    {hα : α ≫ qC = pullback.snd a p} {hβ : β ≫ qC = pullback.snd b p}
    [(Alg r a a : SSet.{u}).Quasicategory] [(NormValues r p qC a).Quasicategory]
    {Faa : (Alg r a a : SSet.{u}) ⟶ NormValues r p qC a}
    {Fab : (Alg r a b : SSet.{u}) ⟶ NormValues r p qC a}
    {Fba : (Alg r b a : SSet.{u}) ⟶ NormValues r p qC b}
    (hFaa : Compatible r p qC a α hα a Faa) (eFaa : categoricalEquivalences Faa)
    (hFab : Compatible r p qC b β hβ a Fab) (hFba : Compatible r p qC a α hα b Fba)
    (x : (Alg r a b : SSet.{u}) _⦋0⦌) (y : (Alg r b a : SSet.{u}) _⦋0⦌)
    (vα : (NormValues r p qC a) _⦋0⦌) (vβ : (NormValues r p qC b) _⦋0⦌)
    (hvα : mapOf vα.val = α) (hvβ : mapOf vβ.val = β)
    (hx : Nonempty (HomotopyCategory.mk (Fab.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk vα))
    (hy : Nonempty (HomotopyCategory.mk (Fba.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk vβ)) :
    functionSpaceIsoClass (mapOf x.val ≫ mapOf y.val) = functionSpaceIsoClass (𝟙 A) := by
  let e := mapOf x.val
  let d := mapOf y.val
  let he : e ≫ b = a := mapOf_over x.val
  let hd : d ≫ a = b := mapOf_over y.val
  obtain ⟨vId, hvId⟩ := exists_algVertex (Category.id_comp a) (IsOperadMap.id (a ≫ r))
  obtain ⟨vComp, hvComp⟩ := exists_algVertex
    (show (e ≫ d) ≫ a = a from by rw [Category.assoc, hd, he])
    ((algMap_property x).comp (algMap_property y))
  have hId : Faa.app (op ⦋0⦌) vId = vα := by
    apply algMap_injective (r := p ≫ r)
    change mapOf (Faa.app (op ⦋0⦌) vId).val = mapOf vα.val
    rw [compatible_vertex hFaa vId, hvα]
    rw [baseChangeMap_congr _ _ (Category.id_comp a) hvId, baseChangeMap_id, Category.id_comp]
  have hComp : mapOf (Faa.app (op ⦋0⦌) vComp).val =
      baseChangeMap p e he ≫ mapOf (Fba.app (op ⦋0⦌) y).val := by
    rw [compatible_vertex hFaa vComp, compatible_vertex hFba y]
    have hw : (e ≫ d) ≫ a = a := by rw [Category.assoc, hd, he]
    rw [baseChangeMap_congr _ _ hw hvComp, baseChangeMap_comp p e d he hd, Category.assoc]
  have hRest : mapOf (Fab.app (op ⦋0⦌) x).val =
      baseChangeMap p e he ≫ mapOf vβ.val := by
    rw [compatible_vertex hFab x, hvβ]
  obtain ⟨i⟩ := algIso_restrict (baseChangeMap p e he) (pullback.lift_snd _ _ _) hComp hRest hy
  obtain ⟨j⟩ := hx
  let F := mapHomotopyCategory Faa
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences eFaa
  let FF := Functor.FullyFaithful.ofFullyFaithful F
  have t := i ≪≫ j ≪≫ eqToIso (congrArg HomotopyCategory.mk hId.symm)
  change F.obj (HomotopyCategory.mk vComp) ≅ F.obj (HomotopyCategory.mk vId) at t
  have hclass := algIso_class (r := r) ⟨FF.preimageIso t⟩
  rwa [hvComp, hvId] at hclass

private theorem exists_comparison_vertex {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {F : A ⟶ B} (hF : categoricalEquivalences F) (b : B _⦋0⦌) :
    ∃ a : A _⦋0⦌, Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk b) := by
  let : (mapHomotopyCategory F).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hF
  obtain ⟨x, i⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory F) (HomotopyCategory.mk b)
  obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  exact ⟨a, i⟩

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two operadic norms are compared by a contractible Kan complex of equivalences. -/
public theorem operadNorm : HASpec.operadNorm.{u} := by
  unfold HASpec.operadNorm
  dsimp only
  intro O C Ct A B hOq hCq hCtq hAq hBq r p qC a b α β
    hO hp hCt hqC hA ha hB hb hNormA hNormB hβ Fab hFab vα hvα
  change IsOperadFibration (qC ≫ p ≫ r) (p ≫ r) qC at hqC
  change IsOperadFibration (a ≫ r) r a at ha
  change IsOperadFibration (b ≫ r) r b at hb
  change IsInfinityOperad (a ≫ r) at hA
  change IsInfinityOperad (b ≫ r) at hB
  change ((Alg r a b : SSet.{u}) ⟶ NormValues r p qC a) at Fab
  change (NormValues r p qC a) _⦋0⦌ at vα
  change Compatible r p qC b β hβ a Fab at hFab
  change mapOf vα.val = α at hvα
  obtain ⟨hα, hαop, normA⟩ := hNormA
  obtain ⟨hβ', hβop, normB⟩ := hNormB
  obtain ⟨Fab', hFab', eFab'⟩ := normB A a hA ha.1
  have eFab : categoricalEquivalences Fab := by
    have h : Fab = Fab' := (cancel_mono (Alg (p ≫ r) (pullback.snd a p) qC).ι).1
      (hFab.trans hFab'.symm)
    exact h ▸ eFab'
  let : InnerFibration qC := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hqC.2
  let : (Alg r a b : SSet.{u}).Quasicategory := hb.quasicategory_relativeAlgebraSubcomplex
  let : (NormValues r p qC a).Quasicategory := hqC.quasicategory_relativeAlgebraSubcomplex
  let E := fullSubcategory (pointSlice vα) fun z ↦
    IsEquivalenceEdge (sliceArrow (HomotopyCategory.objEquiv z))
  let g := E.ι ≫ pointSliceProjection vα
  let P := pullback Fab g
  have hChoices : P.KanComplex ∧ HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from P) :=
    choices_contractible (A := (Alg r a b : SSet.{u})) (B := NormValues r p qC a) Fab eFab vα
  refine ⟨hChoices.1, hChoices.2, ?_⟩
  intro c
  change P _⦋0⦌ at c
  let x := (pullback.fst Fab g).app (op ⦋0⦌) c
  let z := (pullback.snd Fab g).app (op ⦋0⦌) c
  have hz : IsEquivalenceEdge (sliceArrow z.val) :=
    (mem_fullSubcategory_obj_zero _ _).1 z.property
  have hx : Fab.app (op ⦋0⦌) x = (pointSliceProjection vα).app (op ⦋0⦌) z.val :=
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := Fab) (g := g)) (op ⦋0⦌)) c
  have hxIso : Nonempty (HomotopyCategory.mk (Fab.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk vα) := by
    rw [hx]
    exact sliceArrow_iso hz
  -- Use the universal property at the other norm object to obtain the inverse.
  obtain ⟨vβ, hvβ⟩ := exists_algVertex (r := p ≫ r) (a := pullback.snd b p) (q := qC) hβ hβop
  obtain ⟨Fba, hFba, eFba⟩ := normA B b hB hb.1
  obtain ⟨Faa, hFaa, eFaa⟩ := normA A a hA ha.1
  obtain ⟨Fbb, hFbb, eFbb⟩ := normB B b hB hb.1
  let : (Alg r b a : SSet.{u}).Quasicategory := ha.quasicategory_relativeAlgebraSubcomplex
  let : (Alg r a a : SSet.{u}).Quasicategory := ha.quasicategory_relativeAlgebraSubcomplex
  let : (Alg r b b : SSet.{u}).Quasicategory := hb.quasicategory_relativeAlgebraSubcomplex
  let : (NormValues r p qC b).Quasicategory := hqC.quasicategory_relativeAlgebraSubcomplex
  obtain ⟨y, hyIso⟩ := exists_comparison_vertex (A := (Alg r b a : SSet.{u}))
    (B := NormValues r p qC b) eFba vβ
  change categoricalEquivalences (mapOf x.val)
  apply (categoricalEquivalences_iff_exists_inverse _).2
  refine ⟨mapOf y.val, ?_, ?_⟩
  · exact composite_class (hα := hα) (hβ := hβ) hFaa eFaa hFab hFba x y vα vβ hvα hvβ hxIso hyIso
  · exact composite_class (hα := hβ) (hβ := hα) hFbb eFbb hFba hFab y x vβ vα hvβ hvα hyIso hxIso

end HABook
