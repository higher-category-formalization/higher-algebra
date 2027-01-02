module

public import HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces
public import HigherAlgebra.Quasicategory.MappingSpaceProduct
import HigherAlgebra.Quasicategory.MappingSpaceComponents
public import LeanFormalizations.Quasicategories.WeakContractibility
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Parts of mapping spaces in the homotopy category of spaces

Let `p : X ⟶ N(B)` be a map from a quasicategory to the nerve of a category. The mapping space from
`x` to `y` is the disjoint union of its parts `mappingSpaceOver p x y f` over the morphisms `f` of
`B`. Here we compute with maps between these parts in the homotopy category of spaces. A map of
parts *restricts* a map `t` of mapping spaces if it is compatible with `t` and the inclusions
(`RestrictsTo`). There is at most one such map (`RestrictsTo.unique`), so an equation between maps
of parts follows from the equation between the maps of mapping spaces.

A family of maps with the same source is a *homotopy product* (`IsHomotopyProduct`) if it is a
product cone in the homotopy category. The decomposition of mapping spaces in an ∞-operad has this
property (`isHomotopyProduct_of_isMappingSpaceProduct`), and a map between two homotopy products is
an isomorphism if it is one on all factors (`IsHomotopyProduct.isIso`).
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet Limits Opposite SSet
open HigherToposTheory (SimplicialGeometricHomotopyCategory simplicialGeometricWeakEquivalences
  simplicialGeometricWeakEquivalences_of_anodyneExtensions homotopyEnrichmentEdge homotopyHomMap
  homotopyHomPostcompose homotopyHomPrecompose homotopyMappingSpace rightMappingSpaceHomotopyIso
  rightMappingSpaceHomotopyIso_naturality rightMappingSpaceHomotopyIso_postcompose
  rightMappingSpaceHomotopyIso_postcompose_assoc toSimplicialGeometricHomotopyCategory
  surjective_map_into_kan_of_geometric_localization
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (kanReplacement kanReplacementUnit
  anodyneExtensions_kanReplacementUnit kanComplex_kanReplacement HasSimplicialHomotopyInverse
  IsWeaklyContractible
  isIso_toKanHomotopyCategory_map_iff_of_kan kanComplex_pi
  rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv
  rightMappingSpace_kanComplex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraOperads

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

/-! ### Composition and functoriality in the homotopy category of spaces -/

section

variable {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}

/-- Precomposition with a composite, where the composite is given in the homotopy category. -/
theorem precompose_of_homMk {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) (w : X _⦋0⦌) :
    homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V X w) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V X w) =
      homotopyHomPrecompose (homotopyEnrichmentEdge e₃) (V X w) :=
  homotopyHomPrecompose_comp (nonempty_compStruct_iff.2 h).some w

/-- Postcomposition with a composite, where the composite is given in the homotopy category. -/
theorem postcompose_of_homMk {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) (w : X _⦋0⦌) :
    homotopyHomPostcompose (V X w) (homotopyEnrichmentEdge e₁) ≫
        homotopyHomPostcompose (V X w) (homotopyEnrichmentEdge e₂) =
      homotopyHomPostcompose (V X w) (homotopyEnrichmentEdge e₃) := by
  have := rightMappingSpace_kanComplex w z
  rw [← cancel_epi (rightMappingSpaceHomotopyIso w x).hom,
    ← rightMappingSpaceHomotopyIso_postcompose_assoc, ← rightMappingSpaceHomotopyIso_postcompose,
    ← rightMappingSpaceHomotopyIso_postcompose, ← Functor.map_comp_assoc]
  exact congrArg (· ≫ _) ((map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2
    (nonempty_homotopy_postcompose_comp w (nonempty_compStruct_iff.2 h).some))

/-- Postcomposition with an identity edge is the identity. -/
theorem postcompose_id (w x : X _⦋0⦌) :
    homotopyHomPostcompose (V X w) (homotopyEnrichmentEdge (Edge.id x)) =
      𝟙 (homotopyMappingSpace X w x) := by
  have := rightMappingSpace_kanComplex w x
  have hid : (Q).map (rightMappingSpacePostcompose w (Edge.id x)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 ?_
    rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy,
      CategoryTheory.Functor.map_id]
    exact HigherToposTheory.rightMappingSpacePostcompose_id_in_homotopyCategory w x
  rw [← cancel_epi (rightMappingSpaceHomotopyIso w x).hom,
    ← rightMappingSpaceHomotopyIso_postcompose, hid, Category.id_comp, Category.comp_id]

/-- The identity induces the identity on mapping spaces. -/
theorem homotopyHomMap_id (x y : X _⦋0⦌) :
    homotopyHomMap (𝟙 X) (x := x) (y := y) rfl rfl = 𝟙 (homotopyMappingSpace X x y) := by
  have h' := rightMappingSpaceHomotopyIso_naturality (𝟙 X) x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_id, CategoryTheory.Functor.map_id,
    Category.id_comp] at h'
  exact ((cancel_epi (rightMappingSpaceHomotopyIso x y).hom).1
    ((Category.comp_id _).trans h')).symm

end

/-! ### Maps of parts -/

section

variable {B B' B'' : Type u} [SmallCategory B] [SmallCategory B'] [SmallCategory B'']
  {X Y Z : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]

/-- The inclusion of the part over `f` of a mapping space, in the homotopy category of spaces. -/
noncomputable def partInclusion (p : X ⟶ nerve B) (x y : X _⦋0⦌) {M N : B} (f : M ⟶ N) :
    (Q).obj (mappingSpaceOver p x y f : SSet.{u}) ⟶ homotopyMappingSpace X x y :=
  (Q).map (mappingSpaceOver p x y f).ι ≫ (rightMappingSpaceHomotopyIso x y).hom

variable {p : X ⟶ nerve B} {q : Y ⟶ nerve B'} {r : Z ⟶ nerve B''}
  {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌} {x'' y'' : Z _⦋0⦌}
  {M N : B} {f : M ⟶ N} {M' N' : B'} {f' : M' ⟶ N'} {M'' N'' : B''} {f'' : M'' ⟶ N''}

/-- A map from the part over `f` to the part over `f'` restricts the map `t` of mapping spaces if it
is compatible with `t` and the inclusions of the parts. -/
def RestrictsTo (θ : (Q).obj (mappingSpaceOver p x y f : SSet.{u}) ⟶
    (Q).obj (mappingSpaceOver q x' y' f' : SSet.{u}))
    (t : homotopyMappingSpace X x y ⟶ homotopyMappingSpace Y x' y') : Prop :=
  θ ≫ partInclusion q x' y' f' = partInclusion p x y f ≫ t

/-- A map of mapping spaces has at most one restriction to given parts. -/
theorem RestrictsTo.unique {θ θ' : (Q).obj (mappingSpaceOver p x y f : SSet.{u}) ⟶
    (Q).obj (mappingSpaceOver q x' y' f' : SSet.{u})}
    {t : homotopyMappingSpace X x y ⟶ homotopyMappingSpace Y x' y'} (h : RestrictsTo θ t)
    (h' : RestrictsTo θ' t) :
    θ = θ' :=
  cancel_mono_mappingSpaceOver_ι (h.trans h'.symm)

/-- Restrictions are compatible with composition. -/
theorem RestrictsTo.comp {θ : (Q).obj (mappingSpaceOver p x y f : SSet.{u}) ⟶
    (Q).obj (mappingSpaceOver q x' y' f' : SSet.{u})}
    {θ' : (Q).obj (mappingSpaceOver q x' y' f' : SSet.{u}) ⟶
      (Q).obj (mappingSpaceOver r x'' y'' f'' : SSet.{u})}
    {t : homotopyMappingSpace X x y ⟶ homotopyMappingSpace Y x' y'}
    {t' : homotopyMappingSpace Y x' y' ⟶ homotopyMappingSpace Z x'' y''}
    (h : RestrictsTo θ t) (h' : RestrictsTo θ' t') : RestrictsTo (θ ≫ θ') (t ≫ t') := by
  rw [RestrictsTo, Category.assoc, h', ← Category.assoc, h, Category.assoc]

/-- The identity of a part restricts the identity. -/
theorem RestrictsTo.id : RestrictsTo (𝟙 ((Q).obj (mappingSpaceOver p x y f : SSet.{u})))
    (𝟙 (homotopyMappingSpace X x y)) :=
  (Category.id_comp _).trans (Category.comp_id _).symm

/-- A map of parts that is the restriction of the map of mapping spaces given by `F`. -/
theorem restrictsTo_map (F : X ⟶ Y) {l : (mappingSpaceOver p x y f : SSet.{u}) ⟶
      (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f' : SSet.{u})}
    (hl : l ≫ (mappingSpaceOver q _ _ f').ι =
      (mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y) :
    RestrictsTo ((Q).map l) (homotopyHomMap F (x := x) (y := y) rfl rfl) := by
  rw [RestrictsTo, partInclusion, partInclusion, ← Functor.map_comp_assoc, hl, Functor.map_comp,
    Category.assoc, rightMappingSpaceHomotopyIso_naturality, Category.assoc]

/-- A map of quasicategories that sends edges over `f` to edges over `f'` gives a map of parts. -/
theorem exists_restrictsTo_map (F : X ⟶ Y)
    (hF : ∀ e : Edge x y, EdgeOver p e f → EdgeOver q (e.map F) f') :
    ∃ l : (mappingSpaceOver p x y f : SSet.{u}) ⟶
        (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f' : SSet.{u}),
      l ≫ (mappingSpaceOver q _ _ f').ι =
          (mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y ∧
        RestrictsTo ((Q).map l) (homotopyHomMap F (x := x) (y := y) rfl rfl) := by
  let l : (mappingSpaceOver p x y f : SSet.{u}) ⟶
      (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f' : SSet.{u}) :=
    Subcomplex.lift ((mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y)
      (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
        change EdgeOver q (rightMappingSpaceVertexEquiv _ _
          ((rightMappingSpaceMap F x y).app (op ⦋0⦌) s.1)) f'
        rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
        exact hF _ (mem_mappingSpaceOver_zero.1 s.2))
  exact ⟨l, Subcomplex.lift_ι _ _, restrictsTo_map F (Subcomplex.lift_ι _ _)⟩

variable {z : X _⦋0⦌} {L : B}

/-- Postcomposition with an edge over `g` gives a map from the part over `f` to the part over
`f ≫ g`. -/
theorem restrictsTo_postcompose (w : X _⦋0⦌) {f : L ⟶ M} {g : M ⟶ N} {h : L ⟶ N} {e : Edge y z}
    (he : EdgeOver p e g) (hfg : f ≫ g = h) :
    RestrictsTo ((Q).map (mappingSpaceOverPostcompose w e he hfg))
      (homotopyHomPostcompose (V X w) (homotopyEnrichmentEdge e)) := by
  rw [RestrictsTo, partInclusion, partInclusion, ← Functor.map_comp_assoc,
    mappingSpaceOverPostcompose_ι, Functor.map_comp, Category.assoc,
    rightMappingSpaceHomotopyIso_postcompose, Category.assoc]

/-- Precomposition with an edge over `g` gives a map from the part over `f` to the part over
`g ≫ f`. -/
theorem exists_restrictsTo_precompose (w : X _⦋0⦌) {g : L ⟶ M} {f : M ⟶ N} {h : L ⟶ N}
    {e : Edge y z} (he : EdgeOver p e g) (hgf : g ≫ f = h) :
    ∃ θ : (Q).obj (mappingSpaceOver p z w f : SSet.{u}) ⟶
        (Q).obj (mappingSpaceOver p y w h : SSet.{u}),
      RestrictsTo θ (homotopyHomPrecompose (homotopyEnrichmentEdge e) (V X w)) := by
  obtain ⟨θ, hθ⟩ := exists_ordinary_comparison_eq (z := w) he f hgf
  exact ⟨(Q).map θ, by rw [RestrictsTo, partInclusion, partInclusion, Category.assoc, hθ]⟩

/-- Precomposition with a coCartesian edge over `g` is an isomorphism from the part over `f` to the
part over `g ≫ f`. -/
theorem isIso_of_restrictsTo_precompose {w : X _⦋0⦌} {g : L ⟶ M} {f : M ⟶ N} {h : L ⟶ N}
    {e : Edge y z} (he : IsCocartesianLift p e g) (hgf : g ≫ f = h)
    (hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ N)
    {θ : (Q).obj (mappingSpaceOver p z w f : SSet.{u}) ⟶
      (Q).obj (mappingSpaceOver p y w h : SSet.{u})}
    (hθ : RestrictsTo θ (homotopyHomPrecompose (homotopyEnrichmentEdge e) (V X w))) :
    IsIso θ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_cocartesianPrecomposition_eq he f hgf hw
  have : IsIso ((Q).map φ) := (isIso_toSimplicialGeometricHomotopyCategory_map_iff φ).2 hφ'
  rwa [hθ.unique (θ' := (Q).map φ) (by
    rw [RestrictsTo, partInclusion, partInclusion, Category.assoc, hφ])]

end

/-! ### Products in the homotopy category -/

section

variable {J : Type u} {A A' : SSet.{u}} {K K' : J → SSet.{u}}

/-- Every object of the homotopy category of spaces is the image of a Kan complex. -/
private theorem exists_kan (Y : SimplicialGeometricHomotopyCategory.{u}) :
    ∃ (Z : SSet.{u}) (_ : Z.KanComplex), Nonempty ((Q).obj Z ≅ Y) := by
  have : (Q).EssSurj := Localization.essSurj _ simplicialGeometricWeakEquivalences
  let X := (Q).objPreimage Y
  have hu : simplicialGeometricWeakEquivalences (kanReplacementUnit.app X) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_kanReplacementUnit X)
  have : IsIso ((Q).map (kanReplacementUnit.app X)) :=
    Localization.inverts (Q) simplicialGeometricWeakEquivalences _ hu
  exact ⟨kanReplacement.obj X, kanComplex_kanReplacement X,
    ⟨(asIso ((Q).map (kanReplacementUnit.app X))).symm ≪≫ (Q).objObjPreimageIso Y⟩⟩

/-- The maps `φ j` form a product cone in the homotopy category of spaces. -/
def IsHomotopyProduct (φ : ∀ j, (Q).obj A ⟶ (Q).obj (K j)) : Prop :=
  Nonempty (IsLimit (Fan.mk ((Q).obj A) φ))

/-- The components of a homotopy equivalence to a product of Kan complexes form a homotopy
product. -/
theorem isHomotopyProduct_of_lift [A.KanComplex] [∀ j, (K j).KanComplex] {φ : ∀ j, A ⟶ K j}
    (h : HasSimplicialHomotopyInverse (Pi.lift φ)) : IsHomotopyProduct fun j ↦ (Q).map (φ j) := by
  have : (∏ᶜ K).KanComplex := kanComplex_pi K fun _ ↦ inferInstance
  have hφ : IsIso ((Q).map (Pi.lift φ)) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 h
  have hπ (j) : (Q).map (φ j) = (Q).map (Pi.lift φ) ≫ (Q).map (Pi.π K j) := by
    rw [← Functor.map_comp, Limits.Pi.lift_comp_π]
  have H (Y : SimplicialGeometricHomotopyCategory.{u}) (g : ∀ j, Y ⟶ (Q).obj (K j)) :
      ∃! k : Y ⟶ (Q).obj A, ∀ j, k ≫ (Q).map (φ j) = g j := by
    obtain ⟨Z, _, ⟨i⟩⟩ := exists_kan Y
    choose g' hg' using fun j ↦ surjective_map_into_kan_of_geometric_localization Q (i.hom ≫ g j)
    refine ⟨i.inv ≫ (Q).map (Pi.lift g') ≫ inv ((Q).map (Pi.lift φ)), fun j ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hπ, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp,
        Limits.Pi.lift_comp_π, hg', Iso.inv_hom_id_assoc]
    · rw [Iso.eq_inv_comp, IsIso.eq_comp_inv]
      refine toSimplicialGeometricHomotopyCategory_eq_of_pi_comp fun j ↦ ?_
      rw [Category.assoc, Category.assoc, ← hπ, hk j, ← Functor.map_comp, Limits.Pi.lift_comp_π,
        hg']
  exact ⟨Fan.IsLimit.mk _ (fun s ↦ (H s.pt s.proj).choose)
    (fun s ↦ (H s.pt s.proj).choose_spec.1) fun s ↦ (H s.pt s.proj).choose_spec.2⟩

/-- A homotopy product stays one when the factors are changed by isomorphisms. -/
theorem IsHomotopyProduct.comp_isIso {φ : ∀ j, (Q).obj A ⟶ (Q).obj (K j)}
    (h : IsHomotopyProduct φ) (c : ∀ j, (Q).obj (K j) ⟶ (Q).obj (K' j)) [∀ j, IsIso (c j)] :
    IsHomotopyProduct fun j ↦ φ j ≫ c j :=
  ⟨Fan.IsLimit.mk _ (fun s ↦ Fan.IsLimit.lift h.some fun j ↦ s.proj j ≫ inv (c j))
    (fun s j ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c j)
      (Fan.IsLimit.fac h.some (fun j ↦ s.proj j ≫ inv (c j)) j)).trans (by simp)))
    fun s m hm ↦ Fan.IsLimit.hom_ext h.some _ _ fun j ↦ by
      rw [Fan.IsLimit.fac, IsIso.eq_comp_inv, Category.assoc]; exact hm j⟩

/-- Let `m` be a map with a section up to an isomorphism. If the composites of `m` with the maps
`φ j` form a homotopy product, then the maps `φ j` form a homotopy product. -/
theorem IsHomotopyProduct.of_comp {φ : ∀ j, (Q).obj A ⟶ (Q).obj (K j)}
    {m : (Q).obj A' ⟶ (Q).obj A} (h : IsHomotopyProduct fun j ↦ m ≫ φ j)
    (s : (Q).obj A ⟶ (Q).obj A') [IsIso (s ≫ m)] : IsHomotopyProduct φ :=
  ⟨Fan.IsLimit.mk _ (fun t ↦ Fan.IsLimit.lift h.some t.proj ≫ m)
    (fun t j ↦ (Category.assoc _ _ _).trans (Fan.IsLimit.fac h.some t.proj j)) fun t l hl ↦ by
      have hl' : l = (l ≫ inv (s ≫ m) ≫ s) ≫ m := by
        rw [Category.assoc, Category.assoc, IsIso.inv_hom_id]
        exact (Category.comp_id l).symm
      refine hl'.trans (congrArg (· ≫ m) (Fan.IsLimit.hom_ext h.some _ _ fun j ↦ ?_))
      refine Eq.trans ?_ ((hl j).trans (Fan.IsLimit.fac h.some t.proj j).symm)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ j) hl'.symm)⟩

/-- A Kan complex that is a homotopy product of the empty family is weakly contractible. -/
theorem IsHomotopyProduct.isWeaklyContractible [IsEmpty J] [A.KanComplex]
    {φ : ∀ j, (Q).obj A ⟶ (Q).obj (K j)} (h : IsHomotopyProduct φ) : IsWeaklyContractible A := by
  have : (⊤_ SSet.{u}).KanComplex := (HigherToposTheory.kanComplex_iff_hornFilling _).2
    fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩
  let s : (Q).obj (⊤_ SSet.{u}) ⟶ (Q).obj A := Fan.IsLimit.lift h.some isEmptyElim
  obtain ⟨s', hs'⟩ := surjective_map_into_kan_of_geometric_localization Q s
  refine (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((isIso_toSimplicialGeometricHomotopyCategory_map_iff _).1
      ⟨s, Fan.IsLimit.hom_ext h.some _ _ isEmptyElim, ?_⟩)
  rw [← hs', ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact congrArg _ (terminal.hom_ext _ _)

/-- A map between homotopy products is an isomorphism if it is an isomorphism on each factor. -/
theorem IsHomotopyProduct.isIso {φ : ∀ j, (Q).obj A ⟶ (Q).obj (K j)}
    {φ' : ∀ j, (Q).obj A' ⟶ (Q).obj (K' j)}
    (h : IsHomotopyProduct φ) (h' : IsHomotopyProduct φ') {t : (Q).obj A ⟶ (Q).obj A'}
    {c : ∀ j, (Q).obj (K j) ⟶ (Q).obj (K' j)} (hc : ∀ j, IsIso (c j))
    (w : ∀ j, t ≫ φ' j = φ j ≫ c j) : IsIso t := by
  let e := (h.comp_isIso c).some.conePointUniqueUpToIso h'.some
  have : t = e.hom := Fan.IsLimit.hom_ext h'.some _ _ fun j ↦
    (w j).trans ((h.comp_isIso c).some.conePointUniqueUpToIso_hom_comp h'.some ⟨j⟩).symm
  rw [this]; infer_instance

end

/-- If mapping spaces into `y` decompose along the edges `e j`, then postcomposition with these
edges is a homotopy product on each part. -/
theorem isHomotopyProduct_of_isMappingSpaceProduct {B : Type u} [SmallCategory B] {X : SSet.{u}}
    [X.Quasicategory] {p : X ⟶ nerve B} {J : Type u} {M N : B} {R : J → B} {r : ∀ j, N ⟶ R j}
    {f : M ⟶ N} {x y : X _⦋0⦌} {z : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)}
    (h : IsMappingSpaceProduct p r f x y z e) (he : ∀ j, EdgeOver p (e j) (r j)) :
    IsHomotopyProduct fun j ↦ (Q).map (mappingSpaceOverPostcompose (p := p) (f := f) x (e j)
      (he j) rfl) :=
  isHomotopyProduct_of_lift ((isMappingSpaceProduct_iff he).1 h)

end HigherAlgebra.Operad.CommutativeAlgebraOperads
