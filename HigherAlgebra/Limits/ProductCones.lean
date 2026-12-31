module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.RelativeProduct
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Product cones and the homotopy category

Let `D` be a quasicategory. A family of edges `e j : x ⟶ z j` exhibits `x` as a product of the
objects `z j` if the cone on a discrete diagram with these edges as its legs is a limit diagram. We
show that this depends only on the morphisms of the homotopy category given by the edges, and
collect the usual rules: a product of products is a product, legs that are themselves products can
be cancelled, the index set can be changed along a bijection, and a family with one member exhibits
a product if and only if its member is an equivalence.

## Main definitions

* `IsProductCone x e`: the edges `e j` with source `x` are the legs of a product diagram.
* `ExhibitsProduct φ`: the morphisms `φ j : X ⟶ Z j` of the homotopy category are given by the
  legs of a product diagram.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (AdmitsFiniteProducts IsProductDiagram PreservesFiniteProductDiagrams
  simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConePoint)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  simplicialJoinStd_hom_ext)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk mk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {D : SSet.{u}} {J : Type u}

/-- The edges `e j`, whose sources are `x`, are the legs of a product diagram. -/
@[expose] def IsProductCone (x : D _⦋0⦌) (e : J → ((Δ[1] : SSet.{u}) ⟶ D)) : Prop :=
  ∃ g : simplicialLeftCone (nerve (Discrete J)) ⟶ D,
    simplicialLeftConePoint.app _ ≫ g = SSet.const x ∧ (∀ j, discreteConeLeg j ≫ g = e j) ∧
      IsProductDiagram g

/-- The morphisms `φ j : X ⟶ Z j` of the homotopy category are given by the legs of a product
diagram. -/
@[expose] def ExhibitsProduct {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory}
    (φ : ∀ j, X ⟶ Z j) : Prop :=
  ∃ e : ∀ j, Edge (objEquiv X) (objEquiv (Z j)), (∀ j, homMk (e j) = φ j) ∧
    IsProductCone (objEquiv X) fun j ↦ SSet.yonedaEquiv.symm (e j).edge

/-- A product cone is a relative product over the point. -/
theorem isProductCone_iff_isRelativeProduct {x : D _⦋0⦌} {e : J → ((Δ[1] : SSet.{u}) ⟶ D)} :
    IsProductCone x e ↔ IsRelativeProduct (terminal.from D) x e :=
  exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (HigherToposTheory.isRelativeLimitDiagram_terminal_iff c).symm

private instance quasicategory_terminal : (⊤_ SSet.{u}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩

variable [D.Quasicategory]

/-- A family of edges is a product cone if and only if its classes in the homotopy category exhibit
a product. In particular the property depends only on these classes. -/
theorem isProductCone_iff_exhibitsProduct {x : D _⦋0⦌} {z : J → D _⦋0⦌} (e : ∀ j, Edge x (z j)) :
    IsProductCone x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge) ↔
      ExhibitsProduct fun j ↦ homMk (e j) := by
  refine ⟨fun h ↦ ⟨e, fun _ ↦ rfl, h⟩, fun ⟨e', he', h⟩ ↦ ?_⟩
  rw [isProductCone_iff_isRelativeProduct] at h ⊢
  refine (isRelativeProduct_iff_of_invStruct (k := fun j ↦ Edge.id (z j))
    (fun j ↦ ⟨Edge.InvStruct.invStructId (z j)⟩) fun j ↦ (compStruct_of_homMk_comp_eq ?_).some).1 h
  rw [HomotopyCategory.homMk_id, Category.comp_id]
  exact he' j

private theorem exhibitsProduct_iff {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory}
    {φ : ∀ j, X ⟶ Z j} (e : ∀ j, Edge (objEquiv X) (objEquiv (Z j))) (he : ∀ j, homMk (e j) = φ j) :
    ExhibitsProduct φ ↔ IsRelativeProduct (terminal.from D) (objEquiv X)
      fun j ↦ SSet.yonedaEquiv.symm (e j).edge := by
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  exact (isProductCone_iff_exhibitsProduct e).symm.trans isProductCone_iff_isRelativeProduct

private theorem nonempty_compStruct {X Y Z : D.HomotopyCategory} {f : X ⟶ Y} {g : Y ⟶ Z}
    {e : Edge (objEquiv X) (objEquiv Y)} {d : Edge (objEquiv Y) (objEquiv Z)}
    {c : Edge (objEquiv X) (objEquiv Z)} (he : homMk e = f) (hd : homMk d = g)
    (hc : homMk c = f ≫ g) : Nonempty (Edge.CompStruct e d c) := by
  subst he hd
  exact compStruct_of_homMk_comp_eq hc.symm

/-! ### Rules for products -/

namespace ExhibitsProduct

variable {X Y : D.HomotopyCategory} {Z : J → D.HomotopyCategory} {φ : ∀ j, X ⟶ Z j}

private theorem iff_sigma {L : J → Type u} {T : ∀ j, L j → D.HomotopyCategory}
    {ψ : ∀ j l, Z j ⟶ T j l} (h : ∀ j, ExhibitsProduct (ψ j)) :
    ExhibitsProduct φ ↔ ExhibitsProduct fun s : Σ j, L j ↦ φ s.1 ≫ ψ s.1 s.2 := by
  choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
  choose d hd using fun j l ↦ exists_edge_of_homotopyCategory_hom (ψ j l)
  choose c hc using fun j l ↦ exists_edge_of_homotopyCategory_hom (φ j ≫ ψ j l)
  rw [exhibitsProduct_iff e he,
    exhibitsProduct_iff (fun s : Σ j, L j ↦ c s.1 s.2) fun s ↦ hc s.1 s.2]
  exact isRelativeProduct_iff_sigma
    (fun j ↦ (e j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    (fun j ↦ (e j).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    (fun j l ↦ isCompositeTriangle_of_compStruct
      (nonempty_compStruct (he j) (hd j l) (hc j l)).some)
    fun j ↦ (exhibitsProduct_iff (d j) (hd j)).1 (h j)

/-- A product of products is a product. -/
theorem sigma (h : ExhibitsProduct φ) {L : J → Type u} {T : ∀ j, L j → D.HomotopyCategory}
    {ψ : ∀ j l, Z j ⟶ T j l} (h' : ∀ j, ExhibitsProduct (ψ j)) :
    ExhibitsProduct fun s : Σ j, L j ↦ φ s.1 ≫ ψ s.1 s.2 :=
  (iff_sigma h').1 h

/-- Suppose that each `Z j` is the product of objects `T j l`. If `X` is the product of all `T j l`
along the composites, then `X` is the product of the objects `Z j`. -/
theorem of_sigma {L : J → Type u} {T : ∀ j, L j → D.HomotopyCategory}
    {ψ : ∀ j l, Z j ⟶ T j l} (h' : ∀ j, ExhibitsProduct (ψ j))
    (h : ExhibitsProduct fun s : Σ j, L j ↦ φ s.1 ≫ ψ s.1 s.2) : ExhibitsProduct φ :=
  (iff_sigma h').2 h

/-- The index set of a product can be replaced along a bijection. -/
theorem equiv_comp_iff {J' : Type u} (ε : J' ≃ J) :
    ExhibitsProduct (fun j ↦ φ (ε j)) ↔ ExhibitsProduct φ := by
  choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
  rw [exhibitsProduct_iff e he, exhibitsProduct_iff (fun j ↦ e (ε j)) fun j ↦ he (ε j)]
  exact isRelativeProduct_equiv ε (f := fun j ↦ SSet.yonedaEquiv.symm (e j).edge)

private theorem joinStdIso_inv_eq :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv := by
  refine congrArg Iso.inv (Iso.ext (simplicialJoinStd_hom_ext ?_ ?_))
  · exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
      (HigherToposTheory.simplicialJoinStdIso_inl 0 0).symm
  · exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
      (HigherToposTheory.simplicialJoinStdIso_inr 0 0).symm

omit [D.Quasicategory] in
private theorem nonempty_isLimit_of_edge_eq {x x' : D _⦋0⦌} {z z' : J → D _⦋0⦌}
    {e : ∀ j, Edge x (z j)} {e' : ∀ j, Edge x' (z' j)} (hx : x = x')
    (h : ∀ j, (e j).edge = (e' j).edge)
    (H : Nonempty (IsLimit (Fan.mk (mk x') fun j ↦ homMk (e' j)))) :
    Nonempty (IsLimit (Fan.mk (mk x) fun j ↦ homMk (e j))) := by
  subst hx
  obtain rfl : z = z' := funext fun j ↦
    (e j).tgt_eq.symm.trans ((congrArg _ (h j)).trans (e' j).tgt_eq)
  obtain rfl : e = e' := funext fun j ↦ Edge.ext (h j)
  exact H

/-- A product in the sense of quasicategories is a product in the homotopy category. -/
theorem nonempty_isLimit (h : ExhibitsProduct φ) : Nonempty (IsLimit (Fan.mk X φ)) := by
  obtain ⟨e, he, g, hg, hl, h⟩ := h
  have H := HigherToposTheory.IsProductDiagram.nonempty_isLimit_fan h
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  refine nonempty_isLimit_of_edge_eq (e := e) ?_ (fun j ↦ ?_) H
  · change _ = SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g)
    rw [hg, SSet.yonedaEquiv_const]
  · refine Eq.trans ?_ (HigherToposTheory.limitConeLeg_edge _ _).symm
    have h' : (e j).edge = SSet.yonedaEquiv (discreteConeLeg j ≫ g) := by
      rw [hl, Equiv.apply_symm_apply]
    refine h'.trans (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ?_))
    exact congrArg (· ≫ _) joinStdIso_inv_eq

/-- A family with one member exhibits a product if and only if its member is an isomorphism of the
homotopy category. -/
theorem unique_iff [Unique J] : ExhibitsProduct φ ↔ IsIso (φ default) := by
  constructor
  · intro h
    obtain ⟨H⟩ := h.nonempty_isLimit
    refine ⟨H.lift (Fan.mk (Z default) fun j ↦ eqToHom (by rw [Unique.eq_default j])), ?_, ?_⟩
    · refine H.hom_ext fun ⟨j⟩ ↦ ?_
      obtain rfl := Unique.eq_default j
      exact (Category.assoc _ _ _).trans
        ((congrArg (φ default ≫ ·) ((H.fac _ ⟨default⟩).trans rfl)).trans (by simp))
    · exact (H.fac _ ⟨default⟩).trans (by simp)
  · intro h
    choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
    refine (exhibitsProduct_iff e he).2 (isRelativeProduct_of_isCartesianEdge
      ((e default).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      (isCartesianEdge_of_invStruct _ ?_))
    exact (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 (by rwa [he])

/-- Isomorphic objects with compatible legs are products of the same objects. -/
theorem of_iso (h : ExhibitsProduct φ) {Z' : J → D.HomotopyCategory} {φ' : ∀ j, Y ⟶ Z' j}
    (i : Y ≅ X) (k : ∀ j, Z j ≅ Z' j) (hk : ∀ j, φ' j = i.hom ≫ φ j ≫ (k j).hom) :
    ExhibitsProduct φ' := by
  have h₁ : ExhibitsProduct fun _ : PUnit.{u + 1} ↦ i.hom := unique_iff.2 inferInstance
  have h₂ := h₁.sigma fun _ ↦ h.sigma fun j ↦
    (unique_iff (J := PUnit.{u + 1}) (φ := fun _ ↦ (k j).hom)).2 inferInstance
  obtain rfl : (fun j ↦ i.hom ≫ φ j ≫ (k j).hom) = φ' := (funext hk).symm
  exact (equiv_comp_iff (φ := fun j ↦ i.hom ≫ φ j ≫ (k j).hom)
    ((Equiv.punitProd _).trans (Equiv.prodPUnit J) |> (Equiv.sigmaEquivProd _ _).trans |>
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.sigmaEquivProd _ _).trans)).1 h₂

omit [D.Quasicategory] in
/-- An empty family exhibits its source as a product if and only if the source is final. -/
theorem empty_iff [IsEmpty J] : ExhibitsProduct φ ↔ IsFinal D (objEquiv X) := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  have hK : IsInitial (nerve (Discrete J)) :=
    IsInitial.ofUniqueHom (fun Y ↦ H.desc (Cofan.mk Y fun j ↦ isEmptyElim j))
      fun _ _ ↦ H.hom_ext fun ⟨j⟩ ↦ isEmptyElim j
  constructor
  · rintro ⟨e, -, g, hg, -, h⟩
    have h' := (HigherToposTheory.isLimitDiagram_iff_isFinal_of_isInitial hK g).1 h
    change IsFinal D (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g)) at h'
    rwa [hg, SSet.yonedaEquiv_const] at h'
  · intro h
    obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_discreteCone (J := J) (objEquiv X)
      (fun j ↦ isEmptyElim j) fun j ↦ isEmptyElim j
    refine ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j, g, hg, fun j ↦ isEmptyElim j,
      (HigherToposTheory.isLimitDiagram_iff_isFinal_of_isInitial hK g).2 ?_⟩
    change IsFinal D (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g))
    rwa [hg, SSet.yonedaEquiv_const]

/-- Final factors of a product can be left out. The factors that remain are indexed by an injective
map `ε`. -/
theorem comp_iff_of_isFinal {J' : Type u} {ε : J' → J} (hε : Function.Injective ε)
    (h : ∀ j, j ∉ Set.range ε → IsFinal D (objEquiv (Z j))) :
    ExhibitsProduct (fun j ↦ φ (ε j)) ↔ ExhibitsProduct φ := by
  have h₁ (j : J) : ExhibitsProduct fun _ : {l // ε l = j} ↦ 𝟙 (Z j) := by
    by_cases hj : j ∈ Set.range ε
    · obtain ⟨l, hl⟩ := hj
      let : Unique {l // ε l = j} := ⟨⟨⟨l, hl⟩⟩, fun l' ↦ Subtype.ext (hε (l'.2.trans hl.symm))⟩
      exact unique_iff.2 inferInstance
    · have : IsEmpty {l // ε l = j} := ⟨fun l ↦ hj ⟨l.1, l.2⟩⟩
      exact empty_iff.2 (h j hj)
  have h₂ : ExhibitsProduct (fun j ↦ φ (ε j)) ↔
      ExhibitsProduct fun s : Σ j, {l // ε l = j} ↦ φ s.1 ≫ 𝟙 (Z s.1) := by
    refine Iff.trans ?_ (equiv_comp_iff (φ := fun s : Σ j, {l // ε l = j} ↦ φ s.1 ≫ 𝟙 (Z s.1))
      (Equiv.sigmaFiberEquiv ε).symm)
    exact iff_of_eq (congrArg ExhibitsProduct (funext fun j ↦ (Category.comp_id (φ (ε j))).symm))
  exact h₂.trans ⟨of_sigma h₁, fun h ↦ h.sigma h₁⟩

/-- Two products of the same objects are isomorphic, compatibly with their legs. -/
theorem exists_iso (h : ExhibitsProduct φ) {φ' : ∀ j, Y ⟶ Z j} (h' : ExhibitsProduct φ') :
    ∃ i : X ≅ Y, ∀ j, i.hom ≫ φ' j = φ j := by
  obtain ⟨h₁⟩ := h.nonempty_isLimit
  obtain ⟨h₂⟩ := h'.nonempty_isLimit
  exact ⟨h₁.conePointUniqueUpToIso h₂, fun j ↦ h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨j⟩⟩

/-- A morphism between two products which is an isomorphism on all factors is an isomorphism. -/
theorem isIso_of_comp (h : ExhibitsProduct φ) {Z' : J → D.HomotopyCategory} {φ' : ∀ j, Y ⟶ Z' j}
    (h' : ExhibitsProduct φ') (f : X ⟶ Y) (k : ∀ j, Z j ⟶ Z' j) [∀ j, IsIso (k j)]
    (hf : ∀ j, f ≫ φ' j = φ j ≫ k j) : IsIso f := by
  obtain ⟨i, hi⟩ := (h.of_iso (φ' := fun j ↦ φ j ≫ k j) (Iso.refl _) (fun j ↦ asIso (k j))
    (by simp)).exists_iso h'
  obtain ⟨H⟩ := h'.nonempty_isLimit
  obtain rfl : i.hom = f := H.hom_ext fun ⟨j⟩ ↦ (hi j).trans (hf j).symm
  infer_instance

end ExhibitsProduct

omit [D.Quasicategory] in
/-- The legs of a cone on a discrete diagram, as edges with a common source. -/
theorem exists_edges_discreteCone (g : simplicialLeftCone (nerve (Discrete J)) ⟶ D) :
    ∃ (x : D _⦋0⦌) (z : J → D _⦋0⦌) (e : ∀ j, Edge x (z j)),
      simplicialLeftConePoint.app _ ≫ g = SSet.const x ∧
      (∀ j, discreteConeLeg j ≫ g = SSet.yonedaEquiv.symm (e j).edge) ∧
      ∀ j, discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ g =
        SSet.yonedaEquiv.symm (z j) := by
  refine ⟨SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g),
    fun j ↦ SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ g),
    fun j ↦ Edge.mk (SSet.yonedaEquiv (discreteConeLeg j ≫ g)) ?_ ?_,
    ?_, fun j ↦ (Equiv.symm_apply_apply _ _).symm, fun j ↦ (Equiv.symm_apply_apply _ _).symm⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_discreteConeLeg]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_discreteConeLeg,
      Category.assoc]
    rfl
  · rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- A cone on a discrete diagram is a product diagram if and only if its legs exhibit a product. -/
theorem isProductDiagram_iff_exhibitsProduct {g : simplicialLeftCone (nerve (Discrete J)) ⟶ D}
    {x : D _⦋0⦌} {z : J → D _⦋0⦌} {e : ∀ j, Edge x (z j)}
    (hg : simplicialLeftConePoint.app _ ≫ g = SSet.const x)
    (he : ∀ j, discreteConeLeg j ≫ g = SSet.yonedaEquiv.symm (e j).edge) :
    IsProductDiagram g ↔ ExhibitsProduct fun j ↦ homMk (e j) := by
  rw [← isProductCone_iff_exhibitsProduct]
  refine ⟨fun h ↦ ⟨g, hg, he, h⟩, fun ⟨g', hg', he', h⟩ ↦ ?_⟩
  obtain rfl := (existsUnique_discreteCone x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge)
    fun j ↦ (e j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).unique
    ⟨hg, he⟩ ⟨hg', he'⟩
  exact h

/-- A quasicategory with finite products has a product of every finite family of objects. -/
theorem exists_exhibitsProduct (hD : AdmitsFiniteProducts D) [Finite J]
    (Z : J → D.HomotopyCategory) :
    ∃ (X : D.HomotopyCategory) (φ : ∀ j, X ⟶ Z j), ExhibitsProduct φ := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  let p : nerve (Discrete J) ⟶ D :=
    H.desc (Cofan.mk D fun j ↦ SSet.yonedaEquiv.symm (objEquiv (Z j)))
  have hp (j) : discreteVertex j ≫ p = SSet.yonedaEquiv.symm (objEquiv (Z j)) := H.fac _ ⟨j⟩
  obtain ⟨g, hgp, h⟩ := hD J p
  obtain ⟨x, z, e, hg, he, hz⟩ := exists_edges_discreteCone g
  obtain rfl : z = fun j ↦ objEquiv (Z j) := funext fun j ↦ SSet.yonedaEquiv.symm.injective
    ((hz j).symm.trans ((congrArg (discreteVertex j ≫ ·) hgp).trans (hp j)))
  exact ⟨mk x, fun j ↦ homMk (e j), (isProductDiagram_iff_exhibitsProduct hg he).1 h⟩

omit [D.Quasicategory] in
/-- A simplicial set has finite products if each finite family of objects has a product. -/
theorem admitsFiniteProducts_of_exists
    (h : ∀ (J : Type u) [Finite J] (Z : J → D.HomotopyCategory),
      ∃ (X : D.HomotopyCategory) (φ : ∀ j, X ⟶ Z j), ExhibitsProduct φ) :
    AdmitsFiniteProducts D := by
  intro J _ p
  obtain ⟨X, φ, e, -, g, hg, he, h⟩ := h J fun j ↦ mk (SSet.yonedaEquiv (discreteVertex j ≫ p))
  refine ⟨g, ?_, h⟩
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  refine H.hom_ext fun ⟨j⟩ ↦ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
    (δ_zero_discreteConeLeg j)).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (stdSimplex.δ 0 ≫ ·) (he j)).trans ?_)))
  exact (e j).δ_zero_yonedaEquiv_symm.trans
    (Equiv.symm_apply_apply SSet.yonedaEquiv (discreteVertex j ≫ p))

omit [D.Quasicategory] in
/-- A functor which preserves finite products carries finite product cones to product cones. -/
theorem IsProductCone.map {E : SSet.{u}} {F : D ⟶ E} (hF : PreservesFiniteProductDiagrams F)
    [Finite J] {x : D _⦋0⦌} {e : J → ((Δ[1] : SSet.{u}) ⟶ D)} (h : IsProductCone x e) :
    IsProductCone (F.app (op ⦋0⦌) x) fun j ↦ e j ≫ F := by
  obtain ⟨g, hg, he, h⟩ := h
  exact ⟨g ≫ F, by rw [← Category.assoc, hg, SSet.const_comp], fun j ↦ by
    rw [← Category.assoc, he], hF _ g h⟩

omit [D.Quasicategory] in
/-- A functor which preserves finite products carries finite products to products. -/
theorem ExhibitsProduct.map {E : SSet.{u}} {F : D ⟶ E} (hF : PreservesFiniteProductDiagrams F)
    [Finite J] {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory} {φ : ∀ j, X ⟶ Z j}
    (h : ExhibitsProduct φ) : ExhibitsProduct fun j ↦ (mapHomotopyCategory F).map (φ j) := by
  obtain ⟨e, he, h⟩ := h
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  refine ⟨fun j ↦ (e j).map F, fun j ↦ rfl, ?_⟩
  have h' := h.map hF
  have (j : J) : SSet.yonedaEquiv.symm (e j).edge ≫ F = SSet.yonedaEquiv.symm ((e j).map F).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  exact cast (congrArg _ (funext this)) h'

/-- If every finite family of objects has a product which `F` carries to a product, then `F`
preserves finite products. -/
theorem preservesFiniteProductDiagrams_of_exists {E : SSet.{u}} [E.Quasicategory] {F : D ⟶ E}
    (h : ∀ (J : Type u) [Finite J] (Z : J → D.HomotopyCategory),
      ∃ (X : D.HomotopyCategory) (φ : ∀ j, X ⟶ Z j), ExhibitsProduct φ ∧
        ExhibitsProduct fun j ↦ (mapHomotopyCategory F).map (φ j)) :
    PreservesFiniteProductDiagrams F := by
  intro J _ g hgp
  obtain ⟨x, z, e, hg, he, -⟩ := exists_edges_discreteCone g
  obtain ⟨X, φ, hφ, hF⟩ := h J fun j ↦ mk (z j)
  obtain ⟨i, hi⟩ := ((isProductDiagram_iff_exhibitsProduct hg he).1 hgp).exists_iso hφ
  refine (isProductDiagram_iff_exhibitsProduct (x := F.app _ x) (e := fun j ↦ (e j).map F)
    ?_ fun j ↦ ?_).2 ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hg).trans (SSet.const_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) (he j)).trans
      (SSet.yonedaEquiv_symm_comp _ _))
  · refine hF.of_iso ((mapHomotopyCategory F).mapIso i) (fun _ ↦ Iso.refl _) fun j ↦ ?_
    refine (congrArg (mapHomotopyCategory F).map (hi j)).symm.trans ?_
    exact ((mapHomotopyCategory F).map_comp _ _).trans (congrArg _ (Category.comp_id _).symm)

end HigherAlgebra.Quasicategory
