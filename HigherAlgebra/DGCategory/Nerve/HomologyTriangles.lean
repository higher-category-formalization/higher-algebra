module

public import HigherAlgebra.DGCategory.Nerve.DerivedHomology
public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.DGCategory.Nerve.StrictSquareMaps
import HigherAlgebra.Homology.MappingComplexPushout
import HigherAlgebra.Homology.MappingConeHomology
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Projective.RightExactExtension
import HigherAlgebra.Stable.TriangulatedTStructure
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Homology of suspensions and fiber sequences

Let `M` be the nerve of the bounded below complexes of projective objects of an abelian category.
We show that homology sends the fiber sequences of `M` to exact sequences, and that homology in
degree `n + 1` of the suspension of an object is homology of the object in degree `n`, naturally in
the object.

A map of complexes and its mapping cone give a fiber sequence, and every fiber sequence is
isomorphic to one of these. So the first statement is the exact homology sequence of a mapping cone.

Let `K` be a complex and `E` the mapping cone of its identity. The inclusion of `K` in `E` is split
in each degree, `E` is contractible, and the quotient `T` is the shift of `K`. The square of `K`,
`0`, `E` and `T` is a suspension square, and it is functorial in `K` up to the choice of maps
between the cones. The connecting map of the short exact sequence of `K`, `E` and `T` is an
isomorphism on homology and natural for maps of short exact sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HomologicalComplex (homologyMap)
open HigherAlgebra.Homology HigherAlgebra.Limits HigherAlgebra.MappingComplex HigherAlgebra.Pointed
open HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A]

section Cone

variable [Preadditive A] {Q : ObjectProperty (ChainComplex A ℤ)}

variable {M : (fullChainComplexDGCategory Q).NerveModel} {x y : M.toSSet _⦋0⦌}
  {Y Z : Q.FullSubcategory}

/-- A vertex `t` whose complex is a mapping cone of `f`, presented as the pushout of `f` along the
inclusion of the complex of `x` in the mapping cone `E` of its identity. -/
private structure ConeSequence (f : M.vertex x ⟶ Y) where
  t : M.toSSet _⦋0⦌
  E : Q.FullSubcategory
  i : M.vertex x ⟶ E
  j₀ (n : ℤ) : (M.vertex x).obj.X (n - 1) ⟶ E.obj.X n
  cone : IsMappingCone (𝟙 (M.vertex x).obj) i.hom j₀
  p : E ⟶ M.vertex t
  k : Y ⟶ M.vertex t
  j (n : ℤ) : (M.vertex x).obj.X (n - 1) ⟶ (M.vertex t).obj.X n
  quotient : IsMappingCone f.hom k.hom j
  j₀_comp (n : ℤ) : j₀ n ≫ p.hom.f n = j n
  isPushout : IsPushout f.hom i.hom k.hom p.hom

private theorem nonempty_coneSequence [HasFiniteBiproducts A]
    (hc : ∀ {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K}
      {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}, IsMappingCone f i j → Q X → Q Y → Q K)
    (f : M.vertex x ⟶ Y) : Nonempty (ConeSequence f) := by
  have := hasBinaryBiproducts_of_finite_biproducts A
  obtain ⟨E, i, j₀, h₀⟩ := exists_isMappingCone (𝟙 (M.vertex x).obj)
  obtain ⟨T, k, j, h⟩ := exists_isMappingCone f.hom
  obtain ⟨t, ht⟩ := M.vertex_bijective.2 ⟨T, hc h (M.vertex x).property Y.property⟩
  obtain rfl : (M.vertex t).obj = T := congrArg (fun L ↦ L.obj) ht
  obtain ⟨p, hp, sq⟩ := h₀.exists_isPushout h
  exact ⟨⟨t, ⟨E, hc h₀ (M.vertex x).property (M.vertex x).property⟩, ObjectProperty.homMk i, j₀, h₀,
    ObjectProperty.homMk p, ObjectProperty.homMk k, j, h, hp, sq⟩⟩

namespace ConeSequence

private theorem commSq {f : M.vertex x ⟶ Y} (S : ConeSequence f) : CommSq f S.i S.k S.p :=
  ⟨ObjectProperty.hom_ext _ S.isPushout.w⟩

/-- The square of a cone sequence in the nerve. -/
private noncomputable abbrev square {f : M.vertex x ⟶ Y} (S : ConeSequence f) :
    (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet :=
  M.square (fullChainComplexUnderlyingCategory Q) S.commSq

private theorem isCofiberSequence [HasFiniteBiproducts A] (hz : ∃ Z, Limits.IsZero Z ∧ Q Z)
    {f : M.vertex x ⟶ Y} (S : ConeSequence f) : IsCofiberSequence S.square := by
  have := hasZeroObject_of_hasFiniteBiproducts A
  have := hasBinaryBiproducts_of_finite_biproducts A
  refine ⟨M.isZero_of_homotopy_id_zero_of_property hz ?_,
    M.isPushoutSquare_square_of_left _ _ (isMappingPushout _ S.isPushout) fun L p y ↦ ?_⟩
  · rw [M.vertex_square_zero_one (fullChainComplexUnderlyingCategory Q) S.commSq]
    exact S.cone.nonempty_homotopy_id_zero
  · obtain ⟨x, hx⟩ := moduleComplexPrecomp_f_surjective L.obj S.i.hom
      S.cone.exists_retraction p y
    exact ⟨x, funext fun n ↦
      (comp_chainMapEquivZeroCycles_right S.i.hom x n).trans (congrFun hx n)⟩

private theorem edge_eq {s t : M.toSSet _⦋0⦌} (G : M.toSSet.Edge s t) :
    M.edge G.edge = ⟨M.vertex s, M.vertex t,
      ((fullChainComplexUnderlyingCategory Q).equiv (M.edgeEquivFullChainMap _ _ G)).1⟩ := by
  refine (edge_eq_cycle G).trans ?_
  rw [← fullChainMapEquivZeroCycles_edgeEquivFullChainMap]
  rfl

/-- The maps `x ⟶ y ⟶ t` of the cone sequence of an edge are a fiber sequence. -/
private theorem hasFiberSequence [HasFiniteBiproducts A] (hz : ∃ Z, Limits.IsZero Z ∧ Q Z)
    (hM : IsStable M.toSSet) {F : M.toSSet.Edge x y}
    (S : ConeSequence (M.edgeEquivFullChainMap x y F)) {G : M.toSSet.Edge y S.t}
    (hG : M.edgeEquivFullChainMap _ _ G = S.k) : HasFiberSequence F G := by
  obtain ⟨f, p, g, q, h⟩ := exists_isSquareWithSides S.square
  have hf : F.edge = f.edge := M.edge_injective (((edge_eq F).trans
    (M.edge_squareTopEdge_square (fullChainComplexUnderlyingCategory Q) S.commSq).symm).trans
      (congrArg M.edge ((Equiv.symm_apply_eq _).1 h.left).symm))
  have hg : G.edge = g.edge := M.edge_injective (((edge_eq G).trans (by rw [hG])).trans
    ((M.edge_squareRightEdge_square (fullChainComplexUnderlyingCategory Q) S.commSq).symm.trans
      (congrArg M.edge ((Equiv.symm_apply_eq _).1 h.bottom).symm)))
  have hx := (f.src_eq.symm.trans (congrArg _ hf.symm)).trans F.src_eq
  have ht := (g.tgt_eq.symm.trans (congrArg _ hg.symm)).trans G.tgt_eq
  exact ⟨S.square, _, .mk p.edge (p.src_eq.trans hx) p.tgt_eq,
    .mk q.edge q.src_eq (q.tgt_eq.trans ht),
      (hM.isFiberSequence_iff_isCofiberSequence _).2 (S.isCofiberSequence hz),
        ⟨(congrArg _ hf).trans h.left, h.top, (congrArg _ hg).trans h.bottom, h.right⟩⟩

/-- The cone sequence of the map to a zero complex. -/
private abbrev ToZero (x : M.toSSet _⦋0⦌) (Z : Q.FullSubcategory) :=
  ConeSequence (ObjectProperty.homMk 0 : M.vertex x ⟶ Z)

private theorem i_comp_p (S : ToZero x Z) : S.i.hom ≫ S.p.hom = 0 :=
  S.isPushout.w.symm.trans zero_comp

private theorem isSuspensionSquare [HasFiniteBiproducts A] (hZ : Limits.IsZero Z.obj)
    (S : ToZero x Z) :
    IsSuspensionSquare x S.t (SSet.functionSpaceVertexEquiv _ _ S.square) := by
  have hz : ∃ Z, Limits.IsZero Z ∧ Q Z := ⟨Z.obj, hZ, Z.property⟩
  refine isSuspensionSquare_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact S.isCofiberSequence hz
  · refine M.isZero_of_homotopy_id_zero_of_property hz ?_
    have h : M.vertex (S.square.app (op ⦋0⦌) (squareShapeVertex 1 0)) = Z :=
      M.vertex_ofDiagram (fullChainComplexUnderlyingCategory Q) _ _
    exact h.symm ▸ ⟨.ofEq (hZ.eq_of_src _ _)⟩
  · exact M.vertex_bijective.1 (M.vertex_ofDiagram (fullChainComplexUnderlyingCategory Q) _ _)
  · exact M.vertex_bijective.1 (M.vertex_ofDiagram (fullChainComplexUnderlyingCategory Q) _ _)

private theorem exists_map (hZ : Limits.IsZero Z.obj) (S : ToZero x Z) (S' : ToZero y Z)
    (F : M.toSSet.Edge x y) :
    ∃ (a : S.E ⟶ S'.E) (G : M.toSSet.Edge S.t S'.t),
      S.i ≫ a = M.edgeEquivFullChainMap x y F ≫ S'.i ∧
      S.p ≫ M.edgeEquivFullChainMap _ _ G = a ≫ S'.p ∧
      HasSquareMap (SSet.functionSpaceVertexEquiv _ _ S.square)
        (SSet.functionSpaceVertexEquiv _ _ S'.square) (homMk F) (homMk G) := by
  let f := M.edgeEquivFullChainMap x y F
  obtain ⟨a, ha, ha'⟩ := S.cone.exists_desc (f.hom ≫ S'.i.hom)
    (fun n ↦ f.hom.f (n - 1) ≫ S'.j₀ n) fun n ↦ by
      rw [Category.assoc, (S'.cone n).2, Preadditive.comp_sub, HomologicalComplex.id_f,
        HomologicalComplex.id_f, Category.id_comp, Category.id_comp, HomologicalComplex.comp_f,
        f.hom.comm_assoc]
  have z (x : M.toSSet _⦋0⦌) (n : ℤ) : (ObjectProperty.homMk 0 : M.vertex x ⟶ Z).hom.f n = 0 := rfl
  obtain ⟨b, -, hb⟩ := S.quotient.exists_desc S'.k.hom
    (fun n ↦ f.hom.f (n - 1) ≫ S'.j n) fun n ↦ by
      rw [Category.assoc, (S'.quotient n).2, Preadditive.comp_sub, z, z, zero_comp, comp_zero,
        zero_comp, f.hom.comm_assoc]
  have hab : S.p.hom ≫ b = a ≫ S'.p.hom := by
    refine S.cone.hom_ext ?_ fun n ↦ ?_
    · rw [reassoc_of% S.i_comp_p, reassoc_of% ha, S'.i_comp_p, zero_comp, comp_zero]
    · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% S.j₀_comp, hb,
        reassoc_of% ha', S'.j₀_comp]
  let a' : S.E ⟶ S'.E := ObjectProperty.homMk a
  let b' : M.vertex S.t ⟶ M.vertex S'.t := ObjectProperty.homMk b
  have h₁ : S.i ≫ a' = f ≫ S'.i := ObjectProperty.hom_ext _ ha
  have h₂ : S.p ≫ b' = a' ≫ S'.p := ObjectProperty.hom_ext _ hab
  have hG : M.edgeEquivFullChainMap _ _ ((M.edgeEquivFullChainMap _ _).symm b') = b' :=
    Equiv.apply_symm_apply _ _
  have hG' := edge_eq ((M.edgeEquivFullChainMap _ _).symm b')
  rw [hG] at hG'
  refine ⟨a', (M.edgeEquivFullChainMap _ _).symm b', h₁, by rw [hG, h₂], ?_⟩
  exact hasSquareMap_square (fullChainComplexUnderlyingCategory Q) S.commSq S'.commSq
    (b := 𝟙 Z) (c := a') (d := b')
    (ObjectProperty.hom_ext _ (zero_comp.trans comp_zero.symm)) h₁
      (ObjectProperty.hom_ext _ (hZ.eq_of_src _ _)) h₂ (edge_eq F) hG'

end ConeSequence

end Cone

variable [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}
  {Z : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory}

namespace ConeSequence

variable {x y : M.toSSet _⦋0⦌}

/-- The sequence of complexes in `A`. -/
private noncomputable abbrev shortComplex (S : ToZero x Z) :
    ShortComplex (ChainComplex A ℤ) :=
  .mk (X₁ := M.complex x) (X₃ := M.complex S.t)
    (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map S.i.hom)
    (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map S.p.hom) (by
      rw [← CategoryTheory.Functor.map_comp, S.i_comp_p, CategoryTheory.Functor.map_zero])

private theorem shortExact (S : ToZero x Z) (hZ : Limits.IsZero Z.obj) :
    S.shortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have w : S.i.hom.f n ≫ S.p.hom.f n = 0 := congrArg (fun φ ↦ φ.f n) S.i_comp_p
  let r := (S.cone n).1.some.desc (BinaryCofan.mk (𝟙 _) 0)
  have hr : S.i.hom.f n ≫ r = 𝟙 _ := (S.cone n).1.some.fac _ ⟨.left⟩
  have hr' : S.j₀ n ≫ r = 0 := (S.cone n).1.some.fac _ ⟨.right⟩
  let q := (S.quotient n).1.some.desc (BinaryCofan.mk 0 (𝟙 _))
  have hq : S.j n ≫ q = 𝟙 _ := (S.quotient n).1.some.fac _ ⟨.right⟩
  have hq' : q ≫ S.j n = 𝟙 _ := S.quotient.hom_ext_f ((isZero_X_of_isZero hZ n).eq_of_src _ _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  let s : (ShortComplex.mk (S.i.hom.f n) (S.p.hom.f n) w).Splitting :=
    { r := r
      s := q ≫ S.j₀ n
      f_r := hr
      s_g := by rw [Category.assoc, S.j₀_comp]; exact hq'
      id := S.cone.hom_ext_f
        (by
          rw [Preadditive.comp_add, reassoc_of% hr, reassoc_of% w, zero_comp, add_zero]
          exact (Category.comp_id _).symm)
        (by
          rw [Preadditive.comp_add, reassoc_of% hr', zero_comp, reassoc_of% S.j₀_comp n,
            reassoc_of% hq, zero_add]
          exact (Category.comp_id _).symm) }
  exact (s.map (isProjective A).ι).shortExact

private theorem isZero_homology (S : ToZero x Z) (n : ℤ) :
    Limits.IsZero (S.shortComplex.X₂.homology n) := by
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  have := hasBinaryBiproducts_of_finite_biproducts (isProjective A).FullSubcategory
  obtain ⟨H⟩ := S.cone.nonempty_homotopy_id_zero
  have h := ((isProjective A).ι.mapHomotopy H).homologyMap_eq n
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_zero, HomologicalComplex.homologyMap_zero] at h
  exact (IsZero.iff_id_eq_zero _).2 h

/-- The connecting isomorphism. -/
private noncomputable def boundary (S : ToZero x Z) (hZ : Limits.IsZero Z.obj) (n : ℤ) :
    (M.complex S.t).homology (n + 1) ≅ (M.complex x).homology n :=
  (S.shortExact hZ).δIso (n + 1) n (by simp) (S.isZero_homology _) (S.isZero_homology _)

private theorem boundary_naturality (S : ToZero x Z) (S' : ToZero y Z)
    (hZ : Limits.IsZero Z.obj) (n : ℤ) {F : M.toSSet.Edge x y} {G : M.toSSet.Edge S.t S'.t}
    {a : S.E ⟶ S'.E} (h : S.i ≫ a = M.edgeEquivFullChainMap x y F ≫ S'.i)
    (h' : S.p ≫ M.edgeEquivFullChainMap _ _ G = a ≫ S'.p) :
    homologyMap (complexMap G) (n + 1) ≫ (S'.boundary hZ n).hom =
      (S.boundary hZ n).hom ≫ homologyMap (complexMap F) n := by
  let Φ : S.shortComplex ⟶ S'.shortComplex :=
    { τ₁ := complexMap F
      τ₂ := ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map a.hom
      τ₃ := complexMap G
      comm₁₂ := by
        refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
        exact congrArg _ (congrArg (fun t ↦ t.hom) h).symm
      comm₂₃ := by
        refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
        exact congrArg _ (congrArg (fun t ↦ t.hom) h').symm }
  exact (HomologicalComplex.HomologySequence.δ_naturality Φ (S.shortExact hZ) (S'.shortExact hZ)
    (n + 1) n (by simp)).symm

end ConeSequence

section Values

variable {n : ℤ} {H : M.toSSet.HomotopyCategory ⥤ A}
  (hH : ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
    Arrow.mk (H.map (homMk E)) = Arrow.mk (homologyMap (complexMap E) n))

include hH

/-- The value of homology in degree `n` at the object of a vertex. -/
theorem obj_mk_eq_homology (x : M.toSSet _⦋0⦌) :
    H.obj (SSet.HomotopyCategory.mk x) = (M.complex x).homology n :=
  congrArg Comma.left (hH x x (.id x))

private theorem map_homMk_eq {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :
    H.map (homMk E) = eqToHom (obj_mk_eq_homology hH x) ≫ homologyMap (complexMap E) n ≫
      eqToHom (obj_mk_eq_homology hH y).symm :=
  ((Arrow.mk_eq_mk_iff _ _).1 (hH x y E)).2.2

end Values

/-- Let `H` and `H'` be homology in degrees `n` and `n + 1` on the homotopy category of the nerve.
Then the composite of a suspension functor with `H'` is isomorphic to `H`. -/
theorem nonempty_suspension_comp_homology_iso
    {σ : M.toSSet ⟶ (ihom ((Δ[1] : SSet.{max u v}) ⊗ Δ[1])).obj M.toSSet}
    (hσ : IsSuspensionSection σ) {n : ℤ} {H H' : M.toSSet.HomotopyCategory ⥤ A}
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
      Arrow.mk (H.map (homMk E)) = Arrow.mk (homologyMap (complexMap E) n))
    (hH' : ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
      Arrow.mk (H'.map (homMk E)) = Arrow.mk (homologyMap (complexMap E) (n + 1))) :
    Nonempty (mapHomotopyCategory (suspension σ) ⋙ H' ≅ H) := by
  have := M.quasicategory
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  obtain ⟨Z₀, hZ⟩ := HasZeroObject.zero (C := ChainComplex (isProjective A).FullSubcategory ℤ)
  let Z : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory :=
    ⟨Z₀, .of_forall (isZero_X_of_isZero hZ)⟩
  replace hZ : Limits.IsZero Z.obj := hZ
  let S (x : M.toSSet _⦋0⦌) : ConeSequence.ToZero x Z :=
    (nonempty_coneSequence boundedBelow_of_isMappingCone _).some
  have hS (x : M.toSSet _⦋0⦌) := (S x).isSuspensionSquare hZ
  have hs (x : M.toSSet _⦋0⦌) := hσ.isSuspensionSquare x
  let s (x : M.toSSet _⦋0⦌) : M.toSSet _⦋0⦌ := (suspension σ).app _ x
  have hθ (x : M.toSSet _⦋0⦌) :
      ∃ θ : SSet.HomotopyCategory.mk (s x) ≅ SSet.HomotopyCategory.mk (S x).t,
        HasSquareMap (σ.app _ x) (SSet.functionSpaceVertexEquiv _ _ (S x).square)
          (𝟙 (SSet.HomotopyCategory.mk x)) θ.hom := by
    obtain ⟨θ, h, -⟩ := (hs x).existsUnique (hS x).toIsZeroSquare (𝟙 _)
    obtain ⟨θ', h', -⟩ := (hS x).existsUnique (hs x).toIsZeroSquare (𝟙 _)
    refine ⟨⟨θ, θ', ((hs x).existsUnique (hs x).toIsZeroSquare (𝟙 _)).unique ?_
      (.id (hs x).zero_zero (hs x).one_one), ((hS x).existsUnique (hS x).toIsZeroSquare
        (𝟙 _)).unique ?_ (.id (hS x).zero_zero (hS x).one_one)⟩, h⟩
    · exact (Category.id_comp (𝟙 (SSet.HomotopyCategory.mk x))) ▸ h.comp h'
    · exact (Category.id_comp (𝟙 (SSet.HomotopyCategory.mk x))) ▸ h'.comp h
  choose θ hθ using hθ
  have hx := obj_mk_eq_homology hH
  have hx' := obj_mk_eq_homology hH'
  let e (x : M.toSSet _⦋0⦌) :
      H'.obj (SSet.HomotopyCategory.mk (s x)) ≅ H.obj (SSet.HomotopyCategory.mk x) :=
    H'.mapIso (θ x) ≪≫ eqToIso (hx' _) ≪≫ (S x).boundary hZ n ≪≫ eqToIso (hx x).symm
  have he {x y : M.toSSet _⦋0⦌} (φ : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
      H'.map ((mapHomotopyCategory (suspension σ)).map φ) ≫ (e y).hom = (e x).hom ≫ H.map φ := by
    obtain ⟨F, rfl⟩ : ∃ F : M.toSSet.Edge x y, homMk F = φ :=
      exists_edge_of_homotopyCategory_hom φ
    obtain ⟨a, G, h₁, h₂, h₃⟩ := ConeSequence.exists_map hZ (S x) (S y) F
    have w : (mapHomotopyCategory (suspension σ)).map (homMk F) ≫ (θ y).hom =
        (θ x).hom ≫ homMk G :=
      ((hs x).existsUnique (hS y).toIsZeroSquare (homMk F)).unique
        (Category.comp_id (homMk F) ▸ (hσ.hasSquareMap (homMk F)).comp (hθ y))
        (Category.id_comp (homMk F) ▸ (hθ x).comp h₃)
    have w' := (S x).boundary_naturality (S y) hZ n h₁ h₂
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
    rw [map_homMk_eq hH F, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← reassoc_of% w']
    have w'' : H'.map ((mapHomotopyCategory (suspension σ)).map (homMk F)) ≫ H'.map (θ y).hom =
        H'.map (θ x).hom ≫ H'.map (homMk G) :=
      (H'.map_comp _ _).symm.trans ((congrArg H'.map w).trans (H'.map_comp _ _))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) w'')).trans
      ((Category.assoc _ _ _).trans (congrArg (H'.map (θ x).hom ≫ ·) ?_))
    rw [map_homMk_eq hH' G]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact ⟨NatIso.ofComponents (fun X ↦ e (SSet.HomotopyCategory.objEquiv X)) fun φ ↦ he φ⟩

/-- Homology sends the fiber sequences of the nerve to exact sequences. -/
theorem exact_homology_of_hasFiberSequence {n : ℤ} {H : M.toSSet.HomotopyCategory ⥤ A}
    (hH : ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
      Arrow.mk (H.map (homMk E)) = Arrow.mk (homologyMap (complexMap E) n))
    {x y z : M.toSSet _⦋0⦌} {f : M.toSSet.Edge x y} {g : M.toSSet.Edge y z}
    (h : HasFiberSequence f g) :
    (ComposableArrows.mk₂ (H.map (homMk f)) (H.map (homMk g))).Exact := by
  have := M.quasicategory
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  have := hasBinaryBiproducts_of_finite_biproducts (isProjective A).FullSubcategory
  have hM := (quasicategory_and_isStable_of_boundedBelow M).2
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := ChainComplex (isProjective A).FullSubcategory ℤ)
  obtain ⟨S⟩ := nonempty_coneSequence boundedBelow_of_isMappingCone (M.edgeEquivFullChainMap x y f)
  obtain ⟨g', hg'⟩ := (M.edgeEquivFullChainMap y S.t).surjective S.k
  have h' := S.hasFiberSequence
    ⟨Z, hZ, .of_forall (isZero_X_of_isZero hZ)⟩ hM hg'
  -- The two fiber sequences are isomorphic.
  obtain ⟨σ, _, _, _, e, _, _, hσ, _, T⟩ := hM.exists_isSuspensionTriangulation_hasShift
  obtain ⟨d, hd⟩ := (T.exists_distinguished_iff hM hσ (homMk f) (homMk g)).2 ⟨f, g, h, rfl, rfl⟩
  obtain ⟨d', hd'⟩ := (T.exists_distinguished_iff hM hσ (homMk f) (homMk g')).2
    ⟨f, g', h', rfl, rfl⟩
  let i := Pretriangulated.isoTriangleOfIso₁₂ _ _ hd' hd (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hi : homMk g' ≫ i.hom.hom₃ = homMk g := i.hom.comm₂.trans (Category.id_comp _)
  have hx := obj_mk_eq_homology hH
  have key {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) := map_homMk_eq hH E
  obtain ⟨w, -, -, -, ex, -, -⟩ := (S.quotient.map (isProjective A).ι).exists_homology_exact
  have hk : complexMap g' = ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map S.k.hom :=
    congrArg (fun t : M.vertex y ⟶ M.vertex S.t ↦
      ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map t.hom) hg'
  have hw : homologyMap (complexMap f) n ≫ homologyMap (complexMap g') n = 0 := hk ▸ w n
  have ex' : (ShortComplex.mk _ _ hw).Exact := by
    have := ex n
    simp only [← hk] at this
    exact this
  have hg : H.map (homMk g) = H.map (homMk g') ≫ H.map i.hom.hom₃ :=
    (congrArg H.map hi.symm).trans (H.map_comp _ _)
  have w' : H.map (homMk f) ≫ H.map (homMk g) = 0 := by
    rw [hg, key f, key g']
    simp [reassoc_of% hw]
  have c₁ : eqToHom (hx x).symm ≫ H.map (homMk f) =
      homologyMap (complexMap f) n ≫ eqToHom (hx y).symm := by
    rw [key f]
    simp
  have c₂ : eqToHom (hx y).symm ≫ H.map (homMk g) =
      homologyMap (complexMap g') n ≫ eqToHom (hx S.t).symm ≫ H.map i.hom.hom₃ := by
    rw [hg, key g']
    simp
  refine ComposableArrows.exact₂_mk _ w' ((ShortComplex.exact_iff_of_iso ?_).1 ex')
  exact ShortComplex.isoMk (eqToIso (hx x).symm) (eqToIso (hx y).symm)
    (eqToIso (hx S.t).symm ≪≫ H.mapIso (Pretriangulated.Triangle.π₃.mapIso i)) c₁ c₂

end HigherAlgebra.DGCategory.NerveModel
