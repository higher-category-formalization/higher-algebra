module

public import HigherAlgebra.Nerve.SmallNerve
public import HigherToposTheory.Chapter6.SquareShapeCharts

/-!
# Nerves of products

For small categories `J` and `K`, the nerve of `J × K` is the product of the nerves
(`smallNerveProdIso`), and the simplex `Δ[n]` is the nerve of `Fin (n + 1)` (`simplexIso`). So the
square `Δ[1] ⊗ Δ[1]`, the product `Δ[n] ⊗ Δ[n]` and the cylinder on a nerve are nerves of products
(`squareIso`, `gridIso` and `cylinderIso`). We also name the inclusions of `J` and of its cylinder
into `J × K` that are used for families of squares.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Nerve

variable {J J' K : Type} [SmallCategory J] [SmallCategory J'] [SmallCategory K]

/-- The nerve of a product is the product of the nerves. -/
@[expose] noncomputable def smallNerveProdIso (J K : Type) [SmallCategory J] [SmallCategory K] :
    smallNerve.{u} J ⊗ smallNerve.{u} K ≅ smallNerve.{u} (J × K) where
  hom :=
    { app n := TypeCat.ofHom fun x ↦
        ((show ComposableArrows (AsSmall.{u} J) n.unop.len from x.1) ⋙ AsSmall.down).prod'
          ((show ComposableArrows (AsSmall.{u} K) n.unop.len from x.2) ⋙ AsSmall.down) ⋙ AsSmall.up
      naturality _ _ _ := rfl }
  inv := lift (smallNerveMap (CategoryTheory.Prod.fst J K))
    (smallNerveMap (CategoryTheory.Prod.snd J K))
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The simplex `Δ[n]` is the nerve of the ordered set `Fin (n + 1)`. -/
@[expose] noncomputable def simplexIso (n : ℕ) :
    (Δ[n] : SSet.{u}) ≅ smallNerve.{u} (Fin (n + 1)) where
  hom :=
    { app m := TypeCat.ofHom fun x ↦ (stdSimplex.asOrderHom x).monotone.functor ⋙ AsSmall.up
      naturality _ _ _ := rfl }
  inv :=
    { app m := TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦ ULift.down ((show ComposableArrows (AsSmall.{u} (Fin (n + 1))) m.unop.len
            from x).obj i),
          fun _ _ h ↦ leOfHom (ULift.down
            ((show ComposableArrows (AsSmall.{u} (Fin (n + 1))) m.unop.len
              from x).map (homOfLE h)))⟩)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext m x
    refine stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    ext i
    rfl
  inv_hom_id := rfl

/-- The two coordinates of a vertex of a square. -/
abbrev squareCorners : SquarePoset.{u} ⥤ Fin 2 × Fin 2 := Functor.prod'
  (Monotone.functor (f := fun p : SquarePoset.{u} ↦ p.down.1) fun _ _ h ↦ h.1)
  (Monotone.functor (f := fun p : SquarePoset.{u} ↦ p.down.2) fun _ _ h ↦ h.2)

/-- The square is the nerve of the product of two ordered sets with two elements. -/
@[expose] noncomputable def squareIso :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ smallNerve.{u} (Fin 2 × Fin 2) :=
  (simplexIso 1 ⊗ᵢ simplexIso 1) ≪≫ smallNerveProdIso _ _

/-- The square `(a, -)` in `J × (Fin 2 × Fin 2)`. -/
noncomputable abbrev squareInclusion (a : J) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ smallNerve.{u} (J × (Fin 2 × Fin 2)) :=
  squareIsoNerve.hom ≫ nerveMap (squareCorners.{u} ⋙
    (Functor.prod' ((Functor.const _).obj a) (𝟭 _) : Fin 2 × Fin 2 ⥤ J × (Fin 2 × Fin 2)) ⋙
      AsSmall.up)

variable (J) in
/-- The inclusion of `J` into `J × K` at the object `k`. -/
abbrev inclusionAt (k : K) : J ⥤ J × K := Functor.prod' (𝟭 _) ((Functor.const _).obj k)

variable (J) in
/-- The inclusion of `J × Fin 2` into `J × (Fin 2 × Fin 2)` as the family of the top edges. -/
abbrev topInclusion : J × Fin 2 ⥤ J × (Fin 2 × Fin 2) :=
  (𝟭 _).prod (Functor.prod' (𝟭 _) ((Functor.const _).obj 0))

/-- A functor sends the edge of an arrow `f` to the edge of the image of `f`. -/
@[reassoc]
theorem yonedaEquiv_symm_edgeMk_comp_smallNerveMap (G : J ⥤ K) {a b : J} (f : a ⟶ b) :
    SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map f)).edge ≫ smallNerveMap.{u} G =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (G.map f))).edge :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable (J) in
/-- The cylinder on the nerve of `J` is the nerve of `J × Fin 2`. -/
@[expose] noncomputable def cylinderIso :
    smallNerve.{u} J ⊗ (Δ[1] : SSet.{u}) ≅ smallNerve.{u} (J × Fin 2) :=
  whiskerLeftIso _ (simplexIso 1) ≪≫ smallNerveProdIso _ _

/-- The start of the cylinder on the nerve of `J`. -/
@[reassoc]
theorem ι₀_cylinderIso_hom : ι₀ ≫ (cylinderIso.{u} J).hom = smallNerveMap (inclusionAt J 0) := rfl

/-- The end of the cylinder on the nerve of `J`. -/
@[reassoc]
theorem ι₁_cylinderIso_hom : ι₁ ≫ (cylinderIso.{u} J).hom = smallNerveMap (inclusionAt J 1) := rfl

/-- The arrow `(a, 0) ⟶ (a, 1)` of `J × Fin 2`. -/
abbrev cylinderArrow (a : J) : (a, (0 : Fin 2)) ⟶ (a, 1) := (𝟙 a, homOfLE (Fin.zero_le _))

/-- The edge of the cylinder over `a` is the arrow `(a, 0) ⟶ (a, 1)`. -/
@[reassoc]
theorem lift_const_cylinderIso_hom (a : J) :
    lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj a))) (𝟙 _) ≫ (cylinderIso.{u} J).hom =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (cylinderArrow a))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (congrArg ULift.up (_root_.Prod.ext
    ((Category.id_comp _).trans (Category.id_comp _)).symm (Subsingleton.elim _ _)))

/-- The product `Δ[n] ⊗ Δ[n]` is the nerve of a product of two ordered sets. -/
@[expose] noncomputable def gridIso (n : ℕ) :
    (Δ[n] : SSet.{u}) ⊗ Δ[n] ≅ smallNerve.{u} (Fin (n + 1) × Fin (n + 1)) :=
  (simplexIso n ⊗ᵢ simplexIso n) ≪≫ smallNerveProdIso _ _

/-- The step from `k` to `k + 1` in `Fin (n + 1)`. -/
@[expose] def step {n : ℕ} (k : Fin n) : Fin 2 ⥤ Fin (n + 1) :=
  Monotone.functor (f := fun e ↦ if e = 0 then k.castSucc else k.succ) (by
    intro a b h
    dsimp only
    split_ifs
    · exact le_rfl
    · exact k.castSucc_lt_succ.le
    · exfalso; omega
    · exact le_rfl)

/-- The standard square as a map to the nerve of `Fin 2 × Fin 2`. -/
theorem squareIso_hom : squareIso.{u}.hom =
    squareIsoNerve.hom ≫ nerveMap (squareCorners ⋙ AsSmall.up) := rfl

private theorem map_mkOfSucc_simplexIso {n : ℕ} (k : Fin n) :
    stdSimplex.{u}.map (SimplexCategory.mkOfSucc k) ≫ (simplexIso n).hom =
      (simplexIso 1).hom ≫ smallNerveMap (step k) := by
  have h (e : Fin 2) : (SimplexCategory.mkOfSucc k).toOrderHom e = (step k).obj e := by
    fin_cases e <;> rfl
  ext m x
  refine CategoryTheory.Functor.ext
    (fun i ↦ congrArg AsSmall.up.obj (h (stdSimplex.asOrderHom x i)))
    fun i j f ↦ ULift.ext (Subsingleton.elim _ _)

/-- The square of `Δ[n] ⊗ Δ[n]` on the vertices `k` and `k + 1` in both directions. -/
theorem map_mkOfSucc_gridIso {n : ℕ} (k : Fin n) :
    (stdSimplex.{u}.map (SimplexCategory.mkOfSucc k) ⊗ₘ
      stdSimplex.map (SimplexCategory.mkOfSucc k)) ≫ (gridIso n).hom =
      squareIso.hom ≫ smallNerveMap ((step k).prod (step k)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (smallNerveProdIso _ _).hom)
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (map_mkOfSucc_simplexIso k)
      (map_mkOfSucc_simplexIso k)))).trans rfl)

end HigherAlgebra.Nerve
