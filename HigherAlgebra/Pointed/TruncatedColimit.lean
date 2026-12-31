module

public import HigherAlgebra.Limits.ConeTransformations
public import HigherAlgebra.Pointed.SuspensionGridColimit
public import HigherAlgebra.SimplexCategory.InjectiveSimplices
public import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction

/-!
# Colimits of truncated simplicial objects that are zero in low degrees

Let `F` be a functor from the opposite of the category of the ordinals `[k]` with `k ≤ n` to a
quasicategory with finite colimits. Then `F` has a colimit (`exists_isColimitDiagram_truncated`),
because the category of nonempty faces of the `n`-simplex is finite and maps to the index category
by a cofinal functor.

Suppose that `F [k]` is a zero object for `k < n`, and let `H` be a suspension grid. We compare the
colimit of `F` with the vertex `(n, n)` of `H`. Both are colimits over the nonempty faces of the
`n`-simplex, of diagrams which are zero at all proper faces. So a map from `F [n]` to the vertex
`(0, 0)` of `H` extends to a transformation of the two colimit cones, and all extensions have the
same component from the colimit of `F` to the vertex `(n, n)` of `H`
(`exists_homotopy_truncatedColimit`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.SimplexCategory
open LeanFormalizations.Quasicategories (IsZero IsFinal)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} [C.Quasicategory] {n : ℕ}

/-! ### Existence -/

private theorem finite_nerve_faces (n : ℕ) :
    (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ).Finite := by
  let P : Type u := (ULift.{u} (Finset (Fin (n + 1))))ᵒᵈ
  let G : (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ ⥤ P :=
    { obj x := OrderDual.toDual ⟨Face.vertices (.of (ULift.down x.unop))⟩
      map h := homOfLE ((Face.nonempty_hom_iff _ _).1 ⟨WithInitial.incl.map h.unop.down⟩)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  have : (nerve P).Finite := FinitePosetAttachment.nerveFin
  have (k : SimplexCategoryᵒᵖ) : Mono ((nerveMap G).app k) := by
    refine (CategoryTheory.mono_iff_injective _).2 fun x y h ↦ ?_
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Quiver.Hom.unop_inj
      (ULift.ext (Subsingleton.elim _ _))
    have h' : G.obj (x.obj i) = G.obj (y.obj i) :=
      congrArg (fun z : ComposableArrows P _ ↦ z.obj i) h
    exact Opposite.unop_injective (ULift.ext (WithInitial.of.inj
      (Face.vertices_injective (congrArg ULift.down (congrArg OrderDual.ofDual h')))))
  have : Mono (nerveMap G) := NatTrans.mono_of_mono_app _
  exact SSet.finite_of_mono (nerveMap G)

/-- A functor from the opposite of the category of the ordinals `[k]` with `k ≤ n` to a
quasicategory with finite colimits has a colimit. -/
theorem exists_isColimitDiagram_truncated (hC : AdmitsFiniteColimits C)
    (F : nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ ⟶ C) :
    ∃ c : simplicialJoin (nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ) Δ[0] ⟶ C,
      simplicialJoinInl _ _ ≫ c = F ∧ IsColimitDiagram c := by
  have := finite_nerve_faces.{u} n
  obtain ⟨q, hq, hc⟩ := hC _ (nerveMap (injectiveSource.{u} n).op ≫ F)
  exact exists_colimitDiagram_of_cofinal_restriction (isCofinal_nerveMap_op_injectiveSource n) F
    hq hc

/-! ### Comparison with a suspension grid -/

private theorem eq_whole_of_hom (e : (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ)
    (h : e ⟶ op ⟨⟨Over.mk (𝟙 _), Function.injective_id⟩⟩) :
    e = op ⟨⟨Over.mk (𝟙 _), Function.injective_id⟩⟩ :=
  Opposite.unop_injective (ULift.ext_iff.2 (WithInitial.of.inj
    (Face.eq_whole_of_hom (WithInitial.incl.map h.unop.down))))

/-- Let `c` be a colimit cone of a functor from the opposite of the category of the ordinals `[k]`
with `k ≤ n` which is a zero object at `[k]` for `k < n`. Let `H` be a suspension grid, and let `g`
be a map from the value of `c` at `[n]` to the value of `H` at `(0, 0)` in the homotopy category.
Restrict `c` and `H` to the nonempty faces of the `n`-simplex, with the empty face as cone point.

* There is a transformation of the restrictions with component `g` at the whole simplex.
* All these transformations have the same component `θ` at the cone point, and `θ` is an isomorphism
  if `g` is an isomorphism. -/
theorem exists_homotopy_truncatedColimit {H : (Δ[n] : SSet.{u}) ⊗ Δ[n] ⟶ C}
    (hH : IsSuspensionGrid H)
    {ψ : simplicialJoin (nerve (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) Δ[0] ⟶ _}
    (hψ : IsFaceMap ψ)
    {c : simplicialJoin (nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ) Δ[0] ⟶ C}
    (hc : IsColimitDiagram c)
    (hc' : ∀ a : SimplexCategory.Truncated n, a.obj.len < n →
      IsZero C (c.app _ ((simplicialJoinInl _ _).app _ (nerveVertex (op ⟨a⟩)))))
    {x : C _⦋0⦌} (hx : c.app _ ((simplicialJoinInl _ _).app _
      (nerveVertex (op ⟨⟨⦋n⦌, le_rfl⟩⟩))) = x)
    (g : mk x ⟶ mk (H.app _ (gridVertex 0 0))) :
    let c₁ := simplicialJoinBifunctor.map (nerveMap (injectiveSource.{u} n).op ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫ c
    let StartsWith (α : SSet.Homotopy c₁ (ψ ≫ H)) : Prop :=
      ∃ a : SSet.Edge x (H.app _ (gridVertex 0 0)), a.edge = component α
        ((simplicialJoinInl _ _).app _ (nerveVertex
          (op ⟨⟨Over.mk (𝟙 _), Function.injective_id⟩⟩))) ∧ homMk a = g
    (∃ α, StartsWith α) ∧
    ∃ θ : mk (c.app _ (SSet.yonedaEquiv (simplicialJoinInr _ _))) ⟶
        mk (H.app _ (gridVertex (Fin.last n) (Fin.last n))),
      (∀ α, StartsWith α → ∃ b : SSet.Edge (c.app _ (SSet.yonedaEquiv (simplicialJoinInr _ _)))
          (H.app _ (gridVertex (Fin.last n) (Fin.last n))),
        b.edge = component α (SSet.yonedaEquiv (simplicialJoinInr _ _)) ∧ homMk b = θ) ∧
      (IsIso g → IsIso θ) := by
  intro c₁ StartsWith
  have hc₁ : IsColimitDiagram c₁ :=
    (isColimitDiagram_restrict_iff (isCofinal_nerveMap_op_injectiveSource n) c).1 hc
  have hd : IsColimitDiagram (ψ ≫ H) := hψ.isColimitDiagram_comp hH.isPushoutSquare
  have hw' (e : (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ) : Subsingleton (e ⟶ e) :=
    ⟨fun _ _ ↦ Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))⟩
  have hinl : simplicialJoinInl _ _ ≫ c₁ =
      nerveMap (injectiveSource.{u} n).op ≫ simplicialJoinInl _ _ ≫ c := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  have hinr : simplicialJoinInr _ _ ≫ c₁ = simplicialJoinInr _ _ ≫ c := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have hc₁v (f : (isInjective n).FullSubcategory) :
      c₁.app _ ((simplicialJoinInl _ _).app _ (nerveVertex (op ⟨f⟩))) =
        c.app _ ((simplicialJoinInl _ _).app _ (nerveVertex (op ⟨f.obj.left⟩))) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hinl (op ⦋0⦌)) _).trans ?_
    exact congrArg (fun z ↦ c.app _ ((simplicialJoinInl _ _).app _ z)) (ComposableArrows.ext₀ rfl)
  have h₁ (e : (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ)
      (he : e ≠ op ⟨⟨Over.mk (𝟙 _), Function.injective_id⟩⟩) :
      IsFinal C ((simplicialJoinInl _ _ ≫ ψ ≫ H).app _ (nerveVertex e)) := by
    have h := hH.isZero _ _ (least_ne_of_ne_whole (f := ULift.down e.unop) fun h ↦
      he (Opposite.unop_injective (ULift.ext_iff.2 (WithInitial.of.inj h))))
    rw [← hψ.app_face] at h
    exact h.2
  have h₂ (e : (AsSmall.{u} (isInjective n).FullSubcategory)ᵒᵖ)
      (he : e ≠ op ⟨⟨Over.mk (𝟙 _), Function.injective_id⟩⟩) :
      IsFinal C ((simplicialJoinInl _ _ ≫ c₁).app _ (nerveVertex e)) := by
    have h := hc' (ULift.down e.unop).obj.left (not_le.1 fun h ↦
      he (Opposite.unop_injective (ULift.ext_iff.2 (WithInitial.of.inj
        (Face.eq_whole_of_le_degree (x := .of (ULift.down e.unop)) (Int.ofNat_le.2 h))))))
    rw [← hc₁v] at h
    exact h.2
  have hx' := (hc₁v ⟨Over.mk (𝟙 _), Function.injective_id⟩).trans hx
  have hy : (ψ ≫ H).app _ ((simplicialJoinInl _ _).app _ (nerveVertex
      (op ⟨⟨Over.mk (𝟙 _), Function.injective_id⟩⟩))) = H.app _ (gridVertex 0 0) := by
    refine congrArg (H.app _) ((hψ.app_face _).trans (congrArg (gridVertex 0) ?_))
    have h : (Finset.univ.image (fun i : Fin (n + 1) ↦ i))ᶜ.sup id = 0 := by
      rw [Finset.image_id', Finset.compl_univ, Finset.sup_empty, bot_eq_zero]
    exact h
  have hz : c₁.app _ (SSet.yonedaEquiv (simplicialJoinInr _ _)) =
      c.app _ (SSet.yonedaEquiv (simplicialJoinInr _ _)) := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hinr]
  refine ⟨exists_homotopy_component_eq eq_whole_of_hom (hw' _) hc₁ h₁ hx' hy g, ?_⟩
  obtain ⟨θ, h, h'⟩ := exists_forall_component_eq eq_whole_of_hom (hw' _) hc₁ h₁ hx' hy g _ hz
    (congrArg (H.app _) hψ.app_conePoint)
  exact ⟨θ, h, h' hd h₂⟩

end HigherAlgebra.Pointed
