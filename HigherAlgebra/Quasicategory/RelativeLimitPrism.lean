module

public import HigherAlgebra.SimplicialSet.JoinPrism.Attachment
public import HigherAlgebra.Quasicategory.RelativeLimitExtension
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Extending lifts across a joined boundary times a simplex

The two cone cases of Higher Algebra, Proposition B.1.9 (pp. 1478–1479),
use the same filtration. A partial lift is given on the product with the
parameter boundary and on the product of the joined boundary with the
parameter simplex. The inner fibration supplies every step except the last.

For the last cell, every simplex outside the product boundary ends at the
pair of last vertices. A relative limit cone at that pair provides the final
extension. The parameter dimension must be positive so its last vertex is
already in the prescribed boundary.

* `fill` gives the lift and both restriction equations.
* `fill_iso` allows isomorphic presentations of the joined inclusion.
* `fill_cone` treats the inclusion of a diagram into its left cone.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor simplicialJoinInr
  simplicialJoinInr_naturality simplicialJoinLeftUnitIso simplicialJoinLeftUnitIso_hom)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherAlgebra.Quasicategory (exists_extension_join_of_relativeLimit_at_lastVertex
  isRelativeLimitDiagram_of_reindexIso)
open LeanFormalizations.Quasicategories (simplicialJoin_map_mono)
open CartesianMonoidalCategory (fst snd lift lift_whiskerLeft)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialSet.JoinPrism

section Boundary

/-- The last vertex belongs to the boundary in positive dimension. -/
@[expose] public noncomputable def boundaryLast {i : ℕ} (hi : 0 < i) : (∂Δ[i] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last i), by
    rw [boundary_obj_eq_univ 0 i hi]
    trivial⟩

variable {A : SSet.{u}} (U : A.Subcomplex) (D : SSet.{u}) (i : ℕ)

local notation "J" => simplicialJoin A D
local notation "K" => simplicialJoin (U : SSet) D
local notation "j" => simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D)

/-- Glue the two prescribed maps on the first stage of the prism.
The section records the last vertex and any extension restricts to both inputs. -/
private theorem glue_boundary (hi : 0 < i) {W S : SSet.{u}} (p : W ⟶ S) (q : J ⊗ Δ[i] ⟶ S)
    (f : J ⊗ (∂Δ[i] : SSet) ⟶ W) (g : K ⊗ Δ[i] ⟶ W)
    (hf : f ≫ p = (J ◁ (boundary i).ι) ≫ q)
    (hg : g ≫ p = (j ▷ Δ[i]) ≫ q)
    (h : (j ▷ (∂Δ[i] : SSet)) ≫ f = (K ◁ (boundary i).ι) ≫ g) :
    ∃ a : (boundaryPart U D i : SSet) ⟶ W,
    ∃ s : J ⟶ (boundaryPart U D i : SSet),
      a ≫ p = (boundaryPart U D i).ι ≫ q ∧
      s ≫ (boundaryPart U D i).ι = lift (𝟙 J) (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last i))) ∧
      s ≫ a = lift (𝟙 J) (SSet.const (boundaryLast hi)) ≫ f ∧
      ∀ l : J ⊗ Δ[i] ⟶ W, (boundaryPart U D i).ι ≫ l = a →
        (J ◁ (boundary i).ι) ≫ l = f ∧ (j ▷ Δ[i]) ≫ l = g := by
  have : Mono j := simplicialJoin_map_mono U.ι (𝟙 D)
  let e := asIso (Subcomplex.toRange j)
  let b := Subcomplex.unionProd.ι₁ (Subcomplex.range j) (boundary i)
  let c := (e.hom ▷ Δ[i]) ≫ Subcomplex.unionProd.ι₂ (Subcomplex.range j) (boundary i)
  have hb : b ≫ (boundaryPart U D i).ι = J ◁ (boundary i).ι := rfl
  have hc : c ≫ (boundaryPart U D i).ι = j ▷ Δ[i] := rfl
  have po : IsPushout (j ▷ (∂Δ[i] : SSet)) (K ◁ (boundary i).ι) b c :=
    (Subcomplex.unionProd.isPushout (Subcomplex.range j) (boundary i)).of_iso'
      (e ▷ᵢ (∂Δ[i] : SSet)) (Iso.refl _) (e ▷ᵢ Δ[i]) (Iso.refl _)
      rfl rfl rfl rfl
  refine ⟨po.desc f g h, lift (𝟙 J) (SSet.const (boundaryLast hi)) ≫ b, ?_, ?_, ?_, ?_⟩
  · apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, hf, ← Category.assoc, hb]
    · rw [← Category.assoc, po.inr_desc, hg, ← Category.assoc, hc]
  · rw [Category.assoc, hb, lift_whiskerLeft, SSet.const_comp]
    rfl
  · rw [Category.assoc, po.inl_desc]
  · intro l hl
    constructor
    · rw [← hb, Category.assoc, hl, po.inl_desc]
    · rw [← hc, Category.assoc, hl, po.inr_desc]

end Boundary

section LastVertex

/-- Any simplex missing from the union has surjective first projection.
Its last vertex therefore projects to the final vertex of the first simplex. -/
private theorem last_first {m n d : ℕ} (σ : (Δ[d] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[n])
    (outside : SSet.yonedaEquiv σ ∉
      Set.range (((SSet.boundary m).unionProd (SSet.boundary n)).ι.app _)) :
    (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last d))).1 =
      stdSimplex.obj₀Equiv.symm (Fin.last m) := by
  let a := SSet.yonedaEquiv σ
  have epi : Function.Surjective (stdSimplex.asOrderHom a.1) := by
    by_contra h
    exact outside ⟨⟨a, (SSet.Subcomplex.mem_unionProd_iff _ _ a).mpr (Or.inr h)⟩, rfl⟩
  have eq : a.1 (Fin.last d) = Fin.last m := by
    have h := (stdSimplex.asOrderHom a.1).monotone.map_isGreatest
      (show IsGreatest Set.univ (Fin.last d) from ⟨Set.mem_univ _, fun i _ ↦ Fin.le_last i⟩)
    rw [Set.image_univ, Set.range_eq_univ.mpr epi] at h
    exact h.unique ⟨Set.mem_univ _, fun i _ ↦ Fin.le_last i⟩
  have hσ : σ = SSet.yonedaEquiv.symm a := (SSet.yonedaEquiv.symm_apply_apply σ).symm
  rw [hσ, show stdSimplex.obj₀Equiv.symm (Fin.last d) =
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)) from rfl,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply SSet.stdSimplex.ext
  intro k
  fin_cases k
  exact eq

private theorem edge_surjective (n : ℕ) {i : ℕ} (hi : 0 < i) :
    Function.Surjective ((edge (SSet.boundary.{u} n) i).app (op ⦋0⦌)) := by
  intro x
  refine ⟨⟨x, (Subcomplex.mem_unionProd_iff _ _ x).mpr (Or.inl ?_)⟩, rfl⟩
  rw [boundary_obj_eq_univ 0 _ hi]
  trivial

private theorem last_edge {n i d : ℕ} (σ : (Δ[d] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[i])
    (outside : SSet.yonedaEquiv σ ∉ Set.range ((edge (SSet.boundary n) i).app _)) :
    σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last d)) =
      (stdSimplex.obj₀Equiv.symm (Fin.last n), stdSimplex.obj₀Equiv.symm (Fin.last i)) := by
  refine Prod.ext (last_first σ outside) ?_
  let τ := σ ≫ (β_ Δ[n] Δ[i]).hom
  have out : SSet.yonedaEquiv τ ∉ Set.range ((edge (SSet.boundary i) n).app _) := by
    rintro ⟨⟨a, ha⟩, h⟩
    change a = SSet.yonedaEquiv τ at h
    subst a
    dsimp only [τ] at ha
    rw [SSet.yonedaEquiv_comp] at ha
    refine outside ⟨⟨SSet.yonedaEquiv σ, ?_⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).mpr
      ((Subcomplex.mem_unionProd_iff _ _ _).mp ha).symm
  exact last_first τ out

end LastVertex

section Reindex

variable {D W S : SSet.{u}}

/-- The end stage of the prism replaces the index D by D × Δ[0]. -/
private theorem limit_fst (p : W ⟶ S)
    (a : simplicialJoin (Δ[0] : SSet.{u}) D ⟶ W) (h : IsRelativeLimitDiagram p a) :
    IsRelativeLimitDiagram p (simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ fst D (Δ[0] : SSet.{u})) ≫ a) := by
  have : IsIso (fst D (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀
      (BinaryFan.mk (fst D Δ[0]) (snd D Δ[0]))).mp
        ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct D Δ[0]⟩
  exact isRelativeLimitDiagram_of_reindexIso _ p a h

end Reindex

section LastStage

variable {A W S : SSet.{u}} {n m : ℕ}

/-- The last vertex of a standard simplex. -/
public noncomputable abbrev vertex (n : ℕ) :=
  stdSimplex.obj₀Equiv.{u}.symm (Fin.last n)

/-- The cone on the diagram determined by the last vertex of the prefix simplex. -/
public noncomputable abbrev atTip (n : ℕ) (D : SSet.{u}) :=
  simplicialJoinBifunctor.map
    ((SSet.const (vertex n) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ×ₘ 𝟙 D)

private theorem join_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (T : SSet.{u}) :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 T) ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 T) =
      simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 T) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

variable (D : SSet.{u})
local notation "U" => boundary n
local notation "J" => simplicialJoin Δ[n] D
local notation "B" => boundaryPart U D m
local notation "C" => stage U D m m

private theorem extend_boundary (p : W ⟶ S) [InnerFibration p] (hm : 0 < m)
    (q : J ⊗ Δ[m] ⟶ S)
    (a : (B : SSet.{u}) ⟶ W) (ha : a ≫ p = (B).ι ≫ q)
    (s : J ⟶ (B : SSet.{u}))
    (hs : s ≫ (B).ι = lift (𝟙 (J)) (SSet.const (vertex m)))
    (hl : IsRelativeLimitDiagram p (atTip n D ≫ s ≫ a)) :
    ∃ l : J ⊗ Δ[m] ⟶ W, (B).ι ≫ l = a ∧ l ≫ p = q := by
  obtain ⟨c,hc,hp⟩ := extend_to_cut U D p m q a ha m le_rfl
  let j := simplicialJoinBifunctor.map (edge U m ×ₘ 𝟙 (D ⊗ Δ[0]))
  have hv : (⊤ : (J ⊗ Δ[m]).Subcomplex) = C ⊔ Subcomplex.range (cell Δ[n] D m 0) :=
    (finish U D m).symm.trans (stage_succ U D m 0)
  suffices ∃ d : ((⊤ : (J ⊗ Δ[m]).Subcomplex) : SSet.{u}) ⟶ W,
      Subcomplex.homOfLE (show C ≤ ⊤ from le_top) ≫ d = c ∧
      d ≫ p = (⊤ : (J ⊗ Δ[m]).Subcomplex).ι ≫ q by
    obtain ⟨d,hd,hdp⟩ := this
    refine ⟨(Subcomplex.topIso _).inv ≫ d, ?_, ?_⟩
    · rw [← hc, ← hd, ← Category.assoc, ← Category.assoc, Subcomplex.homOfLE_comp]
      congr 1
    · rw [Category.assoc, hdp, ← Category.assoc, ← Subcomplex.topIso_hom, Iso.inv_hom_id,
        Category.id_comp]
  apply attach _ _ _ hv j (preimage_last U D m) p q c hp
  intro t ht htt
  obtain ⟨v,hv⟩ := edge_surjective.{u} n hm (vertex n, vertex m)
  apply exists_extension_join_of_relativeLimit_at_lastVertex (edge U m) p _ _ htt (edge_surjective n hm) v
  · intro k σ ho
    exact hv.trans (last_edge σ ho).symm
  · let w := simplicialJoinBifunctor.map
      ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 (D ⊗ Δ[0]))
    let π := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ fst D Δ[0])
    have eq : w ≫ t = π ≫ atTip n D ≫ s ≫ Subcomplex.homOfLE (boundary_le U D m m) := by
      apply (cancel_mono (C).ι).mp
      simp only [Category.assoc, ht, Subcomplex.homOfLE_ι, hs]
      have eqv : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ edge U m =
          SSet.const ((vertex n, vertex m) : (Δ[n] ⊗ Δ[m] : SSet.{u}) _⦋0⦌) := by
        rw [SSet.const_comp, hv]
      dsimp only [w,j]
      rw [← Category.assoc, join_comp, eqv]
      exact tip_cell Δ[n] D m (vertex n)
    change IsRelativeLimitDiagram p (w ≫ t ≫ c)
    erw [← Category.assoc, eq, Category.assoc, Category.assoc, Category.assoc, hc]
    exact limit_fst p _ hl

end LastStage

section Lifting

variable {W S : SSet.{u}} (D : SSet.{u}) (n m : ℕ)

section

local notation "J" => simplicialJoin Δ[n] D
local notation "K" => simplicialJoin (∂Δ[n] : SSet) D

/-- Product lifting for the boundary of a simplex joined with a diagram.
The parameter has positive dimension. Only the cone at the pair of last
vertices is required to be a relative limit. -/
public theorem fill (hm : 0 < m) (p : W ⟶ S) [InnerFibration p]
    (q : J ⊗ Δ[m] ⟶ S)
    (f : J ⊗ (∂Δ[m] : SSet.{u}) ⟶ W)
    (g : K ⊗ Δ[m] ⟶ W)
    (hf : f ≫ p = (J ◁ (boundary m).ι) ≫ q)
    (hg : g ≫ p = (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D) ▷ Δ[m]) ≫ q)
    (h : (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D) ▷ (∂Δ[m] : SSet.{u})) ≫ f =
      (K ◁ (boundary m).ι) ≫ g)
    (hl : IsRelativeLimitDiagram p
      (atTip n D ≫ lift (𝟙 (J)) (SSet.const (boundaryLast hm)) ≫ f)) :
    ∃ l : J ⊗ Δ[m] ⟶ W, l ≫ p = q ∧ (J ◁ (boundary m).ι) ≫ l = f ∧
      (simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D) ▷ Δ[m]) ≫ l = g := by
  obtain ⟨a,s,ha,hs,hsf,out⟩ := glue_boundary (boundary n) D m hm p q f g hf hg h
  obtain ⟨l,he,hp⟩ := extend_boundary D p hm q a ha s hs (by rw [hsf]; exact hl)
  exact ⟨l,hp,out l he⟩

end

/-- Change the presentation of the joined boundary inclusion by isomorphisms.
The relative-limit test is made at the image of the last vertex. -/
public theorem fill_iso (hm : 0 < m) {K J : SSet.{u}} (j : K ⟶ J)
    (d : simplicialJoin (∂Δ[n] : SSet.{u}) D ≅ K)
    (e : simplicialJoin (Δ[n] : SSet.{u}) D ≅ J)
    (he : d.hom ≫ j = simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 D) ≫ e.hom)
    (p : W ⟶ S) [InnerFibration p] (q : J ⊗ Δ[m] ⟶ S)
    (f : J ⊗ (∂Δ[m] : SSet.{u}) ⟶ W) (g : K ⊗ Δ[m] ⟶ W)
    (hf : f ≫ p = (J ◁ (boundary m).ι) ≫ q)
    (hg : g ≫ p = (j ▷ Δ[m]) ≫ q)
    (h : (j ▷ (∂Δ[m] : SSet.{u})) ≫ f = (K ◁ (boundary m).ι) ≫ g)
    (hl : IsRelativeLimitDiagram p
      (atTip n D ≫ e.hom ≫ lift (𝟙 J) (SSet.const (boundaryLast hm)) ≫ f)) :
    ∃ l : J ⊗ Δ[m] ⟶ W, l ≫ p = q ∧ (J ◁ (boundary m).ι) ≫ l = f ∧
      (j ▷ Δ[m]) ≫ l = g := by
  obtain ⟨l, hp, hl₁, hl₂⟩ := fill D n m hm p (e.hom ▷ Δ[m] ≫ q)
    (e.hom ▷ (∂Δ[m] : SSet.{u}) ≫ f) (d.hom ▷ Δ[m] ≫ g)
    (by rw [Category.assoc, hf, whisker_exchange_assoc])
    (by rw [Category.assoc, hg, ← comp_whiskerRight_assoc, he, comp_whiskerRight_assoc])
    (by rw [← comp_whiskerRight_assoc, ← he, comp_whiskerRight_assoc, h, whisker_exchange_assoc])
    (by
      rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, Category.id_comp]
      rw [← Category.assoc e.hom, CartesianMonoidalCategory.comp_lift,
        Category.comp_id, SSet.comp_const] at hl
      exact hl)
  refine ⟨e.inv ▷ Δ[m] ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, hp, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  · rw [whisker_exchange_assoc, hl₁, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  · apply (cancel_epi (d.hom ▷ Δ[m])).mp
    rw [← comp_whiskerRight_assoc, he, comp_whiskerRight_assoc, ← comp_whiskerRight_assoc e.hom,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp, hl₂]

end Lifting

section Cone

variable {W S : SSet.{u}} (D : SSet.{u}) (m : ℕ)

local notation "J" => simplicialJoin Δ[0] D

/-- The cone case has no prefix boundary. Its prescribed right face is the
original diagram, and its limit test uses the entire cone. -/
public theorem fill_cone (hm : 0 < m) (p : W ⟶ S) [InnerFibration p]
    (q : J ⊗ Δ[m] ⟶ S) (f : J ⊗ (∂Δ[m] : SSet.{u}) ⟶ W) (g : D ⊗ Δ[m] ⟶ W)
    (hf : f ≫ p = (J ◁ (boundary m).ι) ≫ q)
    (hg : g ≫ p = (simplicialJoinInr Δ[0] D ▷ Δ[m]) ≫ q)
    (h : (simplicialJoinInr Δ[0] D ▷ (∂Δ[m] : SSet.{u})) ≫ f =
      (D ◁ (boundary m).ι) ≫ g)
    (hl : IsRelativeLimitDiagram p (lift (𝟙 (J)) (SSet.const (boundaryLast hm)) ≫ f)) :
    ∃ l : J ⊗ Δ[m] ⟶ W, l ≫ p = q ∧ (J ◁ (boundary m).ι) ≫ l = f ∧
      (simplicialJoinInr Δ[0] D ▷ Δ[m]) ≫ l = g := by
  let h₀ : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  refine fill_iso D 0 m hm (simplicialJoinInr Δ[0] D)
    (simplicialJoinLeftUnitIso h₀ D).symm (Iso.refl _) ?_ p q f g hf hg h ?_
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_comp_eq,
      simplicialJoinLeftUnitIso_hom, simplicialJoinInr_naturality, Category.id_comp]
  · have ht : atTip 0 D = 𝟙 (J) := by
      unfold atTip
      rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (vertex 0)) (𝟙 Δ[0])]
      exact simplicialJoinBifunctor.map_id _
    rw [ht]
    exact hl

end Cone

end HigherAlgebra.SimplicialSet.JoinPrism
