module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter4.Necklaces
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
-- Recognition for an injective map with a fixed join coordinate. The public
-- isomorphism criterion would also require surjectivity over each endpoint.
import all LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
# The cells of a prism on a join

In the proof of HA B.1.9, the cell at height `i` of `(A ⋆ D) × Δ[i + r]`
is `(A × Δ[i]) ⋆ (D × Δ[r])`. The two parameter intervals meet at `i`.
The projection to `A ⋆ D` tells which side of the join a vertex belongs to,
even at this shared parameter value. Consequently the cell map is
a monomorphism. For `r = 0`, the cone on `D` at the last prefix vertex lies
entirely over the final parameter vertex.
-/

open CategoryTheory Opposite SSet MonoidalCategory
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality simplicialJoin_vertex_mem_range)
open HigherToposTheory (simplicialJoinStdIso simplicialJoinStdIso_inl
  simplicialJoinStdIso_inr)
open LeanFormalizations.Quasicategories (simplicialJoinColor simplicialJoinColor_naturality
  isPullback_simplicialJoinInl_color isPullback_simplicialJoinInr_color)
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialSet.JoinPrism

@[expose] public section
noncomputable section

/-- The initial block of the parameter interval, ending at the shared vertex. -/
abbrev «prefix» (i r : ℕ) : ⦋i⦌ ⟶ ⦋i + r⦌ :=
  SimplexCategory.subinterval 0 i (by omega)

/-- The final block of the parameter interval, starting at the shared vertex. -/
abbrev suffix (i r : ℕ) : ⦋r⦌ ⟶ ⦋i + r⦌ :=
  SimplexCategory.subinterval i r le_rfl

/-- Inclusion of the front parameter simplex. -/
abbrev front (i r : ℕ) : (Δ[i] : SSet.{u}) ⟶ Δ[i + r] := stdSimplex.map («prefix» i r)

/-- Inclusion of the back parameter simplex. -/
abbrev back (i r : ℕ) : (Δ[r] : SSet.{u}) ⟶ Δ[i + r] := stdSimplex.map (suffix i r)

/-- The front segment preserves vertex indices. -/
theorem prefix_val (i r : ℕ) (x : Fin (i + 1)) :
    ((«prefix» i r).toOrderHom x).val = x.val :=
  (HigherToposTheory.subinterval_apply _ _ _ _ x).trans (Nat.zero_add _)

/-- The back segment shifts vertex indices by the cut. -/
theorem suffix_val (i r : ℕ) (x : Fin (r + 1)) :
    ((suffix i r).toOrderHom x).val = i + x.val :=
  HigherToposTheory.subinterval_apply _ _ _ _ x

/-- The index of the degeneracy merging the two copies of the shared vertex. -/
private abbrev cut (i r : ℕ) : Fin (i + r + 1) := ⟨i, by omega⟩

private theorem first_block (i r : ℕ) :
    AugmentedSimplexCategory.inl' ⦋i⦌ ⦋r⦌ ≫ SimplexCategory.σ (cut i r) = «prefix» i r := by
  ext x
  change ((cut i r).predAbove ((AugmentedSimplexCategory.inl' ⦋i⦌ ⦋r⦌).toOrderHom x)).val =
    ((«prefix» i r).toOrderHom x).val
  rw [AugmentedSimplexCategory.inl'_eval, Fin.predAbove_of_le_castSucc, prefix_val]
  · rfl
  · change x.val ≤ i
    exact Nat.le_of_lt_succ x.isLt

private theorem second_block (i r : ℕ) :
    AugmentedSimplexCategory.inr' ⦋i⦌ ⦋r⦌ ≫ SimplexCategory.σ (cut i r) = suffix i r := by
  ext x
  change ((cut i r).predAbove ((AugmentedSimplexCategory.inr' ⦋i⦌ ⦋r⦌).toOrderHom x)).val =
    ((suffix i r).toOrderHom x).val
  rw [AugmentedSimplexCategory.inr'_eval, Fin.predAbove_of_castSucc_lt, suffix_val]
  · change i + 1 + x.val - 1 = i + x.val
    omega
  · change i < i + 1 + x.val
    omega

/-- The parameter simplex map identifies the final vertex of the first block
with the first vertex of the second block. -/
private abbrev collapse (i r : ℕ) : simplicialJoin (Δ[i] : SSet.{u}) Δ[r] ⟶ Δ[i + r] :=
  (simplicialJoinStdIso i r).hom ≫ stdSimplex.σ (cut i r)

private theorem inl_collapse (i r : ℕ) :
    simplicialJoinInl (Δ[i] : SSet.{u}) Δ[r] ≫ collapse i r = front i r := by
  unfold collapse
  rw [← Category.assoc, simplicialJoinStdIso_inl, CosimplicialObject.σ, ← Functor.map_comp,
    first_block]

private theorem inr_collapse (i r : ℕ) :
    simplicialJoinInr (Δ[i] : SSet.{u}) Δ[r] ≫ collapse i r = back i r := by
  unfold collapse
  rw [← Category.assoc, simplicialJoinStdIso_inr, CosimplicialObject.σ, ← Functor.map_comp,
    second_block]

section

variable (A D : SSet.{u}) (i r : ℕ)

/-- The cell map forgets the parameter in the first projection and joins the two
parameter simplices in the second, identifying the two copies of the cut. -/
def cell : simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r]) ⟶ simplicialJoin A D ⊗ Δ[i + r] :=
  lift (simplicialJoinBifunctor.map (fst A Δ[i] ×ₘ fst D Δ[r]))
    (simplicialJoinBifunctor.map (snd A Δ[i] ×ₘ snd D Δ[r]) ≫
      (simplicialJoinStdIso i r).hom ≫ stdSimplex.σ ⟨i, by omega⟩)

private theorem cell_fst : cell A D i r ≫ fst _ _ =
    simplicialJoinBifunctor.map (fst A Δ[i] ×ₘ fst D Δ[r]) :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem cell_snd : cell A D i r ≫ snd _ _ =
    simplicialJoinBifunctor.map (snd A Δ[i] ×ₘ snd D Δ[r]) ≫ collapse i r :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The restriction to the left factor uses the front parameter simplex. -/
@[reassoc]
theorem inl_cell :
    simplicialJoinInl (A ⊗ Δ[i]) (D ⊗ Δ[r]) ≫ cell A D i r =
      lift (fst A Δ[i] ≫ simplicialJoinInl A D) (snd A Δ[i] ≫ front i r) := by
  unfold cell
  rw [CartesianMonoidalCategory.comp_lift, simplicialJoinInl_naturality, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc, inl_collapse]

/-- The restriction to the right factor uses the back parameter simplex. -/
@[reassoc]
theorem inr_cell :
    simplicialJoinInr (A ⊗ Δ[i]) (D ⊗ Δ[r]) ≫ cell A D i r =
      lift (fst D Δ[r] ≫ simplicialJoinInr A D) (snd D Δ[r] ≫ back i r) := by
  unfold cell
  rw [CartesianMonoidalCategory.comp_lift, simplicialJoinInr_naturality, ← Category.assoc,
    simplicialJoinInr_naturality, Category.assoc, inr_collapse]

end

private theorem tensor_mono {A B X Y : SSet.{u}} (f : A ⟶ B) (g : X ⟶ Y)
    [Mono f] [Mono g] : Mono (lift (fst A X ≫ f) (snd A X ≫ g)) := by
  change Mono (f ⊗ₘ g)
  rw [tensorHom_def]
  have : Mono (f ▷ X) := inferInstanceAs (Mono ((tensorRight X).map f))
  have : Mono (B ◁ g) := inferInstanceAs (Mono ((tensorLeft B).map g))
  infer_instance

/-- Matching the cut via the first projection distinguishes the two copies of the
overlap vertex in the parameter. Within each block both maps are monomorphisms. -/
instance mono_cell (A D : SSet.{u}) (i r : ℕ) : Mono (cell A D i r) := by
  have : Mono (simplicialJoinInl A D) :=
    (isPullback_simplicialJoinInl_color A D).mono_fst_of_mono
  have : Mono (simplicialJoinInr A D) :=
    (isPullback_simplicialJoinInr_color A D).mono_fst_of_mono
  have := tensor_mono (simplicialJoinInl A D) (front i r)
  have := tensor_mono (simplicialJoinInr A D) (back i r)
  let c := fst (simplicialJoin A D) (Δ[i + r] : SSet.{u}) ≫ simplicialJoinColor A D
  have hc : cell A D i r ≫ c = simplicialJoinColor (A ⊗ Δ[i]) (D ⊗ Δ[r]) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ simplicialJoinColor A D) (cell_fst A D i r)).trans
        (simplicialJoinColor_naturality _ _))
  constructor
  intro T f g eq
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with
  | _ n =>
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    exact LeanFormalizations.Quasicategories.injective_extension
      (cell A D i r) (inl_cell A D i r) (inr_cell A D i r) c hc _ _
      ((Category.assoc _ f _).trans
        ((congrArg (SSet.yonedaEquiv.symm x ≫ ·) eq).trans (Category.assoc _ g _).symm))

/-- The join over a final prefix vertex lies entirely at the last parameter.
This identifies the cone used at the last stage of the prism. -/
theorem tip_cell (A D : SSet.{u}) (i : ℕ) (v : A _⦋0⦌) :
    let t := stdSimplex.obj₀Equiv.symm (Fin.last i)
    simplicialJoinBifunctor.map
        ((SSet.const ((v, t) : (A ⊗ Δ[i]) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ A ⊗ Δ[i]) ×ₘ
          𝟙 (D ⊗ Δ[0])) ≫ cell A D i 0 =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ fst D Δ[0]) ≫
      simplicialJoinBifunctor.map ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ×ₘ 𝟙 D) ≫
      lift (𝟙 (simplicialJoin A D)) (SSet.const (Y := Δ[i + 0]) t) := by
  intro t
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, cell_fst, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.comp_id,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  · rw [Category.assoc, cell_snd, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.comp_const]
    refine LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices fun z ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := simplicialJoin_vertex_mem_range _ _ z
    · rw [← NatTrans.comp_app_apply, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.assoc, inl_collapse]
      apply stdSimplex.obj₀Equiv.injective
      apply Fin.ext
      exact prefix_val i 0 (Fin.last i)
    · rw [← NatTrans.comp_app_apply, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, ← Category.assoc, simplicialJoinInr_naturality,
        Category.assoc, inr_collapse]
      apply stdSimplex.obj₀Equiv.injective
      apply Fin.ext
      exact (suffix_val i 0 (stdSimplex.obj₀Equiv x.2)).trans (by
        rw [Subsingleton.elim (α := Fin 1) (stdSimplex.obj₀Equiv x.2) 0]
        rfl)

end
end
end HigherAlgebra.SimplicialSet.JoinPrism
