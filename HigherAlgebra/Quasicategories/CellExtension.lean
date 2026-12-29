module

public import LeanFormalizations.Quasicategories.InitialObjects
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Extension along cells with an initial or a final corner

Let `S` be a simplicial subset of `B` and `f : S ⟶ C` a map. Suppose that for every simplex of `B`
outside `S` the first vertex lies in `S` and goes to an initial vertex of `C`, or the last vertex
lies in `S` and goes to a final vertex. Then `f` extends to `B`. The extension is built one skeleton
at a time. Each cell is filled by the lifting property of the initial or final vertex.

The main result is stated for a family of maps `K j ⟶ B` in place of `S`, with compatible maps
`K j ⟶ C`. The subset `S` is then the union of the images.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial IsFinal boundaryFirstVertex boundaryLastVertex
  isInitial_iff_boundary)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {B C : SSet.{u}}

section

open SSet.relativeCellComplexOfMono

private theorem exists_extension_of_subcomplex (S : B.Subcomplex) (f : (S : SSet.{u}) ⟶ C)
    (h : ∀ (n : ℕ) (x : B _⦋n⦌), x ∉ S.obj (op ⦋n⦌) →
      (∃ y, y.1 = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x ∧
        IsInitial C (f.app (op ⦋0⦌) y)) ∨
      ∃ y, y.1 = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x ∧
        IsFinal C (f.app (op ⦋0⦌) y)) :
    ∃ F : B ⟶ C, S.ι ≫ F = f := by
  let i := S.ι
  let cells := relativeCellComplexOfMono i
  let inc (d : ℕ) : (skeletonOfMono i d : SSet.{u}) ⟶ B := (skeletonOfMono i d).ι
  let old (d : ℕ) : (S : SSet.{u}) ⟶ (skeletonOfMono i d : SSet.{u}) :=
    Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
  have old_inc (d : ℕ) : old d ≫ inc d = i := rfl
  let Stage (d : ℕ) := { k : (skeletonOfMono i d : SSet.{u}) ⟶ C // old d ≫ k = f }
  let isoBot : (skeletonOfMono i 0 : SSet.{u}) ≅ S := cells.isoBot
  have old_zero : old 0 = isoBot.inv := (cancel_mono (inc 0)).1 ((old_inc 0).trans cells.fac.symm)
  let start : Stage 0 := ⟨isoBot.hom ≫ f, by rw [old_zero, Iso.inv_hom_id_assoc]⟩
  have advance (d : ℕ) (prev : Stage d) : ∃ next : Stage (d + 1), r i d ≫ next.1 = prev.1 := by
    have lifts (c : Cell i d) : ∃ k : (Δ[d] : SSet.{u}) ⟶ C,
        (boundary d).ι ≫ k = c.ιSigmaBoundary ≫ t i d ≫ prev.1 := by
      have hc : c.simplex ∉ S.obj (op ⦋d⦌) := fun hx => c.notMem ⟨⟨_, hx⟩, rfl⟩
      have val (y : (∂Δ[d] : SSet.{u}) _⦋0⦌) (s : (S : SSet.{u}) _⦋0⦌)
          (hs : s.1 = c.map.app (op ⦋0⦌) y.1) :
          (c.ιSigmaBoundary ≫ t i d ≫ prev.1).app (op ⦋0⦌) y = f.app (op ⦋0⦌) s := by
        have h₁ : (c.ιSigmaBoundary ≫ t i d) ≫ inc d = (boundary d).ι ≫ c.map := by
          rw [Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
        have h₂ : (c.ιSigmaBoundary ≫ t i d).app (op ⦋0⦌) y = (old d).app (op ⦋0⦌) s :=
          Subtype.ext ((show _ = c.map.app (op ⦋0⦌) y.1 from
            ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) y).trans hs.symm)
        exact (congrArg (prev.1.app (op ⦋0⦌)) h₂).trans
          (ConcreteCategory.congr_hom (congr_app prev.2 (op ⦋0⦌)) s)
      have vertex (k : Fin (d + 1)) : c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
          B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op c.simplex :=
        yonedaEquiv_symm_app_objEquiv_symm _ _
      cases d with
      | zero =>
        refine absurd ?_ hc
        have h₀ (k : Fin 1) : B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ k).op c.simplex = c.simplex := by
          rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ k = 𝟙 _ from Subsingleton.elim _ _]
          exact ConcreteCategory.congr_hom (B.map_id _) _
        rcases h 0 _ hc with ⟨y, hy, -⟩ | ⟨y, hy, -⟩
        all_goals rw [h₀] at hy; exact hy ▸ y.2
      | succ n =>
        rcases h (n + 1) _ hc with ⟨y, hy, hi⟩ | ⟨y, hy, hi⟩
        · exact isInitial_iff_boundary.1 hi n _ (val (boundaryFirstVertex n) y
            (hy.trans (vertex 0).symm))
        · exact hi n _ (val (boundaryLastVertex n) y (hy.trans (vertex _).symm))
    choose cellLift hl using lifts
    have hw : t i d ≫ prev.1 = l i d ≫ Sigma.desc cellLift := by
      ext c : 1
      rw [c.ι_l_assoc, Sigma.ι_comp_desc]
      exact (hl c).symm
    refine ⟨⟨(isPushout i d).desc prev.1 (Sigma.desc cellLift) hw, ?_⟩,
      (isPushout i d).inl_desc _ _ _⟩
    exact (congrArg (old d ≫ ·) ((isPushout i d).inl_desc prev.1 _ hw)).trans prev.2
  let build : ∀ d : ℕ, Stage d := Nat.rec start fun d prev ↦ (advance d prev).choose
  let c : Cocone cells.F := ⟨C, NatTrans.ofSequence (fun d ↦ (build d).1) fun d ↦
    (advance d (build d)).choose_spec.trans (Category.comp_id _).symm⟩
  refine ⟨cells.isColimit.desc c, ?_⟩
  exact (congrArg (old 0 ≫ ·) (cells.isColimit.fac c 0)).trans (build 0).2

end

/-- Let `i j : K j ⟶ B` be a family of maps, and let `g j : K j ⟶ C` be maps that agree wherever the
images of the `i j` meet. Suppose that every simplex of `B` lies in the image of some `i j`, or its
first vertex does and is sent to an initial vertex of `C`, or its last vertex does and is sent to a
final vertex of `C`. Then there is a map `B ⟶ C` that restricts to all `g j`. -/
theorem exists_extension_of_family {J : Type*} {K : J → SSet.{u}} (i : ∀ j, K j ⟶ B)
    (g : ∀ j, K j ⟶ C)
    (compat : ∀ (j j' : J) (n : ℕ) (x : K j _⦋n⦌) (y : K j' _⦋n⦌),
      (i j).app _ x = (i j').app _ y → (g j).app _ x = (g j').app _ y)
    (h : ∀ (n : ℕ) (x : B _⦋n⦌), (∃ j y, (i j).app _ y = x) ∨
      (∃ j y, (i j).app _ y = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x ∧
        IsInitial C ((g j).app _ y)) ∨
      ∃ j y, (i j).app _ y = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x ∧
        IsFinal C ((g j).app _ y)) :
    ∃ F : B ⟶ C, ∀ j, i j ≫ F = g j := by
  let S : B.Subcomplex :=
    { obj n := { x | ∃ j y, (i j).app n y = x }
      map := by
        rintro n m a _ ⟨j, y, rfl⟩
        exact ⟨j, (K j).map a y, ConcreteCategory.congr_hom ((i j).naturality a) y⟩ }
  have hg (n) (x : (S : SSet.{u}).obj n) (j : J) (y : (K j).obj n) (hy : (i j).app n y = x.1) :
      (g x.2.choose).app n x.2.choose_spec.choose = (g j).app n y := by
    obtain ⟨⟨m⟩⟩ := n
    exact compat _ _ _ _ _ (x.2.choose_spec.choose_spec.trans hy.symm)
  let f : (S : SSet.{u}) ⟶ C :=
    { app n := ↾fun x => (g x.2.choose).app n x.2.choose_spec.choose
      naturality n m a := by
        ext x
        refine (hg m _ x.2.choose ((K _).map a x.2.choose_spec.choose) ?_).trans
          (ConcreteCategory.congr_hom ((g _).naturality a) _)
        exact (ConcreteCategory.congr_hom ((i _).naturality a) _).trans
          (congrArg (B.map a) x.2.choose_spec.choose_spec) }
  obtain ⟨F, hF⟩ := exists_extension_of_subcomplex S f fun n x hx => by
    rcases h n x with h | ⟨j, y, hy, hi⟩ | ⟨j, y, hy, hi⟩
    · exact absurd h hx
    · exact .inl ⟨⟨_, j, y, rfl⟩, hy, (hg (op ⦋0⦌) ⟨_, j, y, rfl⟩ j y rfl).symm ▸ hi⟩
    · exact .inr ⟨⟨_, j, y, rfl⟩, hy, (hg (op ⦋0⦌) ⟨_, j, y, rfl⟩ j y rfl).symm ▸ hi⟩
  refine ⟨F, fun j => ?_⟩
  ext n y
  exact (ConcreteCategory.congr_hom (congr_app hF n) ⟨_, j, y, rfl⟩).trans (hg n _ j y rfl)

end HigherAlgebra.Quasicategories
