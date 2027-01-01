module

public import HigherAlgebra.MarkedSimplicialSet.PatternFibrations
public import HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
-- Reuse the extension criterion and triangle cancellation from the proof of B.1.6.
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting

public section

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u w

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
  {A : Type w} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

/-- The reduction of B.1.5 and B.1.6 for a cell. It suffices to solve the extension problem over
each target with the induced coCartesian marking and limit conditions. Only a small subfamily of
the cones is needed for the small object argument. -/
theorem patternAnodyne_cell_of_extension (hp : IsCategoricalPattern S MS T K p)
    {I : Type u} (r : I → A) {U V : MarkedSSet.{u}} (j : U ⟶ V) (b : V.obj ⟶ S)
    (hb : ∀ e ∈ V.marked, e ≫ b ∈ MS)
    (extend : ∀ {X Y : MarkedOver MS} (F : X ⟶ Y),
      HasCocartesianMarking Y.obj.left.marked {σ | σ ≫ Y.obj.hom.hom ∈ T} (overTarget F).obj →
      (∀ i (q : simplicialLeftCone (K (r i)) ⟶ Y.obj.left.obj),
        (∀ e, e ≫ q ∈ Y.obj.left.marked) → q ≫ Y.obj.hom.hom = p (r i) →
        CocartesianSectionsAreLimits F.hom.left.hom q) →
      ∀ b' : V.obj ⟶ Y.obj.left.obj, (∀ e ∈ V.marked, e ≫ b' ∈ Y.obj.left.marked) →
        b' ≫ Y.obj.hom.hom = b → ∀ a : U.obj ⟶ X.obj.left.obj,
        (∀ e ∈ U.marked, e ≫ a ∈ X.obj.left.marked) → a ≫ F.hom.left.hom = j.hom ≫ b' →
        ∃ l : V.obj ⟶ X.obj.left.obj, j.hom ≫ l = a ∧ l ≫ F.hom.left.hom = b' ∧
          ∀ e ∈ V.marked, e ≫ l ∈ X.obj.left.marked) :
    patternAnodyne MS T p (cell j b hb) := by
  let q : ∀ i, simplicialLeftCone (K (r i)) ⟶ S := fun i ↦ p (r i)
  have hq : IsCategoricalPattern S MS T (K ∘ r) q := ⟨hp.1, hp.2.1, fun i ↦ hp.2.2 (r i)⟩
  have hle : patternAnodyne MS T q ≤ patternAnodyne MS T p := by
    apply weakSaturation_le
    apply le_trans _ patternAnodyneGenerators_le
    rintro _ _ _ (⟨b, ht, h⟩ | ⟨b, ht, h⟩ | ⟨b, h⟩ | ⟨i, h⟩ | ⟨n, b, ht, h⟩ |
      ⟨n, k, hk, hn, b, h⟩ | ⟨n, i, b, he, h⟩)
    · exact .triangle b ht h
    · exact .tetrahedron b ht h
    · exact .edge b h
    · exact .cone (r i) h
    · exact .outerHorn n b ht h
    · exact .innerHorn n k hk hn b h
    · exact .join n (r i) b he h
  apply hle
  rw [patternAnodyne_eq_llp_rlp hp.const_mem]
  intro X Y F hF
  have := hasTerminal_markedOver Y.obj.left.const_mem
  rw [← patternAnodyne_rlp] at hF
  obtain ⟨hm, hl, -⟩ := (isLocal_patternAnodyne_iff_hasCocartesianMarking
    (hq.induced Y.obj) (overTarget F)).1 ((patternAnodyne_rlp_iff_overTarget F).1 hF)
  refine (hasLiftingProperty_cell_iff_overTarget F j b hb).2 fun b' hb' he ↦
    (hasLiftingProperty_cell_iff j b' hb').2 ?_
  exact extend F hm (fun i t ht ht' ↦ hl ⟨i, t, ht, ht'⟩) b' hb' he

/-- Higher Algebra B.1.11. Over a distinguished triangle with all edges in the pattern,
marking the remaining edge 12 after 01 and 02 is pattern-anodyne. -/
theorem patternAnodyne_markSubcomplexToSharp_horn_two_zero
    (hp : IsCategoricalPattern S MS T K p) (b : Δ[2] ⟶ S) (ht : b ∈ T)
    (hb : ∀ e, e ≫ b ∈ MS) :
    patternAnodyne MS T p (cell (markSubcomplexToSharp Λ[2, 0]) b (fun e _ ↦ hb e)) := by
  refine patternAnodyne_cell_of_extension hp (I := PEmpty.{u+1}) PEmpty.elim _ _ _ ?_
  intro X Y F hm _ t htm htb a ha hat
  change a ≫ F.hom.left.hom = 𝟙 _ ≫ t at hat
  rw [Category.id_comp] at hat
  refine ⟨a, Category.id_comp _, hat, fun e _ ↦ marked_of_sides a ?_ e⟩
  have side (i : Fin 3) (hi : i ≠ 0) : stdSimplex.δ i ≫ a ∈ X.obj.left.marked :=
    ha _ (.inl ⟨horn.ι 0 i hi, horn.ι_ι 0 i hi⟩)
  have first := side 2 (by decide)
  have long := side 1 (by decide)
  have ht' : (a ≫ F.hom.left.hom) ≫ Y.obj.hom.hom ∈ T := by rwa [hat, htb]
  have he' (e : Δ[1] ⟶ Δ[2]) : e ≫ a ≫ F.hom.left.hom ∈ Y.obj.left.marked := by
    rw [hat]
    exact htm e trivial
  intro i
  fin_cases i
  · exact (marked_last_iff_long hm a ht' he' first).2 long
  · exact long
  · exact first

end HigherAlgebra.MarkedOver
