module

public import HigherAlgebra.Operad.PreoperadSmash
public import HigherAlgebra.Operad.InertLimit
public import HigherAlgebra.Operad.InertCones
public import HigherAlgebra.FinitePointed.Smash
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.RelativeLimit

/-!
# Smash preserves the operadic decomposition diagrams

The product pattern of HA B.1.8 allows a decomposition in either factor
while the other remains fixed at a vertex. Smash sends the marked edges
and the specified cones of this pattern to those of the operadic pattern
in the proof of HA 2.1.4.6. The remaining compatibility condition in
HA B.2.8 is automatic because every 2-simplex is distinguished on both
bases.

We allow arbitrary discrete families of inert legs whose ordinary outputs
partition the source. These include the binary spans of the proof and
the canonical family of one-output projections. The empty family at arity
zero requires specifying the cone point explicitly. For naturally marked
∞-operads, these cones satisfy both the relative limit and lifting tests.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed (IsInert smashPair)
open HigherToposTheory (nerveEdge nerveProdComparison simplicialLeftCone simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.SmashPattern

/-- The ordinary elements of a finite pointed set. -/
abbrev ordinary (N : FinitePointed.{u}) := ULift.{u} (Fin N.arity)

/-- The two projections of a binary decomposition are the case `J = ULift (Fin 2)`. -/
def Decomposition {J : Type u} {M : FinitePointed.{u}} {N : J → FinitePointed.{u}}
    (f : ∀ i, M ⟶ N i) : Prop :=
  (∀ i, IsInert (f i)) ∧ ∃ α : (Σ i, ordinary (N i)) ≃ ordinary M,
    ∀ s, (f s.1).toFun (some (α s)) = some s.2

variable (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))

/-- The arrow rule from HA 2.2.5.1, allowing transport along the arity equalities. -/
def Action : Prop :=
  ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
    (i : ordinary M) (j : ordinary N),
    let k := eqToHom (h M N).symm ≫ F.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom (h M' N')
    k.toFun (some (smashPair (i, j))) =
      ((f.toFun (some i)).bind fun a ↦ (g.toFun (some j)).map fun b ↦ smashPair (a, b))

variable {F h}

private def grid (h : ∀ M N, F.obj (M, N) = FinitePointed.obj (M.arity * N.arity))
    (M N : FinitePointed.{u}) : ordinary M × ordinary N ≃ ordinary (F.obj (M, N)) :=
  smashPair.trans (Equiv.cast (congrArg ordinary (h M N).symm))

private theorem cast_index {A B : FinitePointed.{u}} (e : A = B) (x : ordinary A) :
    (eqToHom e).toFun (some x) = some (Equiv.cast (congrArg ordinary e) x) := by
  cases e
  rfl

private theorem map_grid (ha : Action F h)
    {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N')
    {i : ordinary M} {j : ordinary N} {i' : ordinary M'} {j' : ordinary N'}
    (hi : f.toFun (some i) = some i') (hj : g.toFun (some j) = some j') :
    (F.map (CategoryTheory.Prod.mkHom f g)).toFun (some (grid h M N (i, j))) =
      some (grid h M' N' (i', j')) := by
  have e := ha f g i j
  dsimp only at e
  rw [hi, hj, Option.bind_some, Option.map_some] at e
  have z := congrArg (eqToHom (h M' N').symm).toFun e
  let k := F.map (CategoryTheory.Prod.mkHom f g)
  change ((eqToHom (h M N).symm ≫ k ≫ eqToHom (h M' N')) ≫ eqToHom (h M' N').symm).toFun
    (some (smashPair (i, j))) = _ at z
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at z
  change k.toFun ((eqToHom (h M N).symm).toFun (some (smashPair (i, j)))) = _ at z
  rw [cast_index, cast_index] at z
  exact z

variable {J : Type u} {M : FinitePointed.{u}} {N : J → FinitePointed.{u}} {f : ∀ i, M ⟶ N i}

/-- Smash a decomposition with a fixed pointed set on the right. -/
theorem Decomposition.right (hf : Decomposition f) (ha : Action F h) (T : FinitePointed.{u}) :
    Decomposition (N := fun i ↦ F.obj (N i, T))
      (fun i ↦ F.map (CategoryTheory.Prod.mkHom (f i) (𝟙 T))) := by
  obtain ⟨hi, α, hα⟩ := hf
  refine ⟨fun i ↦ isInert_map_of_smash F h ha _ _ (hi i)
    (FinitePointed.isInert_of_isIso _), ?_⟩
  let e := Equiv.sigmaCongrRight (fun i ↦ (grid h (N i) T).symm)
  let w := (Equiv.sigmaProdDistrib (fun i ↦ ordinary (N i)) (ordinary T)).symm
  refine ⟨e.trans (w.trans ((α.prodCongr (Equiv.refl _)).trans (grid h M T))), ?_⟩
  rintro ⟨i, j⟩
  obtain ⟨⟨k, t⟩, rfl⟩ := (grid h (N i) T).surjective j
  change (F.map (CategoryTheory.Prod.mkHom (f i) (𝟙 T))).toFun
    (some (grid h M T (α ⟨i, ((grid h (N i) T).symm (grid h (N i) T (k, t))).1⟩,
      ((grid h (N i) T).symm (grid h (N i) T (k, t))).2))) = some (grid h (N i) T (k, t))
  rw [Equiv.symm_apply_apply]
  exact map_grid ha (f i) (𝟙 T) (hα ⟨i, k⟩) (i' := k) (j := t) rfl

/-- Smash a decomposition with a fixed pointed set on the left. -/
theorem Decomposition.left (hf : Decomposition f) (ha : Action F h) (T : FinitePointed.{u}) :
    Decomposition (N := fun i ↦ F.obj (T, N i))
      (fun i ↦ F.map (CategoryTheory.Prod.mkHom (𝟙 T) (f i))) := by
  obtain ⟨hi, α, hα⟩ := hf
  refine ⟨fun i ↦ isInert_map_of_smash F h ha _ _
    (FinitePointed.isInert_of_isIso _) (hi i), ?_⟩
  let swap (A : FinitePointed.{u}) := (Equiv.prodComm (ordinary A) (ordinary T)).trans (grid h T A)
  let e := Equiv.sigmaCongrRight (fun i ↦ (swap (N i)).symm)
  let w := (Equiv.sigmaProdDistrib (fun i ↦ ordinary (N i)) (ordinary T)).symm
  refine ⟨e.trans (w.trans ((α.prodCongr (Equiv.refl _)).trans (swap M))), ?_⟩
  rintro ⟨i, j⟩
  obtain ⟨⟨k, t⟩, rfl⟩ := (swap (N i)).surjective j
  change (F.map (CategoryTheory.Prod.mkHom (𝟙 T) (f i))).toFun
    (some (swap M (α ⟨i, ((swap (N i)).symm (swap (N i) (k, t))).1⟩,
      ((swap (N i)).symm (swap (N i) (k, t))).2))) = some (swap (N i) (k, t))
  rw [Equiv.symm_apply_apply]
  exact map_grid ha (𝟙 T) (f i) (i := t) (i' := t) rfl (hα ⟨i, k⟩)

/-- The map on nerves induced by the binary operation. -/
noncomputable abbrev baseMap (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u}) :
    FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveProdComparison _ _ ≫ nerveMap F

private theorem base_edge (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    {A B C D : FinitePointed.{u}} (a : A ⟶ B) (b : C ⟶ D) :
    lift (nerveEdge a) (nerveEdge b) ≫ baseMap F =
      nerveEdge (F.map (CategoryTheory.Prod.mkHom a b)) := by
  rw [baseMap, ← Category.assoc, ← nerveEdge_comp_nerveMap]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, HigherToposTheory.nerveProdComparison_app]
  exact ComposableArrows.ext₁ rfl rfl (by
    change CategoryTheory.Prod.mkHom a b = 𝟙 _ ≫ CategoryTheory.Prod.mkHom a b ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

private theorem base_point (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (A B : FinitePointed.{u}) :
    lift (SSet.const (ComposableArrows.mk₀ A)) (SSet.const (ComposableArrows.mk₀ B)) ≫
      baseMap F = (SSet.const (ComposableArrows.mk₀ (F.obj (A, B))) :
        (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) := by
  apply SSet.yonedaEquiv.injective
  rw [baseMap, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
    HigherToposTheory.nerveProdComparison_app]
  exact ComposableArrows.ext₀ rfl

/-- A cone over the discrete indexing set of a decomposition. -/
noncomputable abbrev shape (J : Type u) := simplicialLeftCone (nerve (Discrete J))

/-- A specified cone of the operadic pattern, retaining both the point and the actual legs.
In arity zero there may be no leg from which to recover its point. -/
def SpecifiedCone (c : shape J ⟶ FinitePointed.nerve.{u}) : Prop :=
  ∃ (M : FinitePointed.{u}) (N : J → FinitePointed.{u}) (f : ∀ i, M ⟶ N i),
    Decomposition f ∧ simplicialLeftConePoint.app _ ≫ c = SSet.const (ComposableArrows.mk₀ M) ∧
    ∀ i, discreteConeLeg i ≫ c = nerveEdge (f i)

/-- The canonical cone of projections, including the empty cone at arity zero. -/
theorem specifiedCone_inertCone (N : FinitePointed.{u}) : SpecifiedCone (inertCone N) :=
  ⟨N, fun _ ↦ FinitePointed.obj 1, FinitePointed.ρ N,
    ⟨FinitePointed.isInert_ρ N,
      ⟨{ toFun := fun x ↦ x.1
         invFun := fun i ↦ ⟨i, ⟨0⟩⟩
         left_inv := by
           rintro ⟨i, j⟩
           have : (⟨0⟩ : ULift.{u} (Fin 1)) = j := Subsingleton.elim _ _
           exact congrArg (Sigma.mk i) this
         right_inv := fun _ ↦ rfl }, by
        rintro ⟨i, j⟩
        have : j = (⟨0⟩ : ULift.{u} (Fin 1)) := Subsingleton.elim _ _
        subst j
        exact ite_eq_left rfl⟩⟩, point_inertCone N, leg_inertCone N⟩

/-- The two kinds of diagrams in the product pattern of B.1.8. -/
def ProductCone (d : shape J ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) : Prop :=
  ∃ (c : shape J ⟶ FinitePointed.nerve.{u}) (s : FinitePointed.nerve.{u} _⦋0⦌),
    SpecifiedCone c ∧ (d = lift c (SSet.const s) ∨ d = lift (SSet.const s) c)

/-- The product pattern's chosen cones map to chosen cones, without changing the index. -/
theorem ProductCone.map {d : shape J ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}}
    (hd : ProductCone d) (ha : Action F h) : SpecifiedCone (d ≫ baseMap F) := by
  obtain ⟨c, s, ⟨M, N, g, hg, h₀, h₁⟩, w⟩ := hd
  let T := s.obj 0
  have hs : s = ComposableArrows.mk₀ T := ComposableArrows.ext₀ rfl
  have hid : (SSet.const s : (Δ[1] : SSet.{u}) ⟶ _) = nerveEdge (𝟙 T) := by
    rw [hs]
    exact SSet.yonedaEquiv.symm_apply_eq.2 (nerve.σ₀_mk₀_eq T).symm |>.symm
  rcases w with rfl | rfl
  · refine ⟨_, _, _, hg.right ha T, ?_, fun i ↦ ?_⟩
    · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, h₀, SSet.comp_const, hs,
        base_point]
    · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, h₁, SSet.comp_const, hid,
        base_edge]
  · refine ⟨_, _, _, hg.left ha T, ?_, fun i ↦ ?_⟩
    · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, h₀, SSet.comp_const, hs,
        base_point]
    · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, h₁, SSet.comp_const, hid,
        base_edge]

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-- Group the one-output components of the given targets by the bijection of a decomposition.
The Segal mapping equivalences recover a single inert leg to each target. -/
theorem Decomposition.lift (hf : Decomposition f) (hp : IsInfinityOperad p)
    (z : J → X _⦋0⦌) (hz : ∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (N i)) :
    ∃ (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)),
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M ∧ ∀ i, IsCocartesianLift p (e i) (f i) := by
  obtain ⟨hi, α, hα⟩ := hf
  choose y b hy hb using fun i ↦ hp.1.exists_isDirectSum (hz i)
  let t := fun j : Σ i, ordinary (N i) ↦ y j.1 j.2
  obtain ⟨x, d, hx, hd⟩ := hp.2.2 M (fun k ↦ t (α.symm k))
    (fun k ↦ hy (α.symm k).1 (α.symm k).2)
  have each (i : J) (j : ordinary (N i)) :
      ∃ a : Edge x (y i j), IsCocartesianLift p a (f i ≫ FinitePointed.ρ (N i) j) := by
    rw [comp_ρ_eq (hi i) (hα ⟨i, j⟩)]
    have key (k : ordinary M) (s : Σ i, ordinary (N i)) (hs : α.symm k = s) :
        ∃ a : Edge x (t s), IsCocartesianLift p a (FinitePointed.ρ M k) := by
      subst s
      exact ⟨_, hd k⟩
    exact key _ ⟨i, j⟩ (α.symm_apply_apply _)
  have leg (i : J) : ∃ e : Edge x (z i), IsCocartesianLift p e (f i) := by
    choose a ha using each i
    have H := hp.2.1 M (N i) (f i) x (z i) hx (hz i) (y i) (b i) (hb i).2
    obtain ⟨e, he, he'⟩ := H.exists_edge a (fun j ↦ (ha j).1)
    exact ⟨e, he, (isCocartesianEdge_iff_forall_ρ hp.1 hp.2.1 (hi i) he (hb i).2
      (fun j ↦ (he' j).some)).2 fun j ↦ (ha j).2⟩
  choose e he using leg
  exact ⟨x, e, hx, he⟩

open MarkedOver
open HigherToposTheory (simplicialLeftConeDiagram)

/-- For every naturally marked ∞-operad, arbitrary decompositions satisfy both of the
marked-cone tests, including existence of lifts with a prescribed discrete diagram. -/
theorem SpecifiedCone.tests {γ : shape J ⟶ FinitePointed.nerve.{u}} (hγ : SpecifiedCone γ)
    {Z : MarkedOver inertEdges.{u}} (hz : IsMarkedOperad Z) :
    HasMarkedLimits γ ((isTerminalBase const_mem_inertEdges).from Z) ∧
      LiftsMarkedCones γ ((isTerminalBase const_mem_inertEdges).from Z) := by
  obtain ⟨M, N, g, dg, h₀, h₁⟩ := hγ
  obtain ⟨hX, hp, hm⟩ := hz
  let p := Z.obj.hom.hom
  have hb : ((isTerminalBase const_mem_inertEdges).from Z).hom.left.hom = p := hom_base _ _
  unfold HasMarkedLimits LiftsMarkedCones
  rw [hb]
  constructor
  · intro c h
    obtain ⟨α, hα⟩ := dg.2
    let x := SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c)
    have hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
      dsimp only [x, p]
      rw [← SSet.yonedaEquiv_comp, Category.assoc, h.1, h₀]
      exact SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _
    refine isRelativeLimitDiagram_of_isInertEdge (g := g) hp.1 hp.2.1 α hα hx ?_
      (fun i ↦ hm.le (h.2 i)) fun i ↦ ?_
    · exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero x)
    · rw [Category.assoc, h.1, h₁]
  · intro z c' hc' hz'
    obtain rfl : c' = γ := (Category.comp_id _).symm.trans hc'.1
    let v (i : J) := SSet.yonedaEquiv (discreteVertex i ≫ z)
    have hv (i : J) : p.app (op ⦋0⦌) (v i) = ComposableArrows.mk₀ (N i) := by
      have w : (discreteVertex i ≫ z) ≫ p = SSet.const (ComposableArrows.mk₀ (N i)) := by
        erw [Category.assoc, hz', ← Category.assoc, ← δ_zero_discreteConeLeg,
          Category.assoc, h₁]
        exact δ_zero_nerveEdge _
      exact ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv w)).trans
        (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _)
    obtain ⟨x, e, hx, he⟩ := dg.lift hp v hv
    obtain ⟨c, hpt, hle⟩ := (existsUnique_discreteCone x
      (fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
      (fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))).exists
    have w : c ≫ p = c' := by
      refine (existsUnique_discreteCone (ComposableArrows.mk₀ M) (fun i ↦ nerveEdge (g i))
        (fun i ↦ δ_one_nerveEdge (g i))).unique ⟨?_, ?_⟩ ⟨h₀, h₁⟩
      · rw [← Category.assoc, hpt, SSet.const_comp, hx]
      · intro i
        rw [← Category.assoc, hle]
        exact (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1
    refine ⟨c, ⟨w, fun i ↦ hm.ge ?_⟩, ?_, w⟩
    · rw [hle]
      exact ⟨⟨_, _, _, (symm_edge_comp_eq_nerveEdge_iff _ _).2 (he i).1, dg.1 i⟩, (he i).2⟩
    · refine Limits.Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex _).some _ _
        (fun i ↦ ?_)
      change discreteVertex i ≫ simplicialLeftConeDiagram.app _ ≫ c = discreteVertex i ≫ z
      erw [← Category.assoc, ← δ_zero_discreteConeLeg, Category.assoc, hle,
        (e i).δ_zero_yonedaEquiv_symm]
      exact SSet.yonedaEquiv.symm_apply_apply _

/-- The marked edges of the product pattern of B.1.8. -/
def productEdges : Set ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) :=
  {e | e ≫ fst _ _ ∈ inertEdges ∧ e ≫ snd _ _ ∈ inertEdges}

/-- Constant edges are marked in both factors. -/
theorem productEdges_const (s : (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}) _⦋0⦌) :
    SSet.const s ∈ productEdges.{u} :=
  ⟨by rw [SSet.const_comp]; exact const_mem_inertEdges _,
    by rw [SSet.const_comp]; exact const_mem_inertEdges _⟩

/-- Smash sends the marked edges of the product pattern to inert edges. -/
theorem productEdges_map (ha : Action F h) :
    ∀ e ∈ productEdges.{u}, e ≫ baseMap F ∈ inertEdges := by
  rintro e ⟨⟨A, B, a, ha', hi⟩, ⟨C, D, b, hb', hj⟩⟩
  refine ⟨_, _, _, ?_, isInert_map_of_smash F h ha _ _ hi hj⟩
  have eq : e = lift (nerveEdge a) (nerveEdge b) := by
    apply CartesianMonoidalCategory.hom_ext
    · rwa [CartesianMonoidalCategory.lift_fst]
    · rwa [CartesianMonoidalCategory.lift_snd]
  rw [eq, base_edge]

end HigherAlgebra.Operad.SmashPattern
