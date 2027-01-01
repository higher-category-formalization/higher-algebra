module

public import HASpec.Ch05.S01.S01.I004
import HigherAlgebra.Topology.RectilinearEmbeddings
import HigherAlgebra.Topology.ConfigurationConnectivity
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.Sigma

open CategoryTheory HigherAlgebra HigherAlgebra.Topology HigherToposTheory
open scoped ContinuousMap Topology

universe u v w

namespace HABook

private def rectilinearReindex {k : ℕ} {S T : Type u} (e : T ≃ S) :
    RectilinearEmbedding k S ≃ₜ RectilinearEmbedding k T := by
  refine (Homeomorph.piCongrLeft (Y := fun _ : S ↦ Fin k → ℝ × ℝ) e).symm.subtype
    (fun c ↦ and_congr ?_ ?_)
  · change (∀ s i, _) ↔ ∀ t i, 0 < (c (e t) i).1 ∧
      -1 ≤ (c (e t) i).2 - (c (e t) i).1 ∧ (c (e t) i).2 + (c (e t) i).1 ≤ 1
    exact ⟨fun h t ↦ h (e t), fun h s ↦ by simpa using h (e.symm s)⟩
  · let d := (Equiv.refl (OpenCube k)).prodCongr e
    let f (q : OpenCube k × S) (i : Fin k) :=
      (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2
    change Function.Injective f ↔ Function.Injective (f ∘ d)
    refine ⟨fun h ↦ h.comp d.injective, fun h a b hab ↦ ?_⟩
    have he : (f ∘ d) (d.symm a) = (f ∘ d) (d.symm b) := by simpa [Function.comp] using hab
    exact d.symm.injective (h he)

/-- For the empty covering family, the equivalence of HA 5.1.1.3 evaluates each rectilinear
embedding at the origin of its input cube. -/
private theorem rectilinearEvaluation (k : ℕ) (S : Type u) [Finite S] :
    ∃ e : RectilinearEmbedding k S ≃ₕ ConfigurationSpace S (OpenCube k),
      ∀ f s, (e f).1 s = rectilinearEval f (openCubeOrigin k) s := by
  let p : (ULift.{u} Empty) → OpenCube k := isEmptyElim
  have huniv : rectilinearCoveringSet (I := S) p = Set.univ := by
    ext f
    exact ⟨fun _ ↦ Set.mem_univ f, fun _ ↦ fun j ↦ isEmptyElim j⟩
  let covering : RectilinearEmbedding k S ≃ₜ rectilinearCoveringSet (I := S) p :=
    (rectilinearReindex (Equiv.sumEmpty S (ULift.{u} Empty))).trans
      ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr huniv.symm))
  let forget : { x : OpenCube k // x ∉ Set.range p } ≃ₜ OpenCube k :=
    (Homeomorph.setCongr (s := (Set.range p)ᶜ) (by
      ext x
      exact ⟨fun _ ↦ Set.mem_univ x, fun _ ⟨a, _⟩ ↦ isEmptyElim a⟩)).trans
      (Homeomorph.Set.univ _)
  let config : ConfigurationSpace S { x : OpenCube k // x ∉ Set.range p } ≃ₜ
      ConfigurationSpace S (OpenCube k) :=
    (Homeomorph.piCongrRight (fun _ : S ↦ forget)).subtype fun _ ↦
      ⟨fun h ↦ forget.injective.comp h, fun h i j hij ↦ h (congrArg forget hij)⟩
  obtain ⟨e, he⟩ := rectilinearOriginEval_homotopyEquiv (I := S) p (fun a ↦ isEmptyElim a)
  refine ⟨covering.toHomotopyEquiv.trans (e.trans config.toHomotopyEquiv), fun f s ↦ ?_⟩
  change (config (e.toFun (covering f))).1 s = _
  rw [he]
  rfl

open scoped unitInterval

-- A loop in a coproduct stays in the summand of its basepoint. For a
-- product, homotopies relative to the boundary assemble coordinatewise.
private theorem joined_of_mk_eq {X : Type u} [TopologicalSpace X] {x y : X}
    (h : ZerothHomotopy.mk x = ZerothHomotopy.mk y) : Joined x y :=
  Quotient.exact h

private theorem subsingleton_piHomotopyGroup {A : Type v} {F : A → Type u}
    [∀ a, TopologicalSpace (F a)] {x : ∀ a, F a} {j : ℕ}
    (h : ∀ a, Subsingleton (π_ (j + 1) (F a) (x a))) :
    Subsingleton (π_ (j + 1) (∀ a, F a) x) := by
  classical
  refine ⟨fun p q ↦ ?_⟩
  refine Quotient.inductionOn₂ p q fun p q ↦ Quotient.sound ?_
  let proj (a : A) : C((∀ i, F i), F a) := ⟨fun y ↦ y a, continuous_apply a⟩
  have paths (a : A) : GenLoop.Homotopic (postcomposeGenLoop (proj a) p)
      (postcomposeGenLoop (proj a) q) := Quotient.exact ((h a).elim _ _)
  let H (a : A) := (paths a).some
  change GenLoop.Homotopic p q
  refine ⟨{ toHomotopy := ContinuousMap.Homotopy.pi (fun a ↦ (H a).1)
            prop' := fun t s hs ↦ ?_ }⟩
  exact funext fun a ↦ (H a).prop t s hs

private theorem subsingleton_discreteHomotopyGroup {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (d : D) (j : ℕ) : Subsingleton (π_ (j + 1) D d) := by
  refine ⟨fun q r ↦ Quotient.inductionOn₂ q r ?_⟩
  intro (p : GenLoop (Fin (j + 1)) D d) (q : GenLoop (Fin (j + 1)) D d)
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  let z : Fin (j + 1) → I := fun _ ↦ 0
  have hz : z ∈ Cube.boundary (Fin (j + 1)) := ⟨0, Or.inl rfl⟩
  exact ((p.1.continuous.isConst_of_preconnectedSpace t z).trans (GenLoop.boundary p z hz)).trans
    (((q.1.continuous.isConst_of_preconnectedSpace t z).trans (GenLoop.boundary q z hz)).symm)

private theorem subsingleton_sigmaHomotopyGroup {D : Type v} {F : D → Type u}
    [∀ d, TopologicalSpace (F d)] (d : D) (x : F d) (j : ℕ)
    (h : Subsingleton (π_ (j + 1) (F d) x)) :
    Subsingleton (π_ (j + 1) (Σ a, F a) (⟨d, x⟩ : Σ a, F a)) := by
  let incl : C(F d, (Σ a, F a)) := ContinuousMap.sigmaMk d
  have hsurj : Function.Surjective (homotopyGroupMap incl x j) := by
    intro q
    refine Quotient.inductionOn q fun (q : GenLoop (Fin (j + 1)) (Σ a, F a) (incl x)) ↦ ?_
    obtain ⟨a, g, hg⟩ := q.1.exists_lift_sigma
    let z : Fin (j + 1) → I := fun _ ↦ 0
    have hz : z ∈ Cube.boundary (Fin (j + 1)) := ⟨0, Or.inl rfl⟩
    have hq (t : Fin (j + 1) → I) : q t = ⟨a, g t⟩ :=
      DFunLike.congr_fun hg t
    have ha : a = d := congrArg Sigma.fst ((hq z).symm.trans (GenLoop.boundary q z hz))
    subst a
    have hg_boundary (t : Fin (j + 1) → I) (ht : t ∈ Cube.boundary (Fin (j + 1))) :
        g t = x := eq_of_heq (Sigma.mk.inj_iff.mp ((hq t).symm.trans (GenLoop.boundary q t ht))).2
    exact ⟨⟦⟨g, hg_boundary⟩⟧, congrArg Quotient.mk'' (GenLoop.ext _ _ fun t ↦ (hq t).symm)⟩
  exact hsurj.subsingleton

private def sigmaProjection (D : Type u) (F : D → Type u) [∀ d, TopologicalSpace (F d)] :
    C((Σ d, F d), TopCat.discrete.obj D) :=
  ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩

private def mapConnective (d : ℤ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  if d < 0 then True
  else if d = 0 then Function.Surjective (zerothHomotopyMap f)
  else
    Function.Bijective (zerothHomotopyMap f) ∧
    (∀ (x : X) (j : ℕ), (j : ℤ) + 1 < d → Function.Bijective (homotopyGroupMap f x j)) ∧
    (∀ (x : X) (j : ℕ), (j : ℤ) + 1 = d → Function.Surjective (homotopyGroupMap f x j))

private theorem mapConnective_sigmaProjection (n : ℤ) {D : Type u} (F : D → Type u)
    [∀ d, TopologicalSpace (F d)]
    (h₀ : 0 ≤ n → ∀ d, Nonempty (F d))
    (hp : 0 < n → ∀ d (x y : F d), Joined x y)
    (hh : ∀ j : ℕ, (j : ℤ) + 1 < n → ∀ d (x : F d),
      Subsingleton (π_ (j + 1) (F d) x)) :
    mapConnective n (sigmaProjection D F) := by
  classical
  by_cases hn : n < 0
  · simp [mapConnective, hn]
  have hs : Function.Surjective (zerothHomotopyMap (sigmaProjection D F)) := by
    intro q
    obtain ⟨d, rfl⟩ := ZerothHomotopy.mk_surjective q
    obtain ⟨x⟩ := h₀ (le_of_not_gt hn) d
    exact ⟨.mk ⟨d, x⟩, rfl⟩
  simp only [mapConnective, hn, ite_false]
  split_ifs with hzero
  · exact hs
  refine ⟨⟨?_, hs⟩, ?_, ?_⟩
  · intro p q hpq
    obtain ⟨⟨d, x⟩, rfl⟩ := ZerothHomotopy.mk_surjective p
    obtain ⟨⟨e, y⟩, rfl⟩ := ZerothHomotopy.mk_surjective q
    have hd : Joined (X := TopCat.discrete.obj D) d e := joined_of_mk_eq hpq
    obtain ⟨p⟩ := hd
    have hde : d = e := p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace (0 : I) 1).trans p.target)
    subst e
    exact Quotient.sound ((hp (by omega) d x y).map
      (ContinuousMap.sigmaMk d).continuous)
  · rintro ⟨d, x⟩ j hj
    let := subsingleton_sigmaHomotopyGroup d x j (hh j hj d x)
    let := subsingleton_discreteHomotopyGroup (sigmaProjection D F ⟨d, x⟩) j
    exact Function.bijective_of_subsingleton' _
  · intro x j _
    let := subsingleton_discreteHomotopyGroup (sigmaProjection D F x) j
    exact Function.surjective_to_subsingleton _

/-- The positive connectivity obligations that remain for open-cube configurations with at
least two labels. In dimension one the projection only needs surjectivity on components. -/
private def configurationConnectivity : Prop :=
  ∀ (k : ℕ) (S : Type u) [Finite S] [Nontrivial S],
    (1 < k → ∀ x y : ConfigurationSpace S (OpenCube k), Joined x y) ∧
    (∀ (j : ℕ), j + 2 < k → ∀ x : ConfigurationSpace S (OpenCube k),
      Subsingleton (π_ (j + 1) (ConfigurationSpace S (OpenCube k)) x))

private theorem weakEquivalence_of_homotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    IsWeakHomotopyEquivalence e.toFun :=
  isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun
    e.left_inv.some e.right_inv.some

private theorem contractible_openCube (k : ℕ) : ContractibleSpace (OpenCube k) := by
  let : ContractibleSpace (Set.Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (Set.Ioo (-1 : ℝ) 1)
  exact (ContinuousMap.HomotopyEquiv.piCongrRight (fun _ : Fin k ↦ e)).contractibleSpace

private theorem contractible_configuration_of_subsingleton (k : ℕ) (S : Type u)
    [Subsingleton S] : ContractibleSpace (ConfigurationSpace S (OpenCube k)) := by
  classical
  by_cases hS : Nonempty S
  · let : Unique S := ⟨⟨hS.some⟩, fun s ↦ Subsingleton.elim s _⟩
    let := contractible_openCube k
    exact (evalUniqueHomeomorph S (OpenCube k)).contractibleSpace
  · let : IsEmpty S := not_nonempty_iff.mp hS
    exact (isEmptyHomeomorph S (OpenCube k)).contractibleSpace

private theorem configurationConnectivity_all (h : configurationConnectivity.{u}) (k : ℕ)
    (S : Type u) [Finite S] :
    (1 < k → ∀ x y : ConfigurationSpace S (OpenCube k), Joined x y) ∧
    (∀ (j : ℕ), j + 2 < k → ∀ x : ConfigurationSpace S (OpenCube k),
      Subsingleton (π_ (j + 1) (ConfigurationSpace S (OpenCube k)) x)) := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · let := hS
    let := contractible_configuration_of_subsingleton k S
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (ConfigurationSpace S (OpenCube k))
    refine ⟨fun _ x y ↦ ⟨PathConnectedSpace.somePath x y⟩, fun j _ x ↦ ?_⟩
    exact ((weakEquivalence_of_homotopyEquiv e).groupIso x j).toEquiv.subsingleton_congr.mpr
      (subsingleton_discreteHomotopyGroup (e x) j)
  · let := hS
    exact h k S

private theorem nonempty_configuration (k : ℕ) (hk : 0 < k) (S : Type u) [Finite S] :
    Nonempty (ConfigurationSpace S (OpenCube k)) := by
  let : Infinite (Set.Ioo (-1 : ℝ) 1) := (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).to_subtype
  have : Infinite (OpenCube k) :=
    Infinite.of_injective (fun t : Set.Ioo (-1 : ℝ) 1 ↦ fun _ : Fin k ↦ t)
      (fun _ _ h ↦ congrFun h ⟨0, hk⟩)
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let f : S ↪ OpenCube k := e.toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding (OpenCube k)))
  exact ⟨⟨f, f.injective⟩⟩

private abbrev InputFiber {M N : FinitePointed.{u}} (α : M ⟶ N)
    (j : ULift.{u} (Fin N.arity)) :=
  { i : ULift.{u} (Fin M.arity) // α.toFun (some i) = some j }

/-- The projection in HA 5.1.1.4 follows from connectivity of the open-cube configurations
with at least two labels. The dimensions (k = 0) and (k = 1) require no path or
higher homotopy vanishing. -/
private theorem littleCubesMapConnective_of_configurationConnectivity
    (h : configurationConnectivity.{u}) : HASpec.littleCubesMapConnective.{u} := by
  intro k m n
  let F (α : FinitePointed.obj.{u} m ⟶ FinitePointed.obj.{u} n) :=
    ∀ j : ULift.{u} (Fin n), RectilinearEmbedding k (InputFiber α j)
  change mapConnective ((k : ℤ) - 1) (sigmaProjection _ F)
  have he (α : FinitePointed.obj.{u} m ⟶ FinitePointed.obj.{u} n) (j : ULift.{u} (Fin n)) :
      Nonempty (RectilinearEmbedding k (InputFiber α j) ≃ₕ
        ConfigurationSpace (InputFiber α j) (OpenCube k)) := by
    obtain ⟨e, _⟩ := rectilinearEvaluation k (InputFiber α j)
    exact ⟨e⟩
  refine mapConnective_sigmaProjection _ F (fun hk α ↦ ?_) (fun hk α x y ↦ ?_)
    (fun j hj α x ↦ ?_)
  · have hk' : 0 < k := by omega
    exact ⟨fun i ↦ (he α i).some.invFun (nonempty_configuration k hk' (InputFiber α i)).some⟩
  · apply Joined.pi
    intro i
    let e := (he α i).some
    have hxy := (configurationConnectivity_all h k (InputFiber α i)).1
      (by omega) (e (x i)) (e (y i))
    exact joined_of_mk_eq ((weakEquivalence_of_homotopyEquiv e).1.injective
      (Quotient.sound hxy))
  · apply subsingleton_piHomotopyGroup
    intro i
    let e := (he α i).some
    exact ((weakEquivalence_of_homotopyEquiv e).groupIso (x i) j).toEquiv.subsingleton_congr.mpr
      ((configurationConnectivity_all h k (InputFiber α i)).2 j (by omega) (e (x i)))

/-- Higher Algebra 5.1.1.4. The little-cubes mapping space projects to
the discrete space of pointed maps by a (k − 1)-connective map. -/
public theorem littleCubesMapConnective : HASpec.littleCubesMapConnective.{u} :=
  littleCubesMapConnective_of_configurationConnectivity
    (fun k S _ _ ↦ openCube_configurationConnectivity k S)

end HABook
