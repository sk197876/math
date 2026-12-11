(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.10 (lem:structure), the addition of Option R (user decision of
    10 December 2026, PLAN.md): the set M of 3.10 is countably
    (H^n, n) rectifiable in the sense of Federer 3.2.14(3), p. 251.
    Since N = R^n ∖ ⋃_i F_i, we have A ⊆ ⋃_i (F_i ∩ U(0, ρ)), and
    u = f on U(0, ρ), where f is Lipschitzian on each F_i (Hajłasz (2000),
    Theorem 12, p. 237). Hence M ⊆ u[A] ⊆ ⋃_i f[F_i ∩ U(0, ρ)] is
    contained in a countable union of Lipschitzian images of bounded
    subsets of R^n (Federer 3.2.14(1), p. 251). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws MetricBoundedClosureLaws LipschitzUP LipschitzBasic
  MeasureUP MeasureBasic MeasureAlmostUP HausdorffMeasure RectifiableSetUP
  RectifiableElementary CountablyRectifiableUnions
  EuclideanLipschitzRectifiableImage.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution.
From Kolasinski2026 Require Import HsysStructureSets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section StructureRectifiable.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HN := (@hausdorff_measure R TZ n).

Variables (u : X -> Z) (Du : X -> Hom X Z) (R0 kappa rho : R).
Variables (f : X -> Z) (F : nat -> set T).
Hypothesis hrho : 0 < rho < 1.
Hypothesis hfu : forall x, hsys_ball 0 rho x -> f x = u x.
Hypothesis hFL : forall i, is_metric_lipschitz (F i) (f : T -> TZ).

Local Notation A := (hsys_structure_A u Du R0 kappa rho F).

(** Source for [hsys_ball_bounded]: U(0, ρ) is a bounded subset of R^n,
    contained in the closed unit ball. *)
Lemma hsys_ball_bounded : metric_set_bounded (hsys_ball 0 rho : set T).
Proof.
apply: (metric_bounded_subset _ (covering_closed_ball_bounded (0 : T) ler01)).
move=> x hx; rewrite /metric_closed_ball /= inner_metric_distanceE.
rewrite sub0r inner_normN; move: hx; rewrite /hsys_ball /= subr0 => hx.
by apply: ltW (lt_trans hx _); case/andP: hrho.
Qed.

(** Source for [hsys_structure_image_rectifiable]: Option R: u[A] ⊆
    ⋃_i f[F_i ∩ U(0, ρ)] is countably n rectifiable (Federer 3.2.14(1),
    (2), p. 251). *)
Theorem hsys_structure_image_rectifiable :
  is_countably_m_rectifiable n (u @` A : set TZ).
Proof.
have he : (u @` A : set TZ) `<=`
    \bigcup_i ((f : T -> TZ) @` (F i `&` hsys_ball 0 rho)).
  move=> y [x [[hb _ _ _] [i _ hFi]] <-]; exists i => //.
  by exists x => //; rewrite hfu.
apply: countably_rectifiable_subset he _.
apply: (@countably_rectifiable_countable_union R TZ nat n setT _
  (countableP setT)) => i _.
apply: rectifiable_countably_rectifiable.
apply: euclidean_lipschitz_bounded_image_rectifiable.
  exact: metric_bounded_subset (@subIsetr _ _ _) hsys_ball_bounded.
have [L [hL hLip]] := hFL i; exists L; split=> //.
exact: metric_lipschitz_bound_restrict (@subIsetl _ _ _) hLip.
Qed.

(** Source for [hsys_structure_M_rectifiable]: Option R: every M ⊆ u[A]
    is countably (H^n, n) rectifiable (Federer 3.2.14(3), p. 251). *)
Theorem hsys_structure_M_rectifiable (M : set TZ) :
  M `<=` u @` A -> is_countably_measure_m_rectifiable HN n M.
Proof.
move=> hM; split; first exact: hausdorff_measure_is_measure.
exists M; split.
  exact: countably_rectifiable_subset hM hsys_structure_image_rectifiable.
rewrite /measure_almost_included setDv.
exact: measure_empty (hausdorff_measure_is_measure _ _).
Qed.

End StructureRectifiable.
