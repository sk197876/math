(** Kolasiński, Lemma 9.18, equation (decay:first-variation).
    The lifted test has support in the open region of stationarity.
    The normal and base cutoff radii bound the full support before
    restriction to the support of the varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerMetric InnerNorm InnerNormInequalities Hom OrthogonalMaps CoveringFamilyUP MetricClosedBalls.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation AllardFirstVariationFunctional.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetLocalStationarity.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (s r : R) (V : set (grassmann_bundle R n k) -> \bar R).
Variables (Z : E n -> E n) (DZ : E n -> Hom (E n) (E n)).
Local Notation B r := (@metric_open_ball R (X n) (0:X n) r).
Local Notation K := (@metric_closed_ball R (X n) (0:X n) (320*s)).

Theorem mk2_9_18_vertical_test_local_stationarity :
  mk2_8_2_projections T p q -> 320*s < r -> is_varifold V -> is_stationary_in V (B r) ->
  is_first_variation_test_field setT Z DZ ->
  (forall z, 64*s <= N k (p z) \/ 256*s <= N l (q z) -> Z z=0) -> first_variation V DZ=0.
Proof.
move=> frame scale is_V stationary test cutoff.
have [ortho_j [ortho_i [_ [decomposition _]]]] := mk2_9_2_comparison_frame frame.
have inside z : Z z != 0 -> K z.
  move=> nonzero.
  have p_lt : N k (p z) < 64*s.
    rewrite ltNge; apply/negP=> last.
    by move: nonzero; rewrite (cutoff z (or_introl last)) eqxx.
  have q_lt : N l (q z) < 256*s.
    rewrite ltNge; apply/negP=> last.
    by move: nonzero; rewrite (cutoff z (or_intror last)) eqxx.
  have norm_bound := inner_norm_triangle (IP n) (j (p z)) (i (q z)).
  rewrite -(decomposition z) (orthogonal_map_norm (IP k) (IP n) ortho_j)
    (orthogonal_map_norm (IP l) (IP n) ortho_i) in norm_bound.
  change (mdist (0 : X n) z <= 320*s).
  rewrite inner_metric_distanceE sub0r inner_normN.
  have radius : 64*s+256*s=320*s by ring.
  by rewrite -radius; exact: le_trans norm_bound (lerD (ltW p_lt) (ltW q_lt)).
have support : closure [set y : X n | Z y <> 0] `<=` B r.
  move=> z in_closure.
  have closed_K := @metric_closed_ball_closed R (X n) 0 (320*s).
  have sub : [set y : X n | Z y <> 0] `<=` K.
    by move=> y ny; apply: inside; apply/eqP.
  have in_K := closureS sub in_closure.
  rewrite -((closure_id _).1 closed_K) in in_K.
  change (mdist (0 : X n) z < r).
  exact: le_lt_trans in_K scale.
have [M [M0 bound]] := test_field_bounded test.
have size := first_variation_bound is_V test support M0 bound.
have open_B : open (B r) := metric_open_ball_open (0:X n) r.
by move: size; rewrite -(total_first_variation_open V open_B) stationary mule0 lee_fin normr_le0=> /eqP.
Qed.

End DecaySheetLocalStationarity.
