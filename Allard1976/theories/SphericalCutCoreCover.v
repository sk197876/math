(** Allard and Almgren (1976), 3(2)--(4), p. 90. The local
    spherical argument needs only compact cuts selected inside U.
    A countable family of their inner open balls covers U. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality set_interval ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP
  MetricClosedBalls MetricSubsetBackground RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueBoxes
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  CountableBaseLindelof EuclideanLebesgueHaar.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardFirstVariationFunctional.
From Allard1976 Require Import SphericalCutLocalCore.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutCoreCover.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation Leb := (@lebesgue_scalar_measure R).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation B a r := (@metric_open_ball R X a r).
Local Notation C a r := (@metric_closed_ball R X a r).
Local Notation eta := (@allard_local_total_first_variation R n 1 U V).
Local Notation ambient := (@allard_local_to_ambient R n 1 U V).
Local Notation cut G := (measure_restrict ambient (pi @^-1` G)).

Theorem allard_almgren_3_local_finite_core_cover :
  open U -> @allard_local_varifold R n 1 U V -> eta U=0%E ->
  exists W : set (set X),
    countable W /\ U `<=` \bigcup_(G in W) G /\
    forall G, W G -> open G /\ G `<=` U /\ is_varifold (cut G) /\
      (varifold_weight (cut G) setT < +oo)%E /\
      (total_first_variation (cut G) setT < +oo)%E /\ total_first_variation (cut G) G=0%E.
Proof.
move=> open_U is_V stationary.
pose core := [set G : set X | open G /\ G `<=` U /\ is_varifold (cut G) /\
  (varifold_weight (cut G) setT < +oo)%E /\
  (total_first_variation (cut G) setT < +oo)%E /\ total_first_variation (cut G) G=0%E].
have covers : U `<=` \bigcup_(G in core) G.
  move=> a Ua.
  have [d d0 near_U] := (metricType_numDomainType.nbhs_mdistP a U).1
    (open_nbhs_nbhs (conj open_U Ua)).
  have d_pos : (0:R) < d by exact d0.
  pose b := d/2.
  pose c := b/2.
  have b0 : 0 < b by rewrite /b divr_gt0 ?ltr0n.
  have c0 : 0 < c by rewrite /c divr_gt0 ?ltr0n.
  have cb : c < b by rewrite /c ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  have bd : b < d by rewrite /b ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  have C_U : C a b `<=` U by move=> z near; exact: near_U z (le_lt_trans near bd).
  have e_mid : b < (b+d)/2 by rewrite ltr_pdivlMr ?ltr0n // mulr_natr mulr2n ltrD2l.
  have mid_d : (b+d)/2 < d by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrD2r.
  have mid_U : C a ((b+d)/2) `<=` U by move=> z near; exact: near_U z (le_lt_trans near mid_d).
  pose I := (`]c,b[%classic : set S).
  pose good := [set r : S | is_varifold (cut (B a r)) /\
    (varifold_weight (cut (B a r)) setT < +oo)%E /\ (total_first_variation (cut (B a r)) setT < +oo)%E /\ total_first_variation (cut (B a r)) (B a r)=0%E].
  have valid : Leb (I `\` good)=0%E :=
    @allard_almgren_3_finite_spherical_cuts_in_local_domain R n U V a c b ((b+d)/2)
      open_U is_V stationary c0 cb e_mid mid_U.
  have [r [r_I regular]] : exists r : S, I r /\ good r.
    apply: contrapT=> empty.
    have difference : I `\` good = I.
      apply/seteqP; split=> r; first by case.
      by move=> in_I; split=> // gr; apply: empty; exists r.
    have positive : (0 < Leb I)%E by rewrite /I lebesgue_scalar_open_interval ?ltW // lte_fin subr_gt0.
    by rewrite difference in valid; rewrite valid ltxx in positive.
  have /andP[cr rb] : c < r < b by move: r_I; rewrite /I set_itvoo.
  exists (B a r); last by rewrite /metric_open_ball /mkset mdistxx (lt_trans c0 cr).
  split; first exact: metric_open_ball_open.
  split; last exact regular.
  by move=> z near; exact: C_U z (ltW (lt_trans near rb)).
have [base base_law] := @euclidean_countable_open_base R n.
have [W [W_core [countable_W W_covers]]] :=
  @countable_base_open_subcover X base U core base_law (fun G g => g.1) covers.
by exists W; split=> //; split.
Qed.

End SphericalCutCoreCover.
