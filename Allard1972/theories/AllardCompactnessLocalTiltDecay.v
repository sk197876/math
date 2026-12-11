(** Allard (1972), proof of 6.3, p. 458. On compact
    subsets of the domain the tilt measures tend to zero.
    Restrict to a larger closed ball, whose boundary has
    zero limit weight, and apply the continuous tilt weight
    to the weakly convergent compact restrictions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  EuclideanHomOperator RealNormUP EuclideanClosedBallCompact MetricClosedBalls
  MetricSubsetBackground HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureDensity SummableRealFunctionUP TopologicalBorel.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardCompactnessRestrictedLimit
  AllardCompactnessPlaneTilt AllardCompactnessPlaneLimit AllardCompactnessWeakTilt
  AllardWeakTopology AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessLocalTiltDecay.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation H := (@hausdorff_measure R X k).
Variable (U : set X) (d : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation mu W := (@local_varifold_weight R n k U W).
Local Notation cut W A := (@allard_local_base_cut R n k U W A).
Local Notation tilt := (allard_6_3_local_tilt_measure T).
Local Notation w := (allard_6_3_tilt_weight T).
Local Notation rho W := (measure_with_density W (real_total_integrand w)).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).

Theorem allard_6_3_local_tilt_decay (r : R) (B : set X) :
  (0 < k)%N -> open U -> 0 < r ->
  let C := metric_closed_ball (0:X) r in C `<=` U -> compact B -> B `<=` C ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (forall A, V A = (d%:E * @set_varifold R n k F (inc @` A))%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  limn_esup (fun i => tilt (V_ i) B) = 0%E.
Proof.
move=> k0 open_U r0 C C_U compact_B B_C is_V_ is_V plane weak.
have compact_C := @euclidean_closed_metric_ball_compact R n 0 r.
have closed_C := compact_closed (@metric_hausdorff R X) compact_C.
have closed_B := compact_closed (@metric_hausdorff R X) compact_B.
have boundary := @allard_6_3_plane_limit_boundary R n k T U d V k0 plane r r0 C_U.
have empty_loss i : mu (V_ i) (C `\` C) = 0%E.
  by rewrite setDv (measure_empty (allard_local_weight_is_measure (is_V_ i))).
have no_loss : limn_esup (fun i => mu (V_ i) (C `\` C)) = 0%E.
  apply/le_anti/andP; split.
  - apply: limn_esup_le=> u u0; apply: nearW=> i; by rewrite empty_loss ltW.
  - rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
    rewrite -(empty_loss N); apply: ereal_sup_ubound.
    exists N; first exact: leqnn.
    by [].
have [_ weak_C] := @allard_6_3_good_restrictions_weak R n k U C V_ V (fun _=>C)
  open_U compact_C C_U is_V_ is_V weak
  (fun _=> conj (closed_borel_set closed_C) (@subset_refl X C)) boundary no_loss.
have same : (fun i => measure_restrict (cut (V_ i) C) (pi @^-1` C)) = (fun i => cut (V_ i) C).
  by apply: funext=> i; exact: allard_6_3_cut_restrict (@subset_refl X C).
rewrite same in weak_C.
have null_w : cut V C [set z | w z != 0] = 0%E.
  rewrite (@allard_6_3_plane_limit_cut R n k T U d V k0 plane _ _ C_U).
  have zero x : w (x,T) = 0.
    rewrite /allard_6_3_tilt_weight /= subrr.
    exact: real_seminorm_zero (euclidean_operator_norm_is_norm R n n).1.
  have -> : F `&` C `&` [set x | w (x,T) != 0] = set0.
    apply/seteqP; split=> x // [_ not_zero].
    change (is_true (w (x,T) != 0)) in not_zero.
    by rewrite zero eqxx in not_zero.
  by rewrite (measure_empty (@hausdorff_measure_is_measure R X k)) mule0.
have compact_bundle := @grassmann_bundle_point_proper R n k B compact_B.
have vanish := @allard_6_3_weighted_compact_vanish R n k w (@allard_6_3_tilt_weight_continuous R n k T)
  (@allard_6_3_tilt_weight_range R n k T) (fun i => cut (V_ i) C) (cut V C) (pi @^-1` B)
  (fun i => allard_local_base_cut_varifold (is_V_ i) compact_C C_U)
  (allard_local_base_cut_varifold is_V compact_C C_U) weak_C compact_bundle null_w.
have -> : (fun i => tilt (V_ i) B) = (fun i => rho (cut (V_ i) C) (pi @^-1` B)).
  by apply: funext=> i; exact: allard_6_3_local_tilt_compact_cut (is_V_ i) compact_C C_U closed_B B_C.
exact: vanish.
Qed.

End CompactnessLocalTiltDecay.
