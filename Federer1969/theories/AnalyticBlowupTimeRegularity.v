(** Federer (1969), 4.3.18, p. 458. The time function p and
    its one-coordinate Euclidean form are the first projection. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanScalarCoordinateMaps
  NormBoundedLinearTopology RealMetricBackground ScalarNormExtendedEmbedding CoareaPerturbationBound
  LipschitzUP LipschitzBasic AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeRegularity.
Variable R : realType.
Variable n : nat.
Local Notation d := (1+n)%N.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation T j := (real_norm_metric_space (hN j)).
Local Notation p := (@analytic_blowup_time R n).
Local Notation P := (@euclidean_first_block_map R 1 n).
Local Notation a := (@euclidean_scalar_coordinate_map R d (lshift n (@ord0 0))).

(** Source for [analytic_blowup_time_coordinate]: the Euclidean
    coordinate projection used to slice by p in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_time_coordinate w : P w = @euclidean_one_embed R (p w).
Proof. by rewrite /analytic_blowup_time /euclidean_block_split euclidean_one_projectK. Qed.

(** Source for [analytic_blowup_time_continuous]: continuity of
    the first linear coordinate of Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_time_continuous : continuous (p : T d -> real_line_metric R).
Proof.
have eP : p = (fun w => a w).
  apply: funext=> w.
  by rewrite /analytic_blowup_time /euclidean_one_project /euclidean_block_split ffunE.
rewrite eP.
have hC := @norm_bounded_linear_continuous R (X d) R^o (N d) (fun s : R^o => `|s|)
  (hN d) (@scalar_absolute_value_norm R) a (@euclidean_scalar_coordinate_bounded R d _).
move=> w.
exact: (continuous_comp (hC w) (@scalar_norm_real_identity_continuous R (a w))).
Qed.

(** Source for [analytic_blowup_time_projection_lipschitz]:
    the first Euclidean block projection in the time slices of
    Federer 4.3.18, p. 459, has Lipschitz bound one. *)
Lemma analytic_blowup_time_projection_lipschitz :
  @is_metric_lipschitz_bound R (T d) (T 1) setT P 1.
Proof.
split; first exact: ler01.
move=> w v _ _.
change (N 1 (P w-P v)<=1*N d (w-v)).
rewrite -linearB mul1r.
exact: ((@coarea_block_projection_norms R 1 n (w-v)).1).
Qed.
End AnalyticBlowupTimeRegularity.
