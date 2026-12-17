(** Federer (1969), 4.3.11, p. 448: domination by target
    Lebesgue measure on an open set supplies the exponent-one
    hypotheses of 4.3.10, pp. 447–448. Use the same target
    closed balls and normalization from 2.7.16, p. 135. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology ring.
From Federer Require Import HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  MetricClosedBalls MeasureUP MeasureBasic MeasureAbsoluteContinuity MeasureRestriction MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel RealPower RealPowerNaturalHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalGrowth.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation YT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation B y r := (@metric_closed_ball R YT y r).
Variables (mu : set YT->\bar R) (V : set YT) (c : R).
Hypothesis hm : is_measure mu.
Hypothesis hDom : forall A, A `<=` V -> measure_measurable Leb A -> (Leb A< +oo)%E ->
  (mu A<=c%:E*Leb A)%E.

(** Source for [slice_transverse_local_growth]: the bound for
    every ball contained in the transverse region, Federer
    4.3.10, p. 447, with delta one as in 4.3.11, p. 448. *)
Theorem slice_transverse_local_growth (y : Y) (r : R) : 0<r -> B y r `<=` V ->
  (mu (B y r)<=(euclidean_unit_ball_volume R n*c*real_power r (n%:R-1+1))%:E)%E.
Proof.
move=> hr hV.
have hM : measure_measurable Leb (B y r).
  exact: (borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R n)
    (closed_borel_set (@metric_closed_ball_closed R YI y r))).
have eB : Leb (B y r)=(euclidean_unit_ball_volume R n*r^+n)%:E.
  exact: (@euclidean_closed_ball_normalized_volume R n y r (ltW hr)).
have hFinite : (Leb (B y r)< +oo)%E by rewrite eB ltry.
have h := @hDom (B y r) hV hM hFinite.
have e : c*(euclidean_unit_ball_volume R n*r^+n)=euclidean_unit_ball_volume R n*c*r^+n by ring.
rewrite eB -EFinM e in h.
by rewrite subrK real_power_natural_exponent //; exact: ltW hr.
Qed.

(** Source for [slice_transverse_local_absolute_continuity]:
    the other image-variation hypothesis of 4.3.10, p. 447,
    in the transverse application of 4.3.11, p. 448. *)
Theorem slice_transverse_local_absolute_continuity :
  is_absolutely_continuous_measure (measure_restrict mu V) Leb.
Proof.
move=> A hA.
pose E := V `&` A.
have hE : Leb E=0%E.
  have hEA : E `<=` A by move=> x hx; exact: hx.2.
  exact: (@measure_null_subset R YI Leb hLeb _ _ hEA hA).
have hM := @measure_null_measurable R YI Leb hLeb E hE.
have hF : (Leb E< +oo)%E by rewrite hE ltry.
have h := @hDom E (fun x hx=>hx.1) hM hF.
rewrite hE mule0 in h.
change (mu E=0%E); by apply/eqP; rewrite eq_le h (measure_nonnegative hm E).
Qed.
End LocalGrowth.
