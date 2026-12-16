(** OpenAI (2026), Lemma 2.7. Stationarity across
    the artificial vertical boundary of the tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  EuclideanLebesgueDimensions EuclideanBallVolume MeasureUP MeasureBasic MeasureSplit
  MeasureAlmostUP MeasureAlmostBasic MeasureSupportUP MeasureSupport
  MeasureRestriction MeasurePushforward CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalWeightRegularity
  AllardFirstVariationDerivative AllardFirstVariationFunctional AllardLocalIntegralCut
  AllardAmbientOpenRestriction.
From OpenAI2026aer Require Import StationaryDensity CompactSupportWeight ProjectionMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VerticalExtension.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L W := (@metric_subset R G (pi @^-1` W)).
Variables (U : set X) (V : set (L U) -> \bar R).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support mu).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E).
Variables (O D : set X).
Hypotheses (oo : open O) (cd : compact D) (du : D `<=` U)
  (room : supp `&` O `<=` D).
Local Notation cut C := (@allard_local_base_cut R n m U V C).

(** Source for [aer_vertical_weight]: blueprint lt:config,
    all support points. A compact restriction containing D
    preserves the weight of every subset of O. *)
Lemma aer_vertical_weight (C A : set X) :
  D `<=` C -> A `<=` O -> varifold_weight (cut C) A = mu A.
Proof.
move=> dc ao; rewrite allard_local_base_cut_weight.
rewrite (aer_weight_on_support integral.1 (A `&` C)) (aer_weight_on_support integral.1 A).
congr (mu _); apply/seteqP; split; first by move=> x [sx [ax _]].
move=> x [sx ax]; split=> //; split=> //.
exact (dc _ (@room x (conj sx (ao _ ax)))).
Qed.

(** Source for [aer_vertical_stationarity]: blueprint lt:config,
    all support points. On the interior of a compact cut the
    first variation agrees with the original first variation.
    The rest of O lies in an open set of zero weight. *)
Lemma aer_vertical_stationarity (C : set X) :
  compact C -> C `<=` U -> D `<=` interior C ->
  total_first_variation (cut C) O = 0%E.
Proof.
move=> cc cu dc.
have var := integral.1.
have vw := allard_local_base_cut_varifold var cc cu.
have mt := total_first_variation_is_measure vw.
have outside : varifold_weight (cut C) (O `&` ~` D) = 0%E.
  rewrite (aer_vertical_weight (subset_trans dc (@interior_subset X C)) (@subIsetl X O (~` D))).
  rewrite (aer_weight_on_support var (O `&` ~` D)).
  have empty : supp `&` (O `&` ~` D) = set0.
    by apply/seteqP; split=> // x [sx [ox nd]]; exact (nd (@room x (conj sx ox))).
  by rewrite empty (measure_empty (allard_local_weight_is_measure var)).
have od := openI oo (closed_openC (compact_closed (@metric_hausdorff R X) cd)).
have off := first_variation_weight_null_open vw od outside.
have inside : total_first_variation (cut C) (interior C) = 0%E.
  rewrite -(allard_local_total_first_variationE var cc cu (@subset_refl X (interior C))).
  exact (measure_null_subset (allard_local_total_first_variation_is_measure var)
    (subset_trans (@interior_subset X C) cu) stationary).
have sub : O `<=` interior C `|` (O `&` ~` D).
  move=> x ox; case: (pselect (D x))=> dx; [left; exact (dc _ dx)|by right; split].
apply/le_anti/andP; split; last exact (measure_nonnegative mt O).
by have := measure_binary_cover mt sub; rewrite inside off add0e.
Qed.
(** Source for [aer_vertical_extension]: blueprint lt:config,
    all support points. Restrict the ambient cut to O. Its
    weight agrees with the original weight there, and the
    restriction is integral and stationary throughout O. *)
Theorem aer_vertical_extension :
  exists W : set (L O) -> \bar R,
    [ /\ is_local_integral_varifold W,
      @allard_local_total_first_variation R n m O W O = 0%E &
      forall A, A `<=` O -> @local_varifold_weight R n m O W A = mu A ].
Proof.
have [C [H [cc cu oh hc dh]]] := aer_compact_interior ou cd du.
have dc : D `<=` interior C.
  by move=> x dx; exact (filterS hc (open_nbhs_nbhs (conj oh (dh x dx)))).
pose W := @allard_ambient_open_restrict R n m O (cut C).
have iw := allard_ambient_open_restrict_integral oo (allard_local_integral_cut ou cc cu integral).
have vw := allard_local_base_cut_varifold integral.1 cc cu.
exists W; split=> //.
- apply/le_anti/andP; split.
  + have := allard_ambient_open_restrict_variation_le O oo vw.
    by rewrite (aer_vertical_stationarity cc cu dc).
  exact (measure_nonnegative (allard_local_total_first_variation_is_measure iw.1) O).
move=> A ao.
rewrite /local_varifold_weight /varifold_weight /measure_pushforward /W
  allard_ambient_open_restrict_ambient.
have sub : pi @^-1` A `<=` pi @^-1` O by move=> z az; exact (ao _ az).
rewrite (setIidl sub).
exact (aer_vertical_weight (subset_trans dh hc) ao).
Qed.
(** Source for [aer_vertical_ball_mass]: blueprint lt:config,
    all support points, and lt:monotonicity, item:lt:mon:mass.
    The ball must stay in O and can cross the boundary of U. *)
Theorem aer_vertical_ball_mass (x : X) (r : R) :
  measure_support mu x -> 0 < r -> metric_closed_ball x r `<=` O ->
  ((euclidean_unit_ball_volume R m*r^+m)%:E <= mu (metric_open_ball x r))%E.
Proof.
move=> sx rp sub.
have ox : O x by apply: sub; rewrite /metric_closed_ball /= mdistxx ltW.
have [W [iw sw eq]] := aer_vertical_extension.
have wx : measure_support (@local_varifold_weight R n m O W) x.
  rewrite measure_support_formula; rewrite measure_support_formula in sx.
  move=> [A [oa zero] ax]; apply: sx; exists (A `&` O); last exact (conj ax ox).
  split; first exact (openI oa oo).
  rewrite -(eq _ (@subIsetr X A O)).
  exact (measure_null_subset (allard_local_weight_is_measure iw.1) (@subIsetl X A O) zero).
have small : metric_open_ball x r `<=` O by move=> y hy; exact (sub _ (ltW hy)).
rewrite -(eq _ small).
exact (aer_2_1_open_ball_mass oo iw sw wx rp sub).
Qed.
End VerticalExtension.
Section ProperBall.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L W := (@metric_subset R G (pi @^-1` W)).
Variables (U : set X) (V : set (L U) -> \bar R).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support mu).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E).
Variables (p : X -> X) (S : set X).
Hypothesis proper : @aer_proper_on_support R n m U V p S.

(** Source for [aer_proper_ball_mass]: blueprint lt:config,
    all support points, and eq:st:proper. Properness supplies
    the compact set as soon as the doubled ball projects
    into a compact part of the reference surface. *)
Theorem aer_proper_ball_mass (K : set X) (x : X) (r : R) :
  compact K -> K `<=` S -> measure_support mu x -> 0 < r ->
  (forall y, metric_open_ball x (2*r) y -> U y -> K (p y)) ->
  ((euclidean_unit_ball_volume R m*r^+m)%:E <= mu (metric_open_ball x r))%E.
Proof.
move=> ck ks sx rp room.
have cd := @proper K ck ks.
have du : supp `&` (p @^-1` K) `<=` U by move=> y [[uy _] _].
have sub : supp `&` metric_open_ball x (2*r) `<=` supp `&` (p @^-1` K).
  by move=> y [sy by']; split=> //; exact (room y by' sy.1).
apply: (aer_vertical_ball_mass ou integral stationary (metric_open_ball_open x (2*r))
  cd du sub sx rp).
move=> y by'; apply: (le_lt_trans by').
by rewrite ltr_pMl // ltr1n.
Qed.
End ProperBall.
