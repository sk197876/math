(** Kolasiński, Lemma 9.22, equation (ip:v).
    The norm of the comparison difference has an actual scalar
    weak gradient. All coordinate representatives agree with the
    same ordinary differential on a common full-measure set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm InnerNormDifferential HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional FiniteCoordinates
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm PositiveFiniteLpStrictOrder.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLipschitzProduct SobolevGradientLength.
From MK2 Require Import DecayNormCompositionGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayNormWeakGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IX := (@euclidean_inner_productP R m).
Local Notation IY := (@euclidean_inner_productP R k).
Local Notation IH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm IX).
Local Notation NY := (inner_norm IY).
Local Notation T := (inner_metric_space IX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation e := (@coordinate_basis R m).
Variables (U : set T) (u : X -> Y) (Du : T -> Hom X Y).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation f := (fun x : X => (NY (u x) : R^o)).

Theorem mk2_9_22_norm_weak_gradient (p mass B C : R) :
  (0 < m)%N -> 1 < p -> 0 <= mass -> mu setT=mass%:E -> 0 <= B -> 0 <= C ->
  measure_measurable Leb U -> (forall x, U x -> NY (u x) <= B) ->
  (forall x y, U x -> U y -> NY (u x-u y) <= C*NX (x-y)) ->
  measure_almost_everywhere mu [set x : T | has_norm_differential NX NY U u x (Du x)] ->
  exists w : 'I_m -> X -> R^o, total_scalar_lp mu p%:E f /\
    (forall j, total_scalar_lp mu p%:E (w j) /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) f (w j)) /\
    measure_almost_everywhere mu [set x : T | NX [ffun j : 'I_m => w j x] <= inner_norm IH (Du x)].
Proof.
move=> dim p1 mass0 volume B0 C0 measured bound lips actual.
have scalar_bound x : U x -> `|f x| <= B.
  by move=> Ux; rewrite (ger0_norm (inner_norm_nonnegative IY _)); exact: bound x Ux.
have scalar_lips x y : U x -> U y -> `|f x-f y| <= C*NX (x-y).
  by move=> Ux Uy; exact: le_trans (inner_norm_reverse_triangle IY _ _) (lips x y Ux Uy).
have coordinate j := @gt_7_3_lipschitz_classical_first_weak_derivative R m U hU measured j f p mass B C
  p1 mass0 volume B0 C0 scalar_bound scalar_lips.
have [w coordinate_value] := choice coordinate.
pose P j := [set x : T | U x /\ exists d : Hom X R^o,
  has_norm_differential NX abs U f x d /\ w j x=d (e j)].
have common : measure_almost_everywhere mu (\bigcap_(j in (setT : set 'I_m)) P j).
  apply: (measure_almost_everywhere_countable measure_mu); first exact: countableP.
  by move=> j _; exact: (coordinate_value j).2.2.2.1.
have j0 : 'I_m := Ordinal dim.
exists w; split; first exact: (coordinate_value j0).1.
split; first by move=> j; split; [exact: (coordinate_value j).2.1|exact: (coordinate_value j).2.2.2.2].
apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _
  (measure_almost_everywhere_and measure_mu actual common)).
move=> x [diff_u all_j].
have [_ [d [diff_d _]]] := all_j j0 I.
have values j : w j x=d (e j).
  have [_ [d' [diff_d' w_value]]] := all_j j I.
  by rewrite w_value (norm_differential_unique (inner_norm_real_norm IX) (@scalar_absolute_value_norm R) diff_d' diff_d).
have same : [ffun j : 'I_m => w j x]=[ffun j : 'I_m => d (e j)].
  by apply/ffunP=> j; rewrite !ffunE values.
by rewrite /mkset same; exact: mk2_9_22_gradient_length_of_norm diff_u diff_d.
Qed.

Theorem mk2_9_22_norm_weak_gradient_ltwo (mass B C : R) :
  (0 < m)%N -> 0 <= mass -> mu setT=mass%:E -> 0 <= B -> 0 <= C ->
  measure_measurable Leb U -> (forall x, U x -> NY (u x) <= B) ->
  (forall x y, U x -> U y -> NY (u x-u y) <= C*NX (x-y)) ->
  measure_almost_everywhere mu [set x : T | has_norm_differential NX NY U u x (Du x)] ->
  total_scalar_lp mu (2:R)%:E (fun x => inner_norm IH (Du x)) ->
  exists w : 'I_m -> X -> R^o, total_scalar_lp mu (2:R)%:E f /\
    (forall j, has_weak_derivative hU (gt_one_coordinate_multiindex j) f (w j)) /\
    total_scalar_lp mu (2:R)%:E (fun x => NX [ffun j : 'I_m => w j x]) /\
    finite_total_scalar_lp_norm mu (2:R)%:E (fun x => NX [ffun j : 'I_m => w j x]) <=
      finite_total_scalar_lp_norm mu (2:R)%:E (fun x => inner_norm IH (Du x)).
Proof.
move=> dim mass0 volume B0 C0 measured bound lips actual energy.
have two1 : 1 < (2:R) by rewrite ltr1n.
have [w [Lf [coords compared]]] := @mk2_9_22_norm_weak_gradient 2 mass B C
  dim two1 mass0 volume B0 C0 measured bound lips actual.
pose W (x : T) := ([ffun j : 'I_m => w j x] : X).
have length_lp : total_scalar_lp mu (2:R)%:E (fun x => NX (W x)).
  apply: (@gt_sobolev_gradient_length_lp R T m mu measure_mu 2 (ltW two1) W)=> j.
  have -> : (fun x : T => W x j) = w j by apply: funext=> x; rewrite /W ffunE.
  exact: (coords j).1.
exists w; split=> //; split; first by move=> j; exact: (coords j).2.
split; first exact length_lp.
exact: (@positive_finite_lp_norm_almost_order R T mu measure_mu 2 (fun x => NX (W x))
  (fun x => inner_norm IH (Du x)) length_lp energy
  (fun x => inner_norm_nonnegative IX _) (fun x => inner_norm_nonnegative IH _) compared).
Qed.

End DecayNormWeakGradient.
