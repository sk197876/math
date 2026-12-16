(** Kolasiński, Lemma 9.22, equations (ip:tilt) and (ks-est).
    The ordinary differential of the matching-distance extension
    gives the coordinate weak gradient used in Menne's estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal bigop cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  Hom InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormDifferentialLipschitzBound FiniteCoordinates
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLipschitzProduct SobolevGradientLength.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingWeakGradient.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm IP).
Local Notation T := (inner_metric_space IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U : set T) (u : X -> R^o) (D : T -> Hom X R^o).
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation L2 := (total_scalar_lp mu (2:R)%:E).
Local Notation coords D := ([ffun j : 'I_m => D (e j)] : X).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).

Theorem mk2_9_22_matching_extension_weak_gradient (mass B C : R) :
  (0 < m)%N -> 0 <= mass -> mu setT=mass%:E -> 0 <= B -> 0 <= C ->
  measure_measurable Leb U -> (forall x, U x -> `|u x| <= B) ->
  (forall x y, `|u x-u y| <= C*N (x-y)) ->
  measure_almost_everywhere mu [set x : T | has_norm_differential N abs setT u x (D x)] ->
  exists w : 'I_m -> X -> R^o, L2 u /\
    (forall j, L2 (w j) /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u (w j)) /\
    L2 (fun x => N (W w x)) /\
    measure_almost_everywhere mu [set x : T | W w x = coords (D x) /\ N (W w x) <= C].
Proof.
move=> dim mass0 volume B0 C0 measured bounded lips actual.
have two1 : 1 < (2:R) by rewrite ltr1n.
have coordinate j := @gt_7_3_lipschitz_classical_first_weak_derivative R m U hU measured j u 2 mass B C
  two1 mass0 volume B0 C0 bounded (fun x y _ _ => lips x y).
have [w coordinate_value] := choice coordinate.
pose P j := [set x : T | U x /\ exists d : Hom X R^o,
  has_norm_differential N abs U u x d /\ w j x=d (e j)].
have common : measure_almost_everywhere mu (\bigcap_(j in (setT : set 'I_m)) P j).
  apply: (measure_almost_everywhere_countable measure_mu); first exact: countableP.
  by move=> j _; exact: (coordinate_value j).2.2.2.1.
have j0 : 'I_m := Ordinal dim.
exists w; split; first exact: (coordinate_value j0).1.
split; first by move=> j; split; [exact: (coordinate_value j).2.1|exact: (coordinate_value j).2.2.2.2].
split.
- apply: (@gt_sobolev_gradient_length_lp R T m mu measure_mu 2 (ltW two1) (fun x => W w x))=> j.
  have eq : (fun x : T => W w x j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite eq; exact: (coordinate_value j).2.1.
apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _
  (measure_almost_everywhere_and measure_mu actual common)).
move=> x [diff all_j].
have [Ux _] := all_j j0 I.
have local := @norm_differential_restrict R X R^o N abs setT U u x (D x) (fun _ _ => I) (@hU x Ux) diff.
have values j : w j x=D x (e j).
  have [_ [d [differential value]]] := all_j j I.
  by rewrite value (norm_differential_unique (inner_norm_real_norm IP) (@scalar_absolute_value_norm R) differential local).
have same : W w x = coords (D x) by apply/ffunP=> j; rewrite !ffunE values.
split=> //; rewrite same.
pose g := coords (D x).
have g0 := inner_norm_nonnegative IP g.
have bound := @norm_differential_global_lipschitz_bound R X R^o N abs (inner_norm_real_norm IP)
  (scalar_absolute_value_norm R) u x (D x) C diff lips g.
have square : D x g = (N g)^+2.
  rewrite -{1}(euclidean_coordinate_expansion g) linear_sum inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> j _; rewrite linearZ /= /g !ffunE.
rewrite square (ger0_norm (sqr_ge0 _)) in bound.
case: (eqVneq (N g) 0)=> [-> //|g_ne].
have g_pos : 0 < N g by rewrite lt_def g_ne g0.
by rewrite expr2 ler_pM2r in bound.
Qed.

End DecayMatchingWeakGradient.
