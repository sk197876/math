(** Kolasiński, Lemma 10.5, equations (jc:vbounds) and (jc:Bbounds).
    Use the 7.6 estimates for the actual comparison family on its
    sixteenth balls to control the coefficient of the difference equation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  ScalarInnerProduct InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity
  NormDifferentialUP NormRegularityOperations CurrentMapDifferential
  DifferenceQuotientBasics CoveringFamilyUP MetricClosedBalls ContinuousMultilinearSealed RegularityStatement
  HoOrderBound SymmetricForms EllipticSystemForms Hom MeasureSubsetIntegral LebesgueScalarMeasure
  SummableRealFunctionUP RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayMeanComparisonStationaryFamily DecayJetSolutionPartials
  DecayJetGradientOrder DecayJetAveragedHessianBounds AreaSchauderFinalEstimate CoordinateRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetComparisonCoefficient.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation SP := (scalar_inner_productP R).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation NS := (inner_norm SP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation GS := (inner_norm_real_norm SP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation ball r := (@metric_open_ball R T (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation K s := (@metric_closed_ball R T (0%R:T) (2*s)).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation coefficient B u v := (fun x : X => elliptic_form_value (B x) u v).
Local Notation J r B u v j := (@regularity_jet R m R^o _ SP (U r) (coefficient B u v) j).
Variables (dG : H -> Hom H R^o) (Hess : H -> A).

Local Lemma ball_norm_ball r : ball r=U r.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_10_5_coefficients_for_comparison_pair q (M : R) :
  0 <= M -> @mk2_9_23_comparison_integrand_differentials R k l dG Hess ->
  exists C : nat -> R, (forall j, 0 <= C j) /\
  forall (s t : R) (f g : X -> Y) (B : X -> A),
    0 < s -> s <= t ->
    norm_class_all_orders GX GY (U (32*s)) f -> norm_class_all_orders GX GY (U (32*t)) g ->
    (mk2_7_6_sixteenth_ball_sum f (0%R:T) (32*s)%R q.+2 <= M%:E)%E ->
    (mk2_7_6_sixteenth_ball_sum g (0%R:T) (32*t)%R q.+2 <= M%:E)%E ->
    (forall x u v, U (32*s) x -> is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
      (real_total_integrand (fun theta =>
        elliptic_form_value (Hess (D (32*t) g x+theta*:(D (32*s) f x-D (32*t) g x))) u v))
      (elliptic_form_value (B x) u v)%:E) ->
    (forall u v, norm_class_all_orders GX GS (U (32*s)) (coefficient B u v)) /\
    (forall j x u v, (j <= q)%N -> K s x -> NH u <= 1 -> NH v <= 1 ->
      ZN j (J (32*s) B u v j x) <= C j/s^+j) /\
    forall j x y u v, (j <= q)%N -> K s x -> K s y -> NH u <= 1 -> NH v <= 1 ->
      ZN j (J (32*s) B u v j x - J (32*s) B u v j y) <=
        ((C j/s^+j)/real_power s (1/2))*real_power (mdist (x:T) (y:T)) (1/2).
Proof.
move=> M0 integrand.
have M_grad0 : 0 <= m%:R*(2*M) by rewrite !mulr_ge0 ?ler0n.
have [C [C0 bounds]] := @mk2_10_5_average_hessian_jet_bounds R k l dG Hess q (m%:R*(2*M)) M_grad0 integrand.
exists C; split; first exact C0.
move=> s t f g B s0 st smooth_f smooth_g size_f size_g averages.
pose r := 32*s; pose a := 32*t.
have t0 := lt_le_trans s0 st.
have sr : s <= r by rewrite /r -{1}(mul1r s) ler_pM2r ?ler1n.
have ra : r <= a by rewrite /r /a ler_pM2l ?ltr0n.
have sa := le_trans sr ra.
have r16 : 2*s=r/16 by rewrite /r; field.
have a16 : 2*t=a/16 by rewrite /a; field.
have sr16 : 2*s <= r/16 by rewrite r16.
have sa16 : 2*s <= a/16 by rewrite -a16 ler_pM2l ?ltr0n.
have in_r : K s `<=` U r.
  move=> x near.
  have sh : 2*s < r by rewrite /r ltr_pM2r ?ltr_nat.
  have norm_bound : NX (x-0) <= 2*s.
    by move: near; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
  exact: (le_lt_trans norm_bound sh).
have in_a : U r `<=` U a by move=> x near; exact: lt_le_trans near ra.
have smooth_g' j : norm_class GX GY (U r) g j.
  exact: (@norm_class_open_restriction R X Y NX NY GX GY (U a) (U r) g j in_a (hU r) (smooth_g j)).
have sizes_f (w : seq 'I_m) : (1 <= size w <= q.+2)%N ->
    ho_size_bound JP (K s) s (1/2) (regularity_partial JP (U r) f w) (2*M/s^+(size w).-1).
  move=> wr.
  have cap := @mk2_10_5_comparison_partial_bounds R m l f s r M (size w) q.+2 w
    s0 M0 sr sr16 wr erefl (ltac:(by rewrite ball_norm_ball)) size_f.
  by rewrite ball_norm_ball in cap.
have sizes_g (w : seq 'I_m) : (1 <= size w <= q.+2)%N ->
    ho_size_bound JP (K s) s (1/2) (regularity_partial JP (U r) g w) (2*M/s^+(size w).-1).
  move=> wr.
  have cap := @mk2_10_5_comparison_partial_bounds R m l g s a M (size w) q.+2 w
    s0 M0 sa sa16 wr erefl (ltac:(by rewrite ball_norm_ball)) size_g.
  rewrite ball_norm_ball in cap.
  apply: (ho_size_bound_agree _ cap)=> x near.
  symmetry.
  exact: (@mk2_coordinate_partial_restrict R m Y _ JP (U a) (U r) in_a (hU r) g w x
    (smooth_g (size w)) (in_r x near)).
have order_f := @mk2_10_5_gradient_order_from_partials R m l (U r) (K s) s (1/2) s0 in_r (hU r)
  f q (2*M) (smooth_f q.+2) sizes_f.
have order_g' := @mk2_10_5_gradient_order_from_partials R m l (U r) (K s) s (1/2) s0 in_r (hU r)
  g q (2*M) (smooth_g' q.+2) sizes_g.
have agrees x : U r x -> D r g x = D a g x.
  move=> near.
  exact: (@current_map_differential_open_subset R m l (U a) (U r) g x
    (smooth_g 1%N) in_a (@gt_ball_norm_domain_interior R m 0 r x near)).
have order_g := ho_order_bound_agree in_r agrees order_g'.
have gradient_f := @mk2_10_5_smooth_gradient R m l (U r) (hU r) f smooth_f.
have gradient_g' := @mk2_10_5_smooth_gradient R m l (U r) (hU r) g smooth_g'.
have gradient_g j : norm_class GX GH (U r) (D a g) j.
  exact: (norm_class_domain_agreement agrees (gradient_g' j)).
exact: (@bounds (U r) (K s) (D r f) (D a g) B s (1/2) s0 in_r (hU r)
  gradient_f gradient_g order_f order_g averages).
Qed.

End DecayJetComparisonCoefficient.
