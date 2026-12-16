(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Apply the slot estimates before integration and recover all
    weighted coordinate partials of the actual averaged coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP ProductInner
  RealMetricBackground NormMetric NormRegularity NormDifferentialUP RegularityStatement
  RegularityJetPartials HoOrderBound HoStepProofData MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity LebesgueScalarMeasure EuclideanLebesgueBoxes
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP.
From MK2 Require Import DecayJetDifferentiatedAverage DecayJetAveragedSize.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetAveragedOrder.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation SC := (inner_norm_real_norm SP).
Local Notation P := [the lmodType R of (X * R^o)%type].
Local Notation GP := (inner_norm_real_norm (product_inner_productP IP SP)).
Local Notation T := (real_line_metric R).
Local Notation I := (`[0,1]%classic : set T).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation mu := (measure_restrict Leb I).
Local Notation measured := (measure_restrict_is_measure (lebesgue_scalar_is_measure R) I).
Variables (U K : set X) (s delta : R).
Local Notation V := [set z : P | U z.1].
Local Notation part f w := (regularity_partial SP U f w).
Local Notation partial_order j f C := (ho_order_bound SP U K s delta j f C).

Local Lemma partial_size_from_order q f B (w : seq 'I_m) :
  K `<=` U -> (size w <= q)%N -> partial_order q f B ->
  ho_size_bound SP K s delta (part f w) (B/s^+size w).
Proof.
elim/last_ind: w q f B=> [|w i ih] q f B covered.
- move=> _ h; rewrite expr0 divr1.
  apply: (ho_size_bound_agree _ (ho_order_bound_size h))=> x Kx.
  symmetry.
  apply: (@regularity_partial_value R m R^o _ SP U f [::] x (f x)).
  by split; first exact: covered x Kx.
case: q=> [|q]; first by rewrite size_rcons.
rewrite size_rcons ltnS=> wq h.
have h_first := ho_order_bound_partial i h.
have h_word := ih q (part f [::i]) (B/s) covered wq h_first.
rewrite exprSr invfM mulrA mulrAC.
apply: (ho_size_bound_agree _ h_word)=> x Kx.
have order_w : ((size w).+1 <= q.+1)%N by rewrite ltnS.
exact: (regularity_partial_rcons i (norm_class_lower order_w (ho_order_bound_class h)) (covered x Kx)).
Qed.

Theorem mk2_10_5_averaged_order_bound (p : P -> R^o) (f : X -> R^o) q (B : R) :
  0 < s -> 0 <= B -> K `<=` U ->
  norm_class_all_orders GP GS V p ->
  (forall x, U x -> is_measure_subset_integral Leb I (real_total_integrand (fun t => p (x,t))) (f x)%:E) ->
  (forall t : T, I t -> partial_order q (fun x => p (x,t)) B) ->
  norm_class_all_orders GX SC U f /\
  forall w : seq 'I_m, (size w <= q)%N ->
    ho_size_bound SP K s delta (part f w) (2*B/s^+size w).
Proof.
move=> s0 B0 covered smooth averages bounds.
have average x : U x -> is_measure_integral mu (real_total_integrand (fun t : T => p (x,t))) (f x)%:E.
  move=> Ux.
  exact: ((@restricted_integral_zero_extension_iff R T Leb (lebesgue_scalar_is_measure R) I _ _
    (@lebesgue_scalar_segment_measurable R 0 1)).2 (averages x Ux)).
have [r [r0 [smooth_r [smooth_f [slices average_r]]]]] :=
  @mk2_10_5_differentiated_scalar_average R m U p f smooth average.
split; first exact smooth_f.
move=> w wq.
have mass : mu setT=(1:R)%:E by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 ?subr0.
have ae : measure_almost_everywhere mu I.
  exact: (@measure_restrict_almost_everywhere_set R T Leb (lebesgue_scalar_is_measure R) I).
have scale0 : 0 <= B/s^+size w := divr_ge0 B0 (exprn_ge0 (size w) (ltW s0)).
have point_bound t : I t -> ho_size_bound SP K s delta (fun x => r w (x,t)) (B/s^+size w).
  move=> It; apply: (ho_size_bound_agree _ (partial_size_from_order covered wq (bounds t It)))=> x Kx.
  exact: esym (slices t w x (covered x Kx)).
rewrite -mulrA.
exact: (@mk2_10_5_average_size_bound R m T mu I K s delta
  (fun x t => r w (x,t)) (part f w) (B/s^+size w) measured mass ae s0 scale0
  (fun x Kx => average_r w x (covered x Kx)) point_bound).
Qed.

End DecayJetAveragedOrder.
