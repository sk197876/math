(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Integrating a jointly smooth scalar slot over the unit
    interval commutes with every base coordinate derivative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality set_interval normed_module normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  FiniteCoordinates ProductInner ProductInnerPairRegularity InnerNorm HilbertFormCompactness
  RealNormUP NormMetric NormMetricScaleContinuity RealMetricBackground NormClassZeroTopology ScalarNormExtendedEmbedding AdmissibleDeformationRectifiableRestriction
  NormDifferentialUP NormClassOneUP NormClassOneLaws NormClassHigherDerivative NormRegularity NormRegularityOperations RegularityStatement
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  LebesgueScalarMeasure SummableRealFunctionUP SobolevTaylorSegment Hom.
From MK2 Require Import DecayJetAveragedBounds DecayJetAverageCoordinates DecayJetAveragedPartials
  DecayJetJointPartials.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetDifferentiatedAverage.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation P := [the lmodType R of (X * R^o)%type].
Local Notation PP := (product_inner_productP IP SP).
Local Notation NP := (inner_norm PP).
Local Notation GP := (inner_norm_real_norm PP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation J := (@product_first_injection_hom R X R^o).
Local Notation Jt := (@product_second_injection_hom R X R^o).
Local Notation e := (@coordinate_basis R m).
Local Notation T := (real_line_metric R).
Local Notation M := (real_norm_metric_space GP).
Local Notation S := (real_norm_metric_space GS).
Local Notation I := (`[0,1]%classic : set T).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation mu := (measure_restrict Leb I).
Local Notation measured := (measure_restrict_is_measure (lebesgue_scalar_is_measure R) I).
Local Notation integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (U : set X) (p : P -> R^o) (B : X -> R^o).
Local Notation V := [set z : P | U z.1].
Local Notation centre x := (fun t : T => ((x,t) : M)).
Local Notation fibre x := ((centre x) @` I).
Local Notation slice q x := (fun t : T => q ((x,t) : P)).

Local Lemma centre_continuous x : continuous (centre x).
Proof.
apply: (@metric_fixed_lipschitz_continuous R T M _ 1 ler01)=> u v.
rewrite mul1r real_norm_metric_distanceE real_line_metric_distanceE.
have same : ((x,u) : P)-(x,v)=Jt (u-v).
  change ((x-x,u-v)=(0,u-v)).
  by rewrite subrr.
rewrite same (@product_second_injection_norm R X R^o _ _ IP SP).
by rewrite scalar_inner_normE.
Qed.

Local Lemma on_fibre x z : U x -> (fibre x) z -> V z.
Proof. by move=> Ux [t _ <-]. Qed.

Local Lemma shift_centre x y t : centre x t+J (y-x) = centre y t.
Proof.
change ((x+(y-x),t+0)=(y,t)).
by rewrite addrC subrK addr0.
Qed.

Local Lemma continuous_slice (q : P -> R^o) x :
  U x -> norm_class GP GS V q 0%N -> continuous (fun t : T => (q (centre x t) : T)).
Proof.
move=> Ux hq t.
have Cq := @norm_class_zero_continuous_at R P R^o NP NS GP GS V q (centre x t)
  ((norm_class_zeroP GP GS V q).1 hq) Ux.
have line := @scalar_norm_real_identity_continuous R (q (centre x t)).
have h := @continuous_comp T M S (centre x) (fun z : M => (q z : S)) t
  (@centre_continuous x t) Cq.
exact (@continuous_comp T S T
  (fun t : T => (q (centre x t) : S)) (fun z : S => (z : T)) t h line).
Qed.

Local Lemma averaging_mass : mu setT=(1:R)%:E.
Proof. by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 ?subr0. Qed.

Local Lemma averaging_domain : measure_almost_everywhere mu I.
Proof. exact: (@measure_restrict_almost_everywhere_set R T Leb (lebesgue_scalar_is_measure R) I). Qed.

Theorem mk2_10_5_differentiated_scalar_average :
  norm_class_all_orders GP GS V p ->
  (forall x, U x -> integral (slice p x) (B x)) ->
  exists q : seq 'I_m -> P -> R^o,
    q [::]=p /\ (forall w, norm_class_all_orders GP GS V (q w)) /\
    (forall j, norm_class GX (inner_norm_real_norm SP) U B j) /\
    (forall t w x, U x -> q w (centre x t) =
       regularity_partial SP U (fun y => p (centre y t)) w x) /\
    forall w x, U x -> integral (slice (q w) x) (regularity_partial SP U B w x).
Proof.
move=> smooth averages.
have [q [L [nil_q [class_q [actual eval]]]]] := @mk2_10_5_joint_base_partial_fields R m V p smooth.
have finite_averages w x : exists b, U x -> integral (slice (q w) x) b.
  case: (pselect (U x))=> [Ux|outside]; last by exists 0.
  have [b [_ integ]] := @sobolev_continuous_segment_scalar_integral R (slice (q w) x)
    (@continuous_slice (q w) x Ux (class_q w 0%N)).
  by exists b.
have choices w : exists f : X -> R^o, forall x, U x -> integral (slice (q w) x) (f x).
  have [f selected] := choice (finite_averages w).
  by exists f.
have [raw raw_average] := choice choices.
pose f w := if w is [::] then B else raw w.
have f_average w x : U x -> integral (slice (q w) x) (f w x).
  case: w=> [|i w] Ux.
  - rewrite nil_q; exact: averages x Ux.
  exact: raw_average (i::w) x Ux.
have J_norm h : NP (J h)=NX h := @product_first_injection_norm R X R^o _ _ IP SP h.
have actual_at x w t : I t -> U x ->
    (fibre x) (centre x t) /\ has_norm_differential NP NS V (q w) (centre x t) (L w (centre x t)).
  move=> tI Ux; split; first by exists t.
  exact (actual w (centre x t) Ux).
have local_interior x : U x -> norm_domain_interior NX U x.
  move=> Ux.
  have [r [r0 all_in]] := norm_differential_interior (actual [::] (centre x 0) Ux).
  exists r; split=> // h small.
  have bound : NP (J h) < r by rewrite J_norm.
  exact: all_in (J h) bound.
pose slices t w x := q w (centre x t).
pose D_slices t w x := hom_comp (L w (centre x t)) J.
have slice_actual t w x : U x -> has_norm_differential NX NS U (slices t w) x (D_slices t w x).
  move=> Ux.
  have [at_point [c [c0 linear_bound]] remainder] := actual w (centre x t) Ux.
  split; first exact (local_interior x Ux).
  - exists c; split; first exact c0.
    by move=> h; rewrite /D_slices hom_compE -J_norm; exact: linear_bound.
  move=> eps eps0; have [d [d0 estimate]] := remainder eps eps0.
  exists d; split; first exact d0.
  move=> h next small.
  have eq_point : centre x t + J h = centre (x+h) t.
    have sub : (x+h)-x=h by rewrite (addrC x h) addrK.
    by rewrite -(shift_centre x (x+h) t) sub.
  have in_domain : V (centre x t + J h) by rewrite eq_point.
  have sh : NP (J h) < d by rewrite J_norm.
  by move: (estimate (J h) in_domain sh); rewrite eq_point J_norm /slices /D_slices hom_compE.
have classical_slice t w : norm_class_zero NX NS U (slices t w).
  exact: (@norm_everywhere_differentiable_class_zero R X R^o NX NS GS U _ _ (slice_actual t w)).
have slice_field t w : norm_field_continuous NX NS U (D_slices t w).
  apply: mk2_10_5_averaged_coordinate_field_continuity=> i.
  apply: norm_class_zero_domain_agreement _ (classical_slice t (i::w))=> x Ux.
  by rewrite /D_slices /slices hom_compE eval.
have slice_partials t w x : U x -> slices t w x =
    regularity_partial SP U (fun y => p (centre y t)) w x.
  move=> Ux.
  have continuous_slices z : norm_class_zero NX (inner_norm SP) U (slices t z).
    rewrite (funext (@scalar_inner_normE R)); exact: classical_slice t z.
  have differential_slices z :
      (forall a, U a -> has_norm_differential NX (inner_norm SP) U (slices t z) a (D_slices t z a)) /\
      norm_field_continuous NX (inner_norm SP) U (D_slices t z) /\
      forall a i, U a -> D_slices t z a (e i) = slices t (i::z) a.
    rewrite (funext (@scalar_inner_normE R)); split; first exact (slice_actual t z).
    split; first exact: slice_field t z.
    by move=> a i _; rewrite /D_slices /slices hom_compE eval.
  have [_ equals] := @mk2_10_5_averaged_words_are_partials R m U (slices t) (D_slices t) (size w)
    (fun z _ => continuous_slices z) (fun z _ => differential_slices z).
  rewrite -nil_q; symmetry; exact: equals w x (leqnn _) Ux.
have compact_fibre x : compact (fibre x).
  exact: continuous_compact (continuous_subspaceT (@centre_continuous x)) (@segment_compact R 0 1).
have shifted_average w x y : U y -> integral (fun t : T => q w (centre x t+J (y-x))) (f w y).
  move=> Uy.
  have identification : (fun t : T => q w (centre x t+J (y-x))) = slice (q w) y.
    by apply: funext=> t; rewrite (shift_centre x y t).
  by rewrite identification; exact: f_average w y Uy.
have continuous_f w : norm_class_zero NX NS U (f w).
  move=> x Ux; split; first exact (local_interior x Ux).
  refine (@mk2_10_5_scalar_average_joint_continuity R X P T NX NP GP mu U V x
    (fibre x) (q w) (centre x) J (f w) measured averaging_mass Ux
    ((norm_class_zeroP GP GS V (q w)).1 (class_q w 0%N)) (compact_fibre x)
    (fun z hz => @on_fibre x z Ux hz) J_norm _ _ _).
  - apply: (@measure_almost_everywhere_mono R T mu measured I _ _ averaging_domain)=> t inside.
    by exists t.
  - by move=> y t Uy _; rewrite shift_centre.
  exact: shifted_average w x.
have derivative_choices w x : exists D : Hom X R^o, U x ->
    has_norm_differential NX NS U (f w) x D /\
    forall i, D (e i)=f (i::w) x.
  case: (pselect (U x))=> [Ux|outside]; last by exists 0.
  have coord_integral i : integral (fun t : T => hom_comp (L w (centre x t)) J (e i)) (f (i::w) x).
    have same : (fun t : T => hom_comp (L w (centre x t)) J (e i)) = slice (q (i::w)) x.
      by apply: funext=> t; rewrite hom_compE eval.
    rewrite same; exact: f_average (i::w) x Ux.
  have [D [bounded [coord differentiate]]] :=
    @mk2_10_5_average_of_coordinate_differentials R m T mu
      (fun t => hom_comp (L w (centre x t)) J) (fun i => f (i::w) x) measured
      coord_integral.
  exists D=> _; split; last exact coord.
  refine (@mk2_10_5_scalar_average_joint_differential R X P T NX NP GP mu U V x
    (fibre x) (q w) (centre x) J (fun t => L w (centre x t)) (f w) D measured averaging_mass
    Ux (local_interior x Ux) bounded (class_q w 1%N) (compact_fibre x) (fun z hz => @on_fibre x z Ux hz) J_norm _ _ _).
  - apply: (@measure_almost_everywhere_mono R T mu measured I _ _ averaging_domain)=> t within.
    exact: (@actual_at x w t within Ux).
  - exact: shifted_average w x.
  move=> h.
  have same : (fun t : T => L w (centre x t) (J h)) = (fun t : T => hom_comp (L w (centre x t)) J h).
    by apply: funext=> t; rewrite hom_compE.
  by rewrite same; exact: differentiate h.
have fields w : exists D : X -> Hom X R^o, forall x, U x ->
    has_norm_differential NX NS U (f w) x (D x) /\
    forall i, D x (e i)=f (i::w) x.
  have [D chosen] := choice (derivative_choices w).
  by exists D.
have [D D_actual] := choice fields.
have continuous_D w : norm_field_continuous NX NS U (D w).
  apply: mk2_10_5_averaged_coordinate_field_continuity=> i.
  apply: norm_class_zero_domain_agreement _ (continuous_f (i::w))=> x Ux.
  exact: esym ((D_actual w x Ux).2 i).
have all_f j : norm_class GX (inner_norm_real_norm SP) U (f [::]) j /\
    forall w x, (size w <= j)%N -> U x -> regularity_partial SP U (f [::]) w x = f w x.
  apply: (@mk2_10_5_averaged_words_are_partials R m U f D j).
  - by move=> w _; rewrite (funext (@scalar_inner_normE R)); exact: continuous_f w.
  move=> w _; rewrite (funext (@scalar_inner_normE R)); split.
  + by move=> x Ux; exact (D_actual w x Ux).1.
  split; first exact: continuous_D w.
  by move=> x i Ux; exact ((D_actual w x Ux).2 i).
exists q; split; first exact nil_q.
split; first exact class_q.
split; first by move=> j; exact: (all_f j).1.
split; first exact: slice_partials.
move=> w x Ux.
change (integral (slice (q w) x) (regularity_partial SP U (f [::]) w x)).
by rewrite ((all_f (size w)).2 w x (leqnn _) Ux); exact: f_average.
Qed.

End DecayJetDifferentiatedAverage.
