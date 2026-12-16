(** MK2, Lemma 6.14, p. 20. Construct the actual averaged form
    and subtract the Hessian at the comparison gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison
  BorelFunctionUP RealMetricBackground MetricProductBackground
  LebesgueScalarMeasure BorelRegularMeasureUP TopologicalBorel IntervalBumpFunctions MeasureUP MeasureRestriction MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm.
From MK2 Require Import HessianRemainder.
From MK2 Require Import EnergyHessianAverageFamily.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHessianRemainder.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation B := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation W := (inner_metric_space hH).
Local Notation P := (metric_product W W).
Local Notation I := [set t : T | (t : R) \in `[0,1]].
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation mu := (measure_restrict Leb I).
Local Notation hm := (measure_restrict_is_measure hLeb I).
Local Notation Sub g a := (is_measure_subset_integral Leb I (real_total_integrand g) a%:E).

Theorem mk2_6_14_borel_hessian_remainder (dF : H -> Hom H R^o) (Hess : H -> B) M Lambda :
  0 <= M -> 0 <= Lambda ->
  (forall z, (op (Hess z) <= M%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (Lambda*N (z-z'))%:E)%E) ->
  (forall w, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) /\
    forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  exists A : P -> B,
    (forall s t, is_borel_function (fun p : P => (elliptic_form_value (A p) s t : T))) /\
    (forall p, (op (A p) <= M%:E)%E) /\
    (forall u v w : W, (op (A (u,v-u)-Hess w)%R <= (Lambda*(N (v-w)+N (u-w))/2)%:E)%E) /\
    forall u v : W, forall t,
      dF v t-dF u t = elliptic_form_value (A (u,v-u)) t (v-u).
Proof.
move=> hM0 hLam hMax hLip hD.
have hLow z v : (-M)*(N v)^+2 <= elliptic_form_value (Hess z) v v.
  have h := @elliptic_form_value_bound R H N hN (Hess z) M (hMax z) v v.
  move: h; rewrite ler_norml=> /andP [h _].
  by rewrite expr2 mulNr mulrA.
have [avg [hBorel [hAvgM [_ [hSeg hInt]]]]] :=
  @mk2_6_16_borel_averaged_hessian_family_with_integrals R m k dF Hess (-M) M hM0 hMax hLow hD.
exists avg; split=> //; split=> //; split.
- move=> u v w.
  pose A := (avg (u,v-u)-Hess w)%R.
  apply: (@mk2_6_14_average_hessian_bound R m k Hess u v w A Lambda hLam hLip).
  move=> /tupleP [s q]; case/tupleP: q=> t q; rewrite (tuple0 q).
  change (Sub (fun r => elliptic_form_value (Hess (r*:v+(1-r)*:u)-Hess w)%R s t)
    (elliptic_form_value A s t)).
  have hI : measure_measurable Leb I.
    change (measure_measurable Leb (`[0,1] : set T)).
    apply: (@borel_regular_borel_measurable R T Leb hLeb (@lebesgue_scalar_borel_regular R)).
    exact: (closed_borel_set (@segment_closed_real R 0 1)).
  have hVol : mu setT=(1:R)%:E.
    by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 // subr0.
  have hRest g a := @restricted_integral_zero_extension_iff R T Leb hLeb I (real_total_integrand g) a%:E hI.
  have hConst : is_measure_integral mu (real_total_integrand (fun _ : T => elliptic_form_value (Hess w) s t))
      (elliptic_form_value (Hess w) s t)%:E.
    have hi := @finite_measure_constant_integral R T mu hm 1 (elliptic_form_value (Hess w) s t) hVol.
    rewrite mulr1 in hi.
    apply: (measure_integral_graph_equivalent _ hi)=> x z.
    by rewrite real_total_integrand_graph.
  have hV := hInt (u,v-u) s t.
  have hAvg := (hRest _ _).2 hV.
  have hDiff := @real_total_integral_subtract R T mu hm _ _ _ _ hAvg hConst.
  have ePath (r : R) : u+r*:(v-u)=r*:v+(1-r)*:u.
    by rewrite scalerBr scalerBl scale1r addrCA.
  have eInt : (fun r : T => elliptic_form_value (Hess (r*:v+(1-r)*:u)-Hess w)%R s t) =
      fun r : T => elliptic_form_value (Hess (u+r*:(v-u))) s t-elliptic_form_value (Hess w) s t.
    by apply: funext=> r; rewrite -ePath elliptic_form_value_sub.
  rewrite eInt /A elliptic_form_value_sub.
  exact: (hRest _ _).1 hDiff.
move=> u v t.
have h := hSeg (u,v-u) t.
change (dF (u+(v-u)) t-dF u t = elliptic_form_value (avg (u,v-u)) t (v-u)) in h.
by rewrite [u+(v-u)]addrC subrK in h.
Qed.
End ComparisonHessianRemainder.
