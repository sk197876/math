(** Federer (1969), 4.2.26, p. 430. The integer metric amplitude
    permits rounding a slightly enlarged representative bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal div topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric NormDifferentialUP HilbertFormCompactness
  CurrentSpaces CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureDensity BorelRegularMeasureUP
  HausdorffMeasure HausdorffClosedCoverAgreement SummableRealFunctionUP
  NuRepresentativeDefinition
  NuRepresentativeDensityBound NuRepresentativeHausdorffAmplitude.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_representative_bound_round]: the density
    condition in Federer 4.2.26, p. 430, in terms of actual
    variation and the integer amplitudes in 4.1.28. *)
Lemma nu_representative_bound_round (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    nu (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) k :
  let H := @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m in
  (0 < nu)%N -> @is_rectifiable_current R h2 n U hU m T ->
  0 <= k -> k < ((nu %/ 2).+1)%:R ->
  (forall A, (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT A <=
    k%:E * H A)%E) ->
  @nu_representative R h2 n U hU nu m T.
Proof.
move=> H hNu hRect hk hGap hBound.
pose X := R_n R n.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
have [K [a [hFinite [hOff [hV _]]]]] :=
  @nu_rectifiable_integer_amplitude R h2 n m U hU T hT hRect.
have hH := @hausdorff_measure_is_measure R IT m.
rewrite hV in hBound.
have hOff' x : ~K x -> ((a x)%:R : R) = 0 by move=> hx; rewrite hOff.
have hSome := @nu_density_bound_from_measure R X H hH
  (fun x => (a x)%:R) k K hFinite hOff' hk (fun i => ler0n R (a i)) hBound.
have hc : 0 < (nu%:R / 2 : R) by rewrite divr_gt0 ?ltr0n.
have hDiv : ((nu %/ 2)%N%:R : R) <= nu%:R / 2.
  have e := congr1 (fun t : nat => (t%:R : R)) (divn_eq nu 2).
  rewrite natrD natrM in e.
  rewrite ler_pdivlMr ?ltr0n //.
  by rewrite e lerDl ler0n.
split=> //; exists hT=> A.
rewrite hV.
apply: (@nu_density_bound_from_ae R X H hH (fun x => (a x)%:R)
  (nu%:R / 2) _ hc _ A).
  exact: borel_regular_is_regular hH (@hausdorff_measure_borel_regular R IT m).
apply: (measure_almost_everywhere_mono hH _ hSome)=> x hx.
apply: le_trans hDiv.
rewrite ler_nat -ltnS -(@ltr_nat R).
exact: le_lt_trans hx hGap.
Qed.
