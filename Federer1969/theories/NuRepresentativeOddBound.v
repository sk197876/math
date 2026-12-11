(** Federer (1969), 4.2.26, pp. 430 and 432. An integer
    multiplicity bounded by nu/2 is bounded by floor(nu/2). *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal div topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric NormDifferentialUP HilbertFormCompactness
  CurrentSpaces CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureAlmostUP
  MeasureAlmostBasic BorelRegularMeasureUP
  NuRepresentativeDefinition NuRepresentativeDensityBound
  NuRepresentativeHausdorffAmplitude.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_representative_odd_bound]: Federer 4.2.26,
    p. 432, the strict integer gap for odd moduli. *)
Lemma nu_representative_odd_bound (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    k (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  (0 < k)%N -> @nu_representative R h2 n U hU (k.*2.+1) m T ->
  forall A, (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT A <=
    (k%:R : R)%:E * @hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m A)%E.
Proof.
move=> hk hRep A.
pose X := R_n R n.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose H := @hausdorff_measure R IT m.
have [K [a [hFinite [hOff [hV _]]]]] :=
  @nu_rectifiable_integer_amplitude R h2 n m U hU T hT hRep.1.
have hH := @hausdorff_measure_is_measure R IT m.
pose c := (k.*2.+1)%:R / (2 : R).
have hc : 0 <= c by rewrite /c divr_ge0 ?ler0n.
have hBound := @nu_representative_bound R h2 n U hU (k.*2.+1) m T hRep hT.
rewrite hV in hBound.
have hOff' x : ~K x -> ((a x)%:R : R) = 0 by move=> hx; rewrite hOff.
have hSome := @nu_density_bound_from_measure R X H hH
  (fun x => (a x)%:R) c K hFinite hOff' hc (fun i => ler0n R (a i)) hBound.
have eSucc i : (i.+1%:R : R) = i%:R + 1.
  by rewrite -[i.+1]addn1 natrD.
have hGap : c < k.+1%:R.
  rewrite /c (eSucc k.*2) (eSucc k) -[k.*2]addnn natrD.
  rewrite ltr_pdivrMr; last by rewrite ltr0n.
  lra.
have eA := congr1 (fun g => g A) hV.
rewrite eA.
apply: (@nu_density_bound_from_ae R X H hH (fun x => (a x)%:R)
  (k%:R) _ _ _ A).
- exact: borel_regular_is_regular hH (@hausdorff_measure_borel_regular R IT m).
- by rewrite ltr0n.
apply: (measure_almost_everywhere_mono hH _ hSome)=> x hx.
change (is_true (((a x)%:R : R) <= k%:R)).
rewrite ler_nat -ltnS -(@ltr_nat R).
exact: le_lt_trans hx hGap.
Qed.
