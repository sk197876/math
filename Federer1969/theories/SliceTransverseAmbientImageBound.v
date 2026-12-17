(** Federer (1969), 4.3.11, p. 449: if Phi is the forward
    coordinate map, its image variation has the original
    Lipschitz bound of 4.1.14, p. 371, with a constant
    differential majorant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormClassZeroArithmetic NormOpenDomainLaws NormDifferentialLipschitzBound HomSpaceTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentDomain CurrentMapDifferential CurrentProperSupportDomain CurrentMassSealed FlatCurrentsUP
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentFlatLipschitzMajorantVariation CurrentCompactMajorantApproximationUP
  CurrentFlatLipschitzPushforwardSealed CurrentDilation SummableRealFunctionUP
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward MeasureDensity MeasureScaleIntegral
  RadonBorelRegularity BorelRegularMeasureUP EuclideanLebesgueDimensions LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AmbientImageBound.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables A B m : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a := (@current_space R h2 a (Full a) (hFull a) m).
Local Notation Rep a := (@is_integration_representable_current R h2 a m (Full a) (hFull a)).
Local Notation Mass a := (@CurrentMass.value R h2 a m (Full a) (hFull a)).
Local Notation G a T hT := (@CurrentOpenAmbientVariation.value R h2 a m (Full a) (hFull a) T hT).
Variables (F : E A->E B) (DF : E A->Hom (E A) (E B)).
Hypotheses (hF : is_norm_class_one_field (NX A) (NX B) (Full A) F DF)
  (hLocal : @is_locally_metric_lipschitz R (XT A) (XT B) (Full A) F).
Variable L : R.
Hypotheses (hL : 0<L) (hBound : forall x y, NX B (F x-F y)<=L*NX A (x-y)).
Variables (T : C A) (hT : @is_flat_current R h2 A m (Full A) (hFull A) T).
Hypothesis hTM : (Mass A T< +oo)%E.
Local Notation hImage := (fun (_ : E A) (_:True)=>Logic.I).
Local Notation P := (@CurrentFlatLipschitzPushforward.value R h2 A B m
  (Full A) (Full B) (hFull A) (hFull B) F hImage hLocal T hT).

(** Source for [slice_transverse_ambient_image_bound]: the
    inequality for the actual chart image used in Federer
    4.3.11, p. 449, with a constant bound on D Phi. *)
Theorem slice_transverse_ambient_image_bound :
  exists hP : Rep B P, forall (hS : Rep A T) (D0 : set (XT B)),
    (G B P hP D0<=(L^+m)%:E*G A T hS (F @^-1` D0))%E.
Proof.
have hSigma := @norm_class_zero_constant R (E A) R^o (NX A) (fun t:R^o=>`|t|)
  (@scalar_absolute_value_norm R) (Full A) L (hFull A).
have hMajor : @is_current_ae_differential_majorant R A B (Full A) F (fun _=>L).
  apply: (@measure_almost_everywhere_mono R (E A) (@euclidean_lebesgue_measure R A)
    (euclidean_lebesgue_is_measure R A) _ _ _ (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R A))).
  move=> x _ _.
  have h := @norm_class_one_differential R (E A) (E B) (NX A) (NX B) (Full A) F DF hF x Logic.I.
  exists (DF x); split; first exact: h.
  apply: hom_operator_norm_least; first exact: ltW hL.
  exact: (@norm_differential_global_lipschitz_bound R (E A) (E B) (NX A) (NX B) (hNX A) (hNX B)
    F x (DF x) L h hBound).
have [_ [hP hVar]] := @current_flat_lipschitz_majorant_variation R h2 A B m
  (Full A) (Full B) (hFull A) (hFull B) F hImage hLocal T hT hTM (fun _=>L) hSigma hMajor.
exists hP=> hS D0.
pose mu := @NormalisedCurrent.measure R h2 A m (Full A) (hFull A) T hS.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 A m (Full A) (hFull A) T hS).
have hm := distribution_representation_measure hBase.
have hr := borel_regular_is_regular hm (radon_borel_regular hm (distribution_representation_radon hBase)).
have hDensity := @current_dilation_constant_density R (current_domain R A (Full A)) mu hm
  (L^+m) hr (exprn_gt0 m hL).
rewrite !current_open_ambient_variation_actual /measure_pushforward.
apply: (le_trans (hVar hS hP _) _).
change (is_true ((measure_with_density mu (real_total_integrand
    (fun _ : current_domain R A (Full A) => (L^+m)%R))
    (@current_map_on_domain R A B (Full A) (Full B) F hImage @^-1`
      (set_val @^-1` D0)))<=(L^+m)%:E*mu (set_val @^-1` (F @^-1` D0)))%E).
by rewrite hDensity /measure_scale.
Qed.
End AmbientImageBound.
