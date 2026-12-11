(** Federer (1969), 4.1.28, p. 385:
    the actual support image of a compact
    characteristic source is compact, Hausdorff measurable
    and finitely rectifiable. Its original source
    length is integer at every point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanClosedSupportTubeNorm
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness InnerNormTopologyAdapters
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct ExteriorGrading
  FiniteExteriorPowers ExteriorNorm ExteriorFrameUnitNorm CurrentCoefficientNorms
  CompactSupportFunctionUP CompactSummableMultivectors CompactSummableMultivectorAmbient
  SmoothCompactSet EuclideanCompactLebesgueData EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  RectifiableSetUP RectifiableElementary EuclideanLipschitzRectifiableImage
  FiniteMeasureRectifiableImages HausdorffMeasure HausdorffClosedCoverAgreement
  BorelRegularMeasureUP TopologicalBorel MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic CharacteristicFunctionUP CharacteristicFunctionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CharacteristicAreaCarrier.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation IY := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable A : smooth_compact_set hNX Full.
Variable xi : @compact_summable_multivector_space R h2 m m Full hFull.
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m Full hFull xi).
Local Notation K := (@compact_summable_multivector_ambient_support R h2 m m Full hFull xi).
Hypothesis hRaw : forall x, raw x=@CharacteristicFunction.value R X (smooth_compact_carrier A) x*:
  e_lambda (@coordinate_basis R m) (ord_tuple m).

(** Source for [unsigned_characteristic_ambient_support]: the literal
    field support remains inside the original compact
    parameter set, supporting 4.1.28, p. 385. *)
Lemma unsigned_characteristic_ambient_support : K `<=` smooth_compact_carrier A.
Proof.
apply: (@real_function_support_in_closed_set R (real_norm_metric_space hNX)
  (fun x => @current_vector_mass R h2 m m (raw x)) (smooth_compact_carrier A)).
- exact: compact_closed (@metric_hausdorff R (real_norm_metric_space hNX)) (smooth_compact_is_compact A).
- move=> x hx; rewrite (@hRaw x)
    (characteristic_off_set (@CharacteristicFunction.laws R X (smooth_compact_carrier A)) hx) scale0r.
  exact: real_seminorm_zero (@current_vector_mass_real_norm R h2 m m).1.
Qed.

(** Source for [unsigned_characteristic_source_integer]: the original
    unsigned source has Euclidean length zero or one,
    including critical parameters and dimension zero,
    as used in 4.1.28, p. 385. *)
Lemma unsigned_characteristic_source_integer :
  measure_almost_everywhere (@euclidean_lebesgue_measure R m) [set x | exists q : nat,
    exterior_norm h2 (@euclidean_inner_productP R m) (raw x)=q%:R].
Proof.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R m) _
  (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R m)))=> x _.
change (exists q : nat, exterior_norm h2 (@euclidean_inner_productP R m) (raw x) = q%:R).
rewrite (@hRaw x); case: (pselect (smooth_compact_carrier A x))=> hx.
- exists 1%N; by rewrite (characteristic_on_set
    (@CharacteristicFunction.laws R X (smooth_compact_carrier A)) hx) scale1r
    (@euclidean_top_product_unit_norm R h2 m).
- exists 0%N; by rewrite (characteristic_off_set
    (@CharacteristicFunction.laws R X (smooth_compact_carrier A)) hx) scale0r exterior_norm_zero.
Qed.

Variable f : X -> Y.
Hypothesis hLip : @is_metric_lipschitz R IX IY setT f.
Variable U : set Y.
Hypothesis hImage : forall x, smooth_compact_carrier A x -> U (f x).
Local Notation W := (f @` K).
Local Notation H := (@hausdorff_measure R IY m).

(** Source for [unsigned_characteristic_area_carrier]: the actual
    image of the actual source support has the
    original finite-Hausdorff rectifiability and lies in U,
    supporting condition (4) in 4.1.28, p. 385. *)
Theorem unsigned_characteristic_area_carrier :
  @compact (real_norm_metric_space hNY) W /\
  measure_measurable H W /\ @is_measure_m_rectifiable R IY H m W /\ W `<=` U.
Proof.
have [hK [_ _]] := @compact_summable_multivector_ambient_support_laws R h2 m m Full hFull xi.
pose KFull := @Build_smooth_compact_set R X NX hNX Full K (fun _ _ => Logic.I) hK.
have hKInner : @compact IX K :=
  (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) K).2 hK.
have hContinuous := @metric_local_lipschitz_continuous_whole R IX IY f
  (@metric_lipschitz_is_local R IX IY setT f hLip).
have hWInner : @compact IY W := continuous_compact (continuous_subspaceT hContinuous) hKInner.
have hWNorm : @compact (real_norm_metric_space hNY) W :=
  (@inner_norm_compact_topology_iff R Y (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) W).1 hWInner.
have hH := @hausdorff_measure_is_measure R IY m.
have hMeas : measure_measurable H W := @borel_regular_borel_measurable R IY H hH
  (@hausdorff_measure_borel_regular R IY m) W
  (closed_borel_set (compact_closed (@metric_hausdorff R IY) hWInner)).
have hId : @is_metric_lipschitz R IX IX K (fun x => x).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01; by move=> x y _ _; rewrite mul1r.
have hKRect : @is_m_rectifiable R IX m K.
  have h := @euclidean_lipschitz_bounded_image_rectifiable R m IX K (fun x => x)
    (@euclidean_smooth_compact_bounded R m Full KFull) hId.
  by rewrite image_id in h.
have hKMeasureRect : @is_measure_m_rectifiable R IX (@hausdorff_measure R IX m) m K.
  split.
  - split; first exact: hausdorff_measure_is_measure.
    exists K; split; first exact: rectifiable_countably_rectifiable hKRect.
    rewrite /measure_almost_included setDv; exact: measure_empty (@hausdorff_measure_is_measure R IX m).
  - rewrite (euclidean_hausdorff_spherical_lebesgue K).1.
    exact: (@euclidean_smooth_compact_lebesgue_finite R m Full KFull).
have hLipK : @is_metric_lipschitz R IX IY K f.
  have [L [hL hBound]] := hLip; exists L; split; first exact: hL.
  exact: metric_lipschitz_bound_restrict (fun _ _ => Logic.I) hBound.
have hRect := @hausdorff_measure_rectifiable_lipschitz_image R IX IY m K f hLipK hKMeasureRect.
split; first exact: hWNorm.
split; first exact: hMeas.
split; first exact: hRect.
move=> y [x hx <-]; exact: hImage x (@unsigned_characteristic_ambient_support x hx).
Qed.
End CharacteristicAreaCarrier.
