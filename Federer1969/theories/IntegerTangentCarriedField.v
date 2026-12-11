(** Federer (1969), 4.1.28, p. 386:
    pass from the original partial density on
    H^m restricted to B to its literal
    total zero extension. Its nonzero locus
    differs from B only by a null set,
    so the actual tangent measure is unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCarrierTotalField CurrentCarriedAmbientDensityVariation
  ModuleQuotient Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm AssociatedSubspace AlternatingPairing
  CurrentCoefficientNorms CurrentSpaces SmoothCompactSet CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP RectifiableSetUP HausdorffMeasure
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureNullModification MeasureRestriction
  MeasurableFunctionUP MeasurableGraphEquivalence RestrictedFunctionMeasurability
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialZeroExtensionLaws
  MeasureLpMembershipUP MeasureLpNorm MeasureLoneNormIntegralGeneral
  TotalVectorNormIntegrability MeasureIntegralUP MeasureIntegralGraphEquivalence
  RestrictedIntegralIdentity SummableRealFunctionUP TotalScalarCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CarriedIntegerField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variable B : set X.
Hypothesis hB : measure_measurable H B.
Hypothesis hRectB : @is_measure_m_rectifiable R IT H m B.
Hypothesis hBK : B `<=` smooth_compact_carrier K.
Variable g : X -> real_norm_metric_space hVN.
Local Notation gamma := (measure_restrict H B).
Local Notation hGamma := (measure_restrict_is_measure hH B).
Hypothesis hLp : is_measure_lp_function gamma 1%R (partial_function_total g).
Variable T : @current_space R h2 n U hU m.
Hypothesis hAction : forall phi : @current_test_space R h2 n U hU m,
  is_measure_integral gamma (real_total_integrand
    (fun x => pairing (g x) (@current_test_value R h2 n U hU m phi x)))
    (@current_value R h2 n U hU m T phi)%:E.
Hypothesis hGeometry : measure_almost_everywhere_on H B [set x |
  exists q : nat, simple (g x) /\ (0<q)%N /\ EN (g x)=q%:R /\
    measure_approximate_tangent_cone hNX gamma m x=[set z | FedererSimple.T (g x) z]].

(** Source for [integer_tangent_carried_field]: the original
    summable carrier in (4) gives exactly the
    total compact simple tangent field needed by
    the chart decomposition, 4.1.28, p. 386.
    No new geometric or representation premise is added. *)
Theorem integer_tangent_carried_field :
  exists xi : X -> V,
    @is_current_rectifiable_field R h2 n m U K xi /\
    @is_current_rectifiable_source R h2 n m U hU xi T /\
    measure_almost_everywhere_on H (current_rectifiable_field_locus xi)
      [set x | exists q : nat, exterior_norm (euclidean_two_nonzero R)
        (@euclidean_inner_productP R n) (xi x)=q%:R] /\
    forall x, xi x=if pselect (B x) then (g x : V) else 0.
Proof.
have [xi [hOn [hOff [hXiLp hTransport]]]] :=
  @current_carrier_total_field R h2 n m H hH B hB g hLp.
pose W := current_rectifiable_field_locus xi.
have hWB : W `<=` B.
  move=> x hx; apply: contrapT=> hNot.
  change (is_true (xi x != 0)) in hx.
  by rewrite (hOff x hNot) eqxx in hx.
have hMeas := hXiLp.2.1.1.
have [b hIntegral] := @current_total_lone_mass_summable R h2 n m H hH xi hXiLp.
have hNull : H (B `\` W)=0%E.
  apply: (measure_null_subset hH _ hGeometry)=> x [hBX hNotW].
  split; first exact: hBX.
  move=> [q [_ [hQ [hLength _]]]].
  have hZero : g x=0.
    have hXiZero : xi x=0.
      case: (eqVneq (xi x) 0)=> [hZero|hNonzero]; first exact: hZero.
      exact: False_ind _ (hNotW hNonzero).
    by rewrite -(hOn x hBX).
  have hPositive : 0<(q%:R : R) by rewrite ltr0n.
  have hQZero : (q%:R : R)=0 by rewrite -hLength hZero exterior_norm_zero.
  by rewrite hQZero ltxx in hPositive.
have hMeasures : measure_restrict H W=gamma.
  apply: funext=> A; apply: (@measure_null_modification_value R X H hH
    (W `&` A) (B `&` A) (B `\` W) hNull)=> x hNot.
  split.
  - move=> [hWX hAX]; split; first exact: hWB x hWX; exact: hAX.
  - move=> [hBX hAX]; split; last exact: hAX.
    apply: contrapT=> hNotW; exact: hNot (conj hBX hNotW).
have hRectW : @is_measure_m_rectifiable R IT H m W.
  split.
  - split; first exact: hRectB.1.1.
    have [S [hS hBS]] := hRectB.1.2.
    exists S; split; first exact: hS.
    apply: (measure_null_subset hH _ hBS)=> x [hWX hNotS].
    split; first exact: hWB x hWX; exact: hNotS.
  - exact: le_lt_trans (measure_mono hH hWB) hRectB.2.
have hEN : forall v : V, EN v=exterior_norm (euclidean_two_nonzero R)
    (@euclidean_inner_productP R n) v.
  have hSame : h2=euclidean_two_nonzero R := Prop_irrelevance _ _.
  by rewrite -hSame.
have hTangent : measure_almost_everywhere_on H W [set x |
    simple (xi x) /\ measure_approximate_tangent_cone hNX (measure_restrict H W) m x=
      [set z | FedererSimple.T (xi x) z]].
  apply: (measure_null_subset hH _ hGeometry)=> x [hWX hNot].
  split; first exact: hWB x hWX.
  move=> [q [hSimple [_ [_ hTangent]]]]; apply: hNot.
  split.
  - by rewrite (hOn x (hWB x hWX)).
  - by rewrite (hOn x (hWB x hWX)) hMeasures.
have hInteger : measure_almost_everywhere_on H W [set x | exists q : nat,
    exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n) (xi x)=q%:R].
  apply: (measure_null_subset hH _ hGeometry)=> x [hWX hNot].
  split; first exact: hWB x hWX.
  move=> [q [_ [_ [hLength _]]]]; apply: hNot; exists q.
  by rewrite (hOn x (hWB x hWX)) -hEN.
have hXi : @is_current_rectifiable_field R h2 n m U K xi.
  constructor.
  - exact: hMeas.
  - by exists b.
  - move=> x hNot; apply: hOff=> hBX; exact: hNot (@hBK x hBX).
  - exact: hRectW.
  - exact: hTangent.
have hSource : @is_current_rectifiable_source R h2 n m U hU xi T.
  move=> phi.
  pose k := fun (x : X) (v : V) => pairing v (@current_test_value R h2 n U hU m phi x).
  have hPairZero (x : X) : k x 0 = 0 := bil0l (@pairing_bilinear R X R^o m) _.
  exact ((hTransport k hPairZero _).1 (hAction phi)).
exists xi; split; first exact: hXi.
split; first exact: hSource.
split; first exact: hInteger.
move=> x; case: (pselect (B x))=> hx.
- exact: hOn x hx.
- exact: hOff x hx.
Qed.
End CarriedIntegerField.
