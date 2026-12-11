(** Federer (1969), 4.1.31(2), pp.389–390:
    the actual characteristic top current is
    the Euclidean fundamental current on every
    open set contained in its carrier.
    This is equality of original test actions,
    so no assertion about the carrier boundary
    or its perimeter is needed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers AlternatingForms
  AlternatingPairing CurrentSpaces CurrentSupportGeometry CurrentSupportAgreement
  CurrentOpenRestriction CurrentOpenConstantDensity CurrentCharacteristicDensity
  EuclideanCharacteristicCurrent EuclideanFundamentalCurrent
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  CurrentTestSupportValueZero CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness SummableRealFunctionUP
  NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CharacteristicInteriorAgreement.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Variable Z : set X.
Hypothesis hZ : forall x,Z x->norm_domain_interior NX Z x.
Variable A : set X.
Hypothesis hA : measure_measurable (@euclidean_lebesgue_measure R m) A.
Local Notation restriction := (@current_open_restriction R h2 m m Z Full
  hZ hFull (fun _ _=>Logic.I)).
Local Notation J := (restriction (@euclidean_characteristic_current R h2 m A hA)).
Local Notation E := (@euclidean_fundamental_current_open R h2 m Z hZ).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).

(** Source for [current_characteristic_interior_test_agreement]:
    each original test supported in D
    has the same characteristic and fundamental
    action. A need only be measurable;
    D need only lie in A.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem current_characteristic_interior_test_agreement
    (D : set X) (hDA : D `<=` A)
    (phi : @current_test_space R h2 m Z hZ m)
    (hPhi : @current_test_support R h2 m m Z hZ phi `<=` D) :
  @current_value R h2 m Z hZ m J phi=
    @current_value R h2 m Z hZ m E phi.
Proof.
pose extension := @current_open_test_extension R h2 m m Z Full
  hZ hFull (fun _ _=>Logic.I).
pose ev := @current_test_value R h2 m Z hZ m.
have hJ := @current_characteristic_density_action R h2 m m
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) A hA top (extension phi).
have hE := @euclidean_fundamental_current_action R h2 m (extension phi).
have hJFunction :
    (fun x=>pairing (@CharacteristicFunction.value R X A x*:top)
      (@current_test_value R h2 m Full hFull m (extension phi) x))=
    (fun x=>pairing top (ev phi x)).
  apply: funext=> x; rewrite current_open_test_extension_values.
  case: (pselect (A x))=> [hx|hx].
  - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X A) hx) scale1r.
  - have hOutside : ~D x by move=> h; exact: hx (@hDA x h).
    have hZero : ev phi x=0 :=
      @current_test_value_outside_support_bound R h2 m m Z hZ phi D hPhi x hOutside.
    change (pairing (@CharacteristicFunction.value R X A x*:top) (ev phi x)
      = pairing top (ev phi x)).
    by rewrite hZero !(bil0r (@pairing_bilinear R X R^o m)).
have hEFunction :
    (fun x=>pairing top (@current_test_value R h2 m Full hFull m (extension phi) x))=
    (fun x=>pairing top (ev phi x)).
  apply: funext=> x; by rewrite current_open_test_extension_values.
rewrite hJFunction in hJ; rewrite hEFunction in hE.
rewrite euclidean_fundamental_current_open_restriction
  !current_open_restriction_evaluation.
exact: EFin_inj (measure_integral_unique hJ hE).
Qed.

(** Source for [current_characteristic_interior_support_agreement]:
    the corresponding difference support is
    outside the same original open D,
    as used before chart recovery in
    Federer 4.1.31(2), p.390. *)
Theorem current_characteristic_interior_support_agreement
    (D : set X) (hD : @open XT D) (hDA : D `<=` A) :
  @current_support R h2 m Z hZ m (J-E) `<=` Z `\` D.
Proof.
apply: (@current_support_difference_agreement R h2 m m Z hZ J E D hD).
exact: current_characteristic_interior_test_agreement hDA.
Qed.
End CharacteristicInteriorAgreement.
