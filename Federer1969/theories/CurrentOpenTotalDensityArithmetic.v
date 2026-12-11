(** Federer (1969), 4.1.28, p. 386:
    finite integer-density prefixes on an original
    open source have their literal Lebesgue actions.
    The following adapters use only scalar integral
    arithmetic and actual current linearity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  AlternatingPairing CurrentSpaces CurrentPointEvaluation CurrentOpenRestriction
  CurrentDensityAction CurrentCharacteristicDensity EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext CharacteristicFunctionSealed
  MeasureUP MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  FiniteSignedRealIntegral LatticeL1ApproximationLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OpenTotalDensityArithmetic.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.

(** Source for [current_open_total_density_action]: the
    literal total representative of an original
    partial-density action, supporting 4.1.28, p. 386. *)
Definition current_open_total_density_action (xi : X -> V) (T : C) : Prop :=
  forall phi, is_measure_integral gamma
    (real_total_integrand (fun x => pairing (xi x) (ev phi x))) (action T phi)%:E.

(** Source for [current_open_total_density_scale]: the
    original all-test integral respects signed scalar
    multiplication, 4.1.28, p. 386. *)
Lemma current_open_total_density_scale (xi : X -> V) (T : C) c :
  current_open_total_density_action xi T ->
  current_open_total_density_action (fun x => c*:xi x) (c*:T).
Proof.
move=> hT phi.
have hI := @real_total_integral_scale R X gamma hGamma
  (fun x => pairing (xi x) (ev phi x)) (action T phi) c (hT phi).
have hValues : (fun x => pairing (c*:xi x) (ev phi x))=
    (fun x => c*pairing (xi x) (ev phi x)).
  apply: funext=> x; exact: (bilZl (@pairing_bilinear R X R^o m)).
have hAction : action (c*:T) phi=c*action T phi.
  exact: (linZ (hom_linear (@current_point_evaluation R h2 n m U hU phi)) _ _).
by rewrite hValues hAction.
Qed.

(** Source for [current_open_total_density_difference]: the
    exact residual action used for the mass
    bound of each prefix, 4.1.28, p. 386. *)
Lemma current_open_total_density_difference (xi eta : X -> V) (T S : C) :
  current_open_total_density_action xi T -> current_open_total_density_action eta S ->
  current_open_total_density_action (fun x => xi x-eta x) (T-S).
Proof.
move=> hT hS phi.
have hI := real_total_integral_subtract hGamma (hT phi) (hS phi).
have hValues : (fun x => pairing (xi x-eta x) (ev phi x))=
    (fun x => pairing (xi x) (ev phi x)-pairing (eta x) (ev phi x)).
  apply: funext=> x; exact: (bilBl (@pairing_bilinear R X R^o m)).
have hAction : action (T-S) phi=action T phi-action S phi.
  exact: (linB (hom_linear (@current_point_evaluation R h2 n m U hU phi)) _ _).
by rewrite hValues hAction.
Qed.

(** Source for [current_open_total_density_finite_sum]: finite
    prefixes retain every actual original test
    and its exact Lebesgue integral, 4.1.28, p. 386. *)
Lemma current_open_total_density_finite_sum (I : finType)
    (xi : I -> X -> V) (T : I -> C) :
  (forall i, current_open_total_density_action (xi i) (T i)) ->
  current_open_total_density_action (fun x => \sum_i xi i x) (\sum_i T i).
Proof.
move=> hT phi.
have hI := @finite_signed_real_sum_integral R X I gamma hGamma (index_enum I)
  (fun i x => pairing (xi i x) (ev phi x)) (fun i => action (T i) phi)
  (fun i _ => hT i phi).
have hValues : (fun x => pairing (\sum_i xi i x) (ev phi x))=
    (fun x => \sum_i pairing (xi i x) (ev phi x)).
  apply: funext=> x; by rewrite /pairing linear_sum.
rewrite hValues current_value_finite_sum; exact: hI.
Qed.
End OpenTotalDensityArithmetic.

(** Source for [open_characteristic_total_density_action]: zero
    extension of the original open test retains
    every normalized value in the characteristic
    Lebesgue action, supporting 4.1.28, p. 386. *)
Lemma open_characteristic_total_density_action (R : realType) (h2 : (1+1:R)!=0) m
    (U : set (R_n R m))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) U x)
    (A : set (R_n R m)) (hA : measure_measurable (@euclidean_lebesgue_measure R m) A) :
  @current_open_total_density_action R h2 m m U hU
    (@euclidean_lebesgue_measure R m)
    (fun x => @CharacteristicFunction.value R (R_n R m) A x*:
      e_lambda (@coordinate_basis R m) (ord_tuple m))
    (@open_euclidean_characteristic_current R h2 m U hU A hA).
Proof.
move=> phi.
rewrite /open_euclidean_characteristic_current current_open_restriction_evaluation.
have hAction := @current_characteristic_density_action R h2 m m
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  A hA (e_lambda (@coordinate_basis R m) (ord_tuple m))
  (@current_open_test_extension R h2 m m U (fun _ => True) hU
    (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x)
    (fun _ _ => Logic.I) phi).
have hValues : (fun x => pairing
    (@CharacteristicFunction.value R (R_n R m) A x*:
      e_lambda (@coordinate_basis R m) (ord_tuple m))
    (@current_test_value R h2 m (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x) m
      (@current_open_test_extension R h2 m m U (fun _ => True) hU
        (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R m)) x)
        (fun _ _ => Logic.I) phi) x))=
    (fun x => pairing (@CharacteristicFunction.value R (R_n R m) A x*:
      e_lambda (@coordinate_basis R m) (ord_tuple m)) (@current_test_value R h2 m U hU m phi x)).
  apply: funext=> x; by rewrite current_open_test_extension_values.
by rewrite -hValues.
Qed.

(** Source for [current_open_total_density_restriction]: the
    same ambient density represents restriction to
    every original open source, supporting the
    integer chart step of 4.1.28, p. 386. *)
Lemma current_open_total_density_restriction (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (gamma : set (R_n R n) -> \bar R)
    (xi : R_n R n -> exterior_power (R_n R n) m)
    (T : @current_space R h2 n (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x) m) :
  @is_current_density_action R h2 n m gamma xi T ->
  @current_open_total_density_action R h2 n m U hU gamma xi
    (@current_open_restriction R h2 n m U (fun _ => True) hU
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x)
      (fun _ _ => Logic.I) T).
Proof.
move=> hT phi; rewrite current_open_restriction_evaluation.
have hI := hT (@current_open_test_extension R h2 n m U (fun _ => True) hU
  (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x)
  (fun _ _ => Logic.I) phi).
have hValues : (fun x => pairing (xi x)
    (@current_test_value R h2 n (fun _ => True)
      (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x) m
      (@current_open_test_extension R h2 n m U (fun _ => True) hU
        (fun x (_ : True) => norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x)
        (fun _ _ => Logic.I) phi) x))=
    (fun x => pairing (xi x) (@current_test_value R h2 n U hU m phi x)).
  apply: funext=> x; by rewrite current_open_test_extension_values.
by rewrite -hValues.
Qed.
