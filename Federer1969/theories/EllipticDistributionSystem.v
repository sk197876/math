(** Federer (1969), 5.2.6, p. 540. The weak equation
    for the distributions uses the original compact test space
    and the coordinate coefficients of the elliptic form. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanRankOneInner InnerMetric InnerNorm HilbertFormCompactness
  SymmetricForms RealNormUP NormDifferentialUP Distributions
  EuclideanLebesgueDimensions MeasureSubsetIntegral SummableRealFunctionUP
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticDistributionSystem.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hx := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hx).
Local Notation GY := (@scalar_absolute_value_norm R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hx) U x.
Local Notation E := (@distribution_smooth_space R X R^o _ _ GX GY U hU).
Local Notation ev := (@distribution_smooth_value R X R^o _ _ GX GY U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o _ _ GX GY U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o _ _ GX GY U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o _ _ GX GY U hU).
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GY U hU).
Local Notation DD := (@distribution_space R X R^o _ _ GX GY U hU).
Local Notation dv := (@distribution_value R X R^o _ _ GX GY U hU).
Local Notation tv := (@distribution_test_value R X R^o _ _ GX GY U hU).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation diff i := (@distribution_directional_derivative
  R X R^o _ _ GX GY U hU E ev hE D hD (e i)).
Local Notation diff_test i := (@distribution_test_directional_derivative
  R X R^o _ _ GX GY U hU E ev hE D hD (e i)).
Local Notation basis i j := (euclidean_rank_one_hom (e i) (v j)).

(** Source for [is_elliptic_distributional_equation]: Federer
    5.2.6, p. 540, first display. A test vector is supplied
    as its finite family of scalar component tests. *)
Definition is_elliptic_distributional_equation (A : S_m H R^o 2)
    (T : 'I_k -> DD) :=
  forall theta : 'I_k -> DT,
    \sum_(i < m) \sum_(j < k) \sum_(p < m) \sum_(q < k)
      elliptic_form_value A (basis i j) (basis p q) *
      dv (diff p (T q)) (diff_test i (theta j)) = 0.

(** Source for [has_elliptic_distributional_gradient_bound]:
    Federer 5.2.6, p. 540, second display. All coordinate
    derivatives share a single bound on the square-sum norm
    of the array of scalar tests. *)
Definition has_elliptic_distributional_gradient_bound (T : 'I_k -> DD)
    (M : R) :=
  0 <= M /\
  forall w : 'I_m -> 'I_k -> DT, exists t : R,
    0 <= t /\
    is_measure_subset_integral (@euclidean_lebesgue_measure R m)
      [set x : inner_metric_space hx | U x]
      (real_total_integrand (fun x => \sum_(i < m) \sum_(j < k) (tv (w i j) x)^+2))
      (t^+2)%:E /\
    \sum_(i < m) \sum_(j < k) dv (diff i (T j)) (w i j) <= M*t.
End EllipticDistributionSystem.
