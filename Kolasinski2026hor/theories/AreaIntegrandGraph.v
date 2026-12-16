(** MK2, Remark 7.3. Definition 7.2 is the nonparametric integrand
    associated with area, by Federer 5.1.1 and 5.1.9. Its value is
    the top Jacobian of the linear graph map. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanLinearMaps EuclideanBlockLinearMaps
  ExteriorFrameUnitNorm FiniteExteriorPowers EuclideanTopExteriorVolume EuclideanLinearJacobian
  ParametricAreaIntegrand NonparametricAreaIntegrand.
From MK2 Require Import AreaIntegrand.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [mk2_7_3_area_nonparametric]: MK2, Remark 7.3,
    with the actual nonparametric integrand of Federer 5.1.9. *)
Theorem mk2_7_3_area_nonparametric (R : realType) m n
    (z : R_n R (m+n)) (L : Hom (R_n R m) (R_n R n)) :
  nonparametric_integrand (@parametric_area_integrand R (m+n) m) z L =
  mk2_7_2_area_integrand L.
Proof. exact: nonparametric_area_integrandE. Qed.

(** Source for [mk2_7_3_area_graph_jacobian]: MK2, Remark 7.3,
    and Federer 5.1.9. Evaluation on the unit top word gives
    the top graph Jacobian of Federer 3.2.1. *)
Corollary mk2_7_3_area_graph_jacobian (R : realType) m n
    (L : Hom (R_n R m) (R_n R n)) :
  mk2_7_2_area_integrand L = euclidean_linear_jacobian m
    (@euclidean_first_injection_map R m n +
      hom_comp (@euclidean_last_injection_map R m n) L).
Proof.
rewrite -(mk2_7_3_area_nonparametric (0 : R_n R (m+n)) L).
by rewrite /nonparametric_integrand /parametric_integrand_on_maps /parametric_area_integrand
  euclidean_top_exterior_volume_scale euclidean_top_product_unit_norm mulr1.
Qed.
