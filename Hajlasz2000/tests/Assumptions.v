(** Assumptions audit of the principal theorems of Hajlasz2000. The only
    axioms allowed are boolp.propositional_extensionality,
    boolp.functional_extensionality_dep and
    boolp.constructive_indefinite_description. *)

(** Blueprint sections 2 and 3: means on balls, Lebesgue points and
    the pointwise inequality. *)
From Hajlasz2000 Require Import HajlaszBallMeans HajlaszLebesguePoints
  HajlaszPointwise.

Print Assumptions hajlasz_ball_poincare.
Print Assumptions hajlasz_ball_mean_compare.
Print Assumptions hajlasz_lp_lebesgue_points.
Print Assumptions hajlasz_lebesgue_point_mean.
Print Assumptions hajlasz_mean_telescoping.
Print Assumptions hajlasz_pointwise_inequality.

(** Blueprint sections 4 and 5: the sets E_t and Theorem 12, first
    assertion. *)
From Hajlasz2000 Require Import HajlaszMaximal HajlaszLipschitzSets.

Print Assumptions hajlasz_maximal_closed.
Print Assumptions hajlasz_maximal_finite_ae.
Print Assumptions hajlasz_theorem_12_closed_sets.

(** Blueprint section 6: the area formula on the pieces and the passage
    to the limit. *)
From Hajlasz2000 Require Import HajlaszAreaFormula.

Print Assumptions hajlasz_area_piece.
Print Assumptions hajlasz_area_piece_jacobian.
Print Assumptions hajlasz_area_assembly.
Print Assumptions hajlasz_area_signed.

(** Blueprint section 6: the agreement of the Jacobians and Theorem 12,
    second assertion. *)
From Hajlasz2000 Require Import HajlaszJacobianAgreement HajlaszTheorem12Area.

Print Assumptions hajlasz_jacobian_agreement.
Print Assumptions hajlasz_theorem_12_area_nonnegative.
Print Assumptions hajlasz_theorem_12_area_summable.
