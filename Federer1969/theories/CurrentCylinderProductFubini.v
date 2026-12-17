(** Federer (1969), 4.3.15, p. 455. The real coefficient
    integrals of the time product come from the original
    Cartesian test action in each order. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct EuclideanCartesianMap ExteriorGrading
  AlternatingForms AlternatingZero AlternatingPairing
  CurrentSpaces CurrentDirac CurrentDiracDensity CurrentDegreeTransport
  CurrentDensityAction CurrentConstantDensity CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianProductAction
  CurrentCartesianProductSwap CurrentCartesianSwapDomain
  CurrentCartesianSwapPushforward CurrentCartesianSwapTests
  CurrentCartesianSliceSealed CurrentCartesianSliceTestSealed SmoothTestEvaluation
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderProductFubini.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X n := (R_n R n).
Local Notation U n := (fun _ : X n => True).
Local Notation hU n := (fun (x : X n) (_ : True) =>
  @norm_full_domain_interior R (X n) (inner_norm
    (@euclidean_inner_productP R n)) x).
Local Notation C n j := (@current_space R h2 n (U n) (hU n) j).
Local Notation DX n j := (@current_test_space R h2 n (U n) (hU n) j).
Local Notation atX n j := (@current_value R h2 n (U n) (hU n) j).
Local Notation valX n j := (@current_test_value R h2 n (U n) (hU n) j).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation One := (@current_scalar_multivector_unit R 1).

(** Source for [current_cylinder_time_measure]: the factor
    L^1 in Federer 4.3.15, p. 455, as a scalar current via
    the integration construction of 4.1.7, p. 356. *)
Definition current_cylinder_time_measure : C 1 0 :=
  @current_constant_density R h2 1 0 One.

(** Source for [current_cylinder_time_measure_action]: the
    scalar zero-current L^1 used in 4.3.15, p. 455, tests
    against the original Lebesgue integral of 2.6.5,
    pp. 119–120. *)
Lemma current_cylinder_time_measure_action (psi : DX 1 0) :
  is_measure_integral Leb (real_total_integrand
    (fun z => zero_form_value (valX 1 0 psi z)))
    (atX 1 0 current_cylinder_time_measure psi)%:E.
Proof.
have hI := @current_constant_density_action R h2 1 0 One psi.
have he : (fun z => pairing One (valX 1 0 psi z)) =
    (fun z => zero_form_value (valX 1 0 psi z)).
  by apply: funext=> z; rewrite current_scalar_multivector_unit_pairing.
by rewrite he in hI.
Qed.

Variables n j : nat.
Local Notation AA m k := (@euclidean_cartesian_set R m k (U m) (U k)).
Local Notation hAA m k := (@current_cartesian_domain_open R m k
  (U m) (U k) (hU m) (hU k)).
Local Notation CD m k d := (@current_space R h2 (m+k) (AA m k) (hAA m k) d).
Local Notation DT m k d := (@current_test_space R h2 (m+k) (AA m k) (hAA m k) d).
Local Notation atD m k d := (@current_value R h2 (m+k) (AA m k) (hAA m k) d).
Local Notation valD m k d := (@current_test_value R h2 (m+k) (AA m k) (hAA m k) d).
Local Notation smD m k d := (@current_smooth_value R h2 (m+k) (AA m k) (hAA m k) d).
Local Notation hDE m k d := (@current_smooth_space_laws R h2 (m+k)
  (AA m k) (hAA m k) d).
Local Notation Prod m k a b := (@CartesianCurrentProduct.value R h2 m k a b
  (U m) (U k) (hU m) (hU k)).
Local Notation Slice m k a b := (@CartesianSlice.value R h2 m k a b
  (U m) (U k) (hU m) (hU k)).
Local Notation delta z := (@dirac_current R h2 1 (U 1) (hU 1) z).

(** Source for [current_cylinder_parameter_test]: the
    point-inclusion test in 4.1.8, p. 362, evaluated at the
    time parameter of Federer 4.3.15, p. 455. *)
Definition current_cylinder_parameter_test (z : X 1) (phi : DT 1 n j) :=
  Slice 1 n 0 j (delta z) phi.

Local Notation e := (esym (addnC j 0)).
Local Notation Tr phi := (@current_test_degree_transport R h2 (1+n)
  (AA 1 n) (hAA 1 n) j (j+0) e phi).
Local Notation Reverse phi := (@current_cartesian_swap_tests R h2 n 1 (j+0)%N
  (U n) (U 1) (hU n) (hU 1) (Tr phi)).

(** The signed swap in Federer 4.1.8, p. 361, has sign one
    when the time factor has degree zero. *)
Local Lemma cylinder_zero_product_swap_action (S : C 1 0)
    (T : C n j) (phi : DT 1 n j) :
  atD 1 n j (Prod 1 n 0 j S T) phi =
    atX 1 0 S (Slice n 1 j 0 T (Reverse phi)).
Proof.
have hSwap := @current_cartesian_product_swap R h2 n 1
  (U n) (U 1) (hU n) (hU 1) j 0 T S.
rewrite muln0 expr0 scale1r in hSwap.
have hValue := congr1 (fun P => atD 1 n j P phi) hSwap.
rewrite current_degree_transport_evaluation in hValue.
have hRaw z (hz : AA n 1 z) := congr1 (fun psi => smD n 1 (j+0)%N psi z)
  (@current_cartesian_swap_tests_inclusion R h2 n 1 (j+0)%N
    (U n) (U 1) (hU n) (hU 1) (Tr phi)).
have hAction := @current_cartesian_swap_action R h2 n 1
  (U n) (U 1) (hU n) (hU 1) (j+0)%N (Prod n 1 j 0 T S)
  (Tr phi) (Reverse phi) hRaw.
rewrite hAction current_cartesian_product_action in hValue.
exact: esym hValue.
Qed.

(** Source for [current_cylinder_product_time_integral]: the
    scalar translation integral of Federer 4.3.15, p. 455,
    follows from interchange of the factors in 4.1.8,
    pp. 360–362, as used in 4.1.18, p. 374. *)
Lemma current_cylinder_product_time_integral (T : C n j) (phi : DT 1 n j) :
  is_measure_integral Leb (real_total_integrand
    (fun z => atX n j T (current_cylinder_parameter_test z phi)))
    (atD 1 n j (Prod 1 n 0 j current_cylinder_time_measure T) phi)%:E.
Proof.
rewrite cylinder_zero_product_swap_action.
have hI := current_cylinder_time_measure_action (Slice n 1 j 0 T (Reverse phi)).
have he z :
    atX n j T (current_cylinder_parameter_test z phi) =
    zero_form_value (valX 1 0 (Slice n 1 j 0 T (Reverse phi)) z).
  rewrite /current_cylinder_parameter_test -(@current_cartesian_product_action R h2 1 n
    0 j (U 1) (U n) (hU 1) (hU n) (delta z) T phi).
  by rewrite cylinder_zero_product_swap_action dirac_current_evaluation.
by rewrite (funext he).
Qed.

(** Source for [current_cylinder_product_integrated_test]: the
    integrated test in Federer 4.3.15, p. 455, follows by
    reading the same Cartesian test action of 4.1.8,
    p. 360, first in the time variable. *)
Lemma current_cylinder_product_integrated_test
    (phi : DT 1 n j) x (eta : exterior_power (X n) j) :
  is_measure_integral Leb (real_total_integrand
    (fun z => pairing eta (valX n j (current_cylinder_parameter_test z phi) x)))
    (pairing eta (valX n j (Slice 1 n 0 j current_cylinder_time_measure phi) x))%:E.
Proof.
pose psi := @CartesianSliceTest.value R h2 1 n (U 1) (U n) (hU 1) (hU n)
  0 j x Logic.I eta phi.
have hVal := @CartesianSlice.laws R h2 1 n 0 j (U 1) (U n) (hU 1) (hU n)
  current_cylinder_time_measure phi x Logic.I eta.
rewrite hVal.
have he z : pairing eta (valX n j (current_cylinder_parameter_test z phi) x) =
    zero_form_value (valX 1 0 psi z).
  rewrite /current_cylinder_parameter_test
    (@CartesianSlice.laws R h2 1 n 0 j (U 1) (U n) (hU 1) (hU n)
      (delta z) phi x Logic.I eta).
  by rewrite dirac_current_evaluation.
rewrite (funext he).
exact: current_cylinder_time_measure_action.
Qed.
End CurrentCylinderProductFubini.
