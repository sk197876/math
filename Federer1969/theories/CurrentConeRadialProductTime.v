(** Federer (1969), 4.3.14, p. 454. In the actual Cartesian
    product, integrate the degree-one time factor first. The signed
    swap of Federer 4.1.8, p. 361, verifies the ordinary integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  FiniteCoordinates ExteriorGrading ExteriorPowers FiniteExteriorPowers AlternatingPairing EuclideanOneCoordinate
  EuclideanLebesgueDimensions EuclideanCartesianMap EuclideanBlockCoordinates
  CurrentSpaces CurrentDomainTransport CurrentDomainTransportIdentity CurrentDegreeTransport
  CurrentPointEvaluation CurrentAmbientCartesianProduct CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianProductAction CurrentCartesianProductSwap
  CurrentCartesianSwapDomain CurrentCartesianSwapPushforward CurrentCartesianSwapTests
  CurrentCartesianSliceSealed CurrentCartesianSliceTestSealed CurrentCartesianSliceTestPairing
  CurrentCartesianVectorProduct PointMultivectorCurrentSealed
  MeasureUP MeasureSubsetIntegral SummableRealFunctionUP RealSubsetFiniteScale
  CurrentConeRadialProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialProductTime.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p j := (@current_space R h2 p (U p) (hU p) j).
Local Notation DT p j := (@current_test_space R h2 p (U p) (hU p) j).
Local Notation cv p j := (@current_value R h2 p (U p) (hU p) j).
Local Notation tv p j := (@current_test_value R h2 p (U p) (hU p) j).
Local Notation AB m p := (@euclidean_cartesian_set R m p (U m) (U p)).
Local Notation hAB m p := (@current_cartesian_domain_open R m p (U m) (U p) (hU m) (hU p)).
Local Notation CD m p j := (@current_space R h2 (m+p) (AB m p) (hAB m p) j).
Local Notation DP m p j := (@current_test_space R h2 (m+p) (AB m p) (hAB m p) j).
Local Notation VP m p j := (@current_test_value R h2 (m+p) (AB m p) (hAB m p) j).
Local Notation WP m p j := (@current_smooth_value R h2 (m+p) (AB m p) (hAB m p) j).
Local Notation CP m p j := (@current_value R h2 (m+p) (AB m p) (hAB m p) j).
Local Notation Prod m p i j := (@CartesianCurrentProduct.value R h2 m p i j (U m) (U p) (hU m) (hU p)).
Local Notation Slice m p i j := (@CartesianSlice.value R h2 m p i j (U m) (U p) (hU m) (hU p)).
Local Notation Top := (e_lambda (@coordinate_basis R 1) (ord_tuple 1)).
Local Notation Point y := (@PointMultivectorCurrent.value R h2 1 1 (U 1) (hU 1) y Logic.I Top).
Local Notation Ray := (@current_cone_positive_ray R h2).
Local Notation Pos := [set y : X 1 | 0 < euclidean_one_project y].
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation d := (1+k)%N.
Local Notation e := (addnC 1 k).
Local Notation tr psi := (@current_test_degree_transport R h2 (1+n) (AB 1 n) (hAB 1 n) d (k+1) e psi).
Local Notation swap psi := (@current_cartesian_swap_tests R h2 n 1 (k+1)%N
  (U n) (U 1) (hU n) (hU 1) (tr psi)).

(** Federer (1969), 4.1.8, p. 360, with its point action from
    4.1.9, p. 363. The parameter test is the actual Cartesian slice
    against the unit point multivector. *)
Definition current_cone_time_parameter_test y (theta : DP 1 n d) : DT n k :=
  Slice 1 n 1 k (Point y) theta.

Lemma current_cone_time_parameter_pairing y (theta : DP 1 n d) x
    (eta : exterior_power (X n) k) :
  pairing eta (tv n k (current_cone_time_parameter_test y theta) x) =
  pairing (@current_cartesian_vector_product R 1 n 1 k Top eta)
    (VP 1 n d theta (euclidean_block_join (y,x))).
Proof.
rewrite /current_cone_time_parameter_test
  (@CartesianSlice.laws R h2 1 n 1 k (U 1) (U n) (hU 1) (hU n)
    (Point y) theta x Logic.I eta)
  (@PointMultivectorCurrent.laws R h2 1 1 (U 1) (hU 1) y Logic.I).
exact: (@current_cartesian_slice_test_pairing R h2 1 n 1 k (U 1) (U n)
  (hU 1) (hU n) x Logic.I eta theta y Logic.I Top).
Qed.

Local Lemma current_cone_ray_product_swap_action (P : C 1 1) (Q : C n k) (theta : DP 1 n d) :
  cv 1 1 P (Slice n 1 k 1 Q (swap theta)) =
    (-1)^+k * CP 1 n d (Prod 1 n 1 k P Q) theta.
Proof.
have hSwap := @current_cartesian_product_swap R h2 n 1 (U n) (U 1) (hU n) (hU 1) k 1 Q P.
rewrite muln1 in hSwap.
have hValue := congr1 (fun F => CP 1 n d F theta) hSwap.
rewrite current_degree_transport_evaluation in hValue.
have hCast : esym (addnC k 1) = e := Prop_irrelevance _ _.
rewrite hCast in hValue.
have hPoint z (hz : AB n 1 z) := congr1 (fun a => WP n 1 (k+1)%N a z)
  (@current_cartesian_swap_tests_inclusion R h2 n 1 (k+1)%N (U n) (U 1) (hU n) (hU 1)
    (tr theta)).
have hAct := @current_cartesian_swap_action R h2 n 1 (U n) (U 1) (hU n) (hU 1) (k+1)%N
  (Prod n 1 k 1 Q P) (tr theta) (swap theta) hPoint.
rewrite hAct current_cartesian_product_action in hValue.
by rewrite current_value_scale in hValue.
Qed.

(** Federer (1969), 4.3.14, p. 454, and 4.1.8, pp. 360–362.
    Apply the ordinary positive-ray restriction to the reversed
    product and interchange the factors back at each positive time. *)
Lemma current_cone_ray_product_time_integral (Q : C n k) (theta : DP 1 n d) :
  is_measure_subset_integral Leb Pos
    (real_total_integrand (fun y => cv n k Q (current_cone_time_parameter_test y theta)))
    (CP 1 n d (Prod 1 n 1 k Ray Q) theta)%:E.
Proof.
pose b := Slice n 1 k 1 Q (swap theta).
pose a := (-1:R)^+k.
have hA : a * a = 1 by rewrite /a -signr_odd; case: odd; rewrite ?expr1 ?expr0 ?mulrNN mulr1.
have ha : a!=0 by apply/eqP=> h; move: hA; rewrite h mul0r=> /eqP; rewrite eq_sym oner_eq0.
have hI := @current_cone_positive_ray_action R h2 b.
have hE y : Pos y -> cv n k Q (current_cone_time_parameter_test y theta) =
    a * pairing Top (tv 1 1 b y).
  move=> _.
  have h := @current_cone_ray_product_swap_action (Point y) Q theta.
  rewrite (@PointMultivectorCurrent.laws R h2 1 1 (U 1) (hU 1) y Logic.I)
    current_cartesian_product_action in h.
  rewrite /b h /current_cone_time_parameter_test mulrA hA mul1r.
  reflexivity.
have h := @real_subset_integral_multiply_finite_scale R (X 1) Leb hLeb Pos _ _
  (cv 1 1 Ray b) a ha hE hI.
by rewrite /b current_cone_ray_product_swap_action mulrA hA mul1r in h.
Qed.
End CurrentConeRadialProductTime.
