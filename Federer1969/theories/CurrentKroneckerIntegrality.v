(** Federer (1969), 4.3.20, p. 463. The Kronecker index of
    integral factors is an integer. In ambient dimension zero
    the product of the two unit point currents has index one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ZeroDimensionalCoefficients
  CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportIdentity CurrentSupportExtensionality
  CurrentAmbientCartesianProduct CurrentAmbientRectifiableProduct CurrentEuclideanLinearSmooth
  CurrentDirac CurrentProperSupport CurrentPushforwardSealed CurrentPushforwardCongruence CurrentPushforwardDirac
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions RectifiableIntegerScale VitaliNonmeasurableSet
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentPoint SimplexCubeProductCurrent
  CurrentIntersectionMaps CurrentKroneckerConstancy CurrentKroneckerIntegerCoefficient CurrentKroneckerProductIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerIntegrality.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation d n := (n+n)%N.
Local Notation X n := (R_n R n).
Local Notation N n := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full n := (@setT (X n)).
Local Notation hFull n := (fun x : X n => fun _ : True => @norm_full_domain_interior R (X n) (N n) x).
Local Notation C n k := (@current_space R h2 n (Full n) (hFull n) k).
Local Notation supp n k := (@current_support R h2 n (Full n) (hFull n) k).
Local Notation Rect n k := (@is_rectifiable_current R h2 n (Full n) (hFull n) k).
Local Notation Integral n k := (@is_integral_current R h2 n (Full n) (hFull n) k).
Local Notation f n := (@current_intersection_difference R n).
Local Notation hf n := (@current_euclidean_linear_smooth R (d n) n (f n) (Full (d n)) (hFull (d n))).
Local Notation range n := (fun (_ : X (d n)) (_ : True) => (Logic.I : True)).
Local Notation Proper n P := (@is_current_proper_on_support R h2 (d n) n n
  (Full (d n)) (hFull (d n)) (Full n) P (f n) (range n)).
Local Notation image n P hp := (@CurrentPushforward.value R h2 (d n) n n
  (Full (d n)) (Full n) (hFull (d n)) (hFull n) P (f n) (range n) (hf n) hp).
Local Notation Product n k l S T := (@current_ambient_cartesian_product R h2 n n k l S T).
Local Notation Pair n k l e S T := (@current_degree_transport R h2 (d n) (Full (d n)) (hFull (d n))
  (k+l)%N n e (Product n k l S T)).
Local Notation E n := (@euclidean_fundamental_current R h2 n).

Local Lemma rectifiable_transport n p q (e : p=q) (Q : C n p) :
  Rect n p Q -> Rect n q (@current_degree_transport R h2 n (Full n) (hFull n) p q e Q).
Proof. by case: q /e; rewrite current_degree_transport_identity. Qed.

(** Source for [federer_4_3_20_kronecker_integral]: the
    integer assertion of Federer 4.3.20, p. 463, by the
    compact rectifiable product and image, the signed
    multiplicities in 4.1.28, pp. 385–386, and the
    degree-zero convention in 4.1.7, p. 357. *)
Theorem federer_4_3_20_kronecker_integral n k l (e : (k+l=n)%N)
    (S : C n k) (T : C n l) c (hp : Proper n (Pair n k l e S T)) :
  Integral n k S -> Integral n l T ->
  @is_current_kronecker_product_index R h2 n l (Pair n k l e S T) hp c -> @real_integers R c.
Proof.
move=> hS hT hc.
have hP := @current_ambient_product_rectifiable R h2 n n k l S T
  (integral_current_is_rectifiable hS) (integral_current_is_rectifiable hT).
pose P := Pair n k l e S T.
have hR := @rectifiable_transport (d n) (k+l)%N n e (Product n k l S T) hP.
pose Q := image n P hp.
have [K hK] := @current_kronecker_subtraction_rectifiable R h2 n P hp hR.
have hSign : @real_integers R ((-1:R)^+l).
  rewrite -signr_odd; case: (odd l).
  - rewrite expr1; exists (-1)%Z; by rewrite mulrN1z.
  rewrite expr0; exists 1%Z; by rewrite mulr1z.
pose Signed := (-1:R)^+l *: Q.
have hSigned : Rect n n Signed.
  exists K; exact: (@rectifiable_current_integer_scale R h2 n n (Full n) (hFull n) K Q _ hSign hK).
have hOff : ~ supp n n (Signed-c*:E n) 0 := hc.
have hCoefficient i (A : C i i) a : Rect i i A -> ~ supp i i (A-a*:E i) 0 -> @real_integers R a.
  case: i A=> [|j] A hA hOffA.
  - exact: (@current_kronecker_rectifiable_coefficient_zero R h2 A 0 a hA hOffA).
  exact: (@current_kronecker_rectifiable_coefficient_positive R h2 j A 0 a hA hOffA).
exact: (@hCoefficient n Signed c hSigned hOff).
Qed.

(** Source for [current_kronecker_zero_unit_index]: the ambient
    dimension zero convention for \(E^n\) in 4.1.7, p. 357,
    gives index one for the two unit point currents. The cycle-vanishing
    conclusion of Federer 4.3.20, p. 463, uses positive ambient
    dimension. *)
Theorem current_kronecker_zero_unit_index
    (hp : Proper 0%N (Product 0%N 0%N 0%N (E 0%N) (E 0%N))) c :
  @is_current_kronecker_product_index R h2 0%N 0%N
    (Product 0%N 0%N 0%N (E 0%N) (E 0%N)) hp c -> c = 1.
Proof.
move=> hc.
have eE : Product 0%N 0%N 0%N (E 0%N) (E 0%N) = E 0%N.
  rewrite !euclidean_fundamental_current_point -!simplex_cube_current_zero.
  exact: (@simplex_cube_current_product R h2 0%N 0%N).
have eP : Product 0%N 0%N 0%N (E 0%N) (E 0%N) =
    @dirac_current R h2 0%N (Full 0%N) (hFull 0%N) 0.
  by rewrite eE euclidean_fundamental_current_point.
have eQ : image 0%N (Product 0%N 0%N 0%N (E 0%N) (E 0%N)) hp = E 0%N.
  pose D := @dirac_current R h2 0%N (Full 0%N) (hFull 0%N) 0.
  pose hD := @current_point_support_proper R h2 0%N 0%N (Full 0%N) (Full 0%N)
    (hFull 0%N) 0 Logic.I (f 0%N) (range 0%N).
  rewrite (@current_pushforward_current_congruence R h2 0%N 0%N 0%N
    (Full 0%N) (Full 0%N) (hFull 0%N) (hFull 0%N) (f 0%N) (range 0%N) (hf 0%N)
    (Product 0%N 0%N 0%N (E 0%N) (E 0%N)) D hp hD eP).
  rewrite (@current_pushforward_dirac R h2 0%N 0%N (Full 0%N) (Full 0%N)
    (hFull 0%N) (hFull 0%N) 0 Logic.I (f 0%N) (range 0%N) (hf 0%N)).
  by rewrite (zero_coordinate_vector (f 0%N 0)) euclidean_fundamental_current_point.
apply: (@current_kronecker_local_coefficient_unique R h2 0%N (E 0%N) 0 c 1).
- by move: hc; rewrite /is_current_kronecker_product_index expr0 scale1r eQ.
rewrite scale1r subrr.
exact: ((@current_empty_support_iff_zero R h2 0%N 0%N (Full 0%N) (hFull 0%N) 0).2 erefl 0).
Qed.
End CurrentKroneckerIntegrality.
