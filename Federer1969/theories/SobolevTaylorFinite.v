(** Federer (1969), 5.2.4, pp. 537–538, the Sobolev ball estimate
    when all the differential lengths have finite square integral. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanCoordinateTopology EuclideanStiefelInnerSplitting EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanBallVolume InnerMetric InnerNorm InnerNormedTopology
  InnerProductUP HilbertFormCompactness RealNormUP NormMetric RealMetricBackground
  LinearBasis OrthonormalFamilies CoveringFamilyUP MetricClosedBalls AffineDilation
  ContinuousMultilinearUP NormClassOneUP NormHigherDifferentialUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  RestrictedAlmostEverywhere MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  SummableRealFunctionUP LebesgueScalarMeasure
  PartialFunctionBasic MeasurableFunctionUP BorelRegularMeasureUP ContinuousCommonPair BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct TopologicalBorel
  StieltjesSubstitution NormedStieltjesUP
  SobolevTaylorConstants SobolevTaylorAssembly SobolevTaylorPointwise
  SobolevTaylorPolynomial SobolevTaylorSegment SobolevTaylorMeasurability
  SobolevTaylorJoint SobolevTaylorTimeIntegral SobolevDerivativeLengthOnBall
  SobolevTaylorRemainderBound SobolevTaylorRemainderPointwise.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteSobolevTaylor.
Variables (R : realType) (m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hB).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variable Y : lmodType R.
Variable C : Y -> Y -> R.
Hypothesis hC : is_inner_product C.
Local Notation NY := (inner_norm hC).
Variables (b : X) (r : R).
Local Notation A := (metric_open_ball b r).
Local Notation mu := (measure_restrict L A).
Local Notation hm := (measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) A).
Local Notation T := (real_line_metric R).
Local Notation B := (@sobolev_taylor_time_domain R).
Local Notation nu := (measure_restrict (@lebesgue_scalar_measure R) B).
Local Notation M := (euclidean_unit_ball_volume R m * r^+m).

Variables Z : nat -> lmodType R.
Variable ev : forall i, {ffun 'I_i -> R_n R m} -> Hom (Z i) Y.
Variable ZN : forall i, Z i -> R.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variable f : R_n R m -> Y.
Variable D : forall i, R_n R m -> Z i.
Local Notation e := (@coordinate_basis R m).
Local Notation g := (fun i : nat =>
  @sobolev_derivative_length_on_ball R (R_n R m) Y (Z i)
    (@euclidean_inner_product R m) C hB hC m i e (@ev i) b r (D i)).
Local Notation F k := (fun (x : X) (t : T) =>
  k.+1%:R * (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R)) *
    ((1-t)^+k * g k.+1 (@affine_dilation R (R_n R m) b (1-t) x))).
Local Notation G k := (fun (x : X) (t : T) => if pselect (B t) then F k x t else 0).

(** Source for [sobolev_ball_norm_notation]: the same Euclidean open
    ball in Federer 5.2.4, p. 537, in distance and norm notation. *)
Lemma sobolev_ball_norm_notation r' :
  metric_open_ball b r' = [set x : X | NX (x-b) < r'].
Proof.
apply/seteqP; split=> x hx.
- change (is_true (mdist b x < r')) in hx.
  by rewrite inner_metric_distanceE
    (real_seminorm_subtract (inner_norm_real_norm hB).1 b x) in hx.
- change (is_true (mdist b x < r')).
  by rewrite inner_metric_distanceE
    (real_seminorm_subtract (inner_norm_real_norm hB).1 b x).
Qed.

(** Source for [sobolev_taylor_finite_square_integrals]: Federer 5.2.4,
    pp. 537–538, when all the displayed square integrals are finite.
    The representatives are tied to the exact higher-differential
    predicates, and the conclusion retains every printed coefficient. *)
Theorem sobolev_taylor_finite_square_integrals k (a : nat -> R) :
  0 < r -> (m < k.+1+k.+1)%N ->
  (forall i, (i <= k.+1)%N -> forall x, A x ->
    has_norm_higher_differential NX ev ZN A f i x (D i x)) ->
  (forall i, (i <= k.+1)%N -> norm_class_zero NX (@ZN i) A (D i)) ->
  (forall i, 0 <= a i) ->
  (forall i, (i <= k.+1)%N -> is_measure_subset_integral L A
    (real_total_integrand (fun x => (g i x)^+2)) ((a i)^+2)%:E) ->
  NY (f b) <= \sum_(i < k.+2) (2*k.+1%:R) * sobolev_taylor_coefficient m i r * a i.
Proof.
move=> hr hm2 hD hClass ha hi.
have hHr i (hi' : (i <= k.+1)%N) : is_borel_function (g i).
  exact: (@sobolev_derivative_length_on_ball_borel R (R_n R m) Y (Z i) _ C
    hB hC m i e (@ev i) (@ZN i) (hZ i) b r (D i) (hClass i hi')).
have hGCont i (hi' : (i <= k.+1)%N) x :
    A x -> {for x, continuous (g i)}.
  exact: (@sobolev_derivative_length_on_ball_continuous R (R_n R m) Y (Z i) _ C
    hB hC m i e (@ev i) (@ZN i) (hZ i) b r (D i) (hClass i hi') x).
have hGnonneg i x : 0 <= g i x.
  exact: sobolev_derivative_length_on_ball_nonnegative.
have hBorelSpace E : borel_set E -> measure_measurable L E.
  exact: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
    (euclidean_lebesgue_borel_regular R m)).
have hMeasBall r' : measure_measurable L (metric_open_ball b r').
  exact: hBorelSpace _ (open_borel_set (metric_open_ball_open b r')).
have hBorelRestricted E : borel_set E -> measure_measurable mu E.
  by move=> hE; apply: measure_restrict_measurable; apply: hBorelSpace.
have hMass : L A = M%:E.
  rewrite sobolev_ball_norm_notation.
  exact (@euclidean_ball_measure R m b r hr).
have hMass' : mu setT = M%:E.
  by rewrite /measure_restrict setIT.
have hNormG i (hle : (i <= k.+1)%N) :
    is_measure_measurable_function mu (partial_function_total
      (fun x => (g i x : real_norm_metric_space (scalar_absolute_value_norm R)))).
  exact: (@sobolev_borel_scalar_norm_measurable R X mu hm hBorelRestricted (g i) (hHr i hle)).
have hSqMeas i (hle : (i <= k.+1)%N) :
    is_measure_measurable_function L (real_total_integrand (fun x => (g i x)^+2)).
  apply: (@sobolev_borel_scalar_integrand_measurable R X L
    (euclidean_lebesgue_is_measure R m) hBorelSpace).
  have hEq : (fun x : X => ((g i x)^+2 : T)) = (fun x : X => (g i x * g i x : T)).
    by apply: funext=> x; rewrite expr2.
  rewrite hEq; exact: borel_finite_real_product (hHr i hle) (hHr i hle).
have hTaylorAt i x y (hle : (i <= k.+1)%N) : A x -> NX y <= r ->
    NY (((i`!)%:R)^-1 *: @ev i [ffun _ : 'I_i => y] (D i x)) <=
    (r^+i / Num.sqrt ((i`!)%:R : R)) * g i x.
  move=> hx hy.
  rewrite (@sobolev_derivative_length_on_ballE R (R_n R m) Y (Z i) _ C
    hB hC m i e (@ev i) b r (D i) x hx).
  exact: (@sobolev_taylor_coefficient_on_ball R (R_n R m) Y _ C hB hC m e
    (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)
    Z ev ZN hZ A f i x y (D i x) r (hD i hle x hx) hy).
have hPolynomial (i : 'I_k.+1) : exists c : R,
    is_measure_integral mu (real_total_integrand (fun x =>
      (r^+i / Num.sqrt ((i`!)%:R : R)) * g i x)) c%:E /\
    c <= (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * a i.
  have hle : (i <= k.+1)%N := ltnW (ltn_ord i).
  have hI := (restricted_integral_zero_extension_iff (euclidean_lebesgue_is_measure R m)
    _ ((a i)^+2)%:E (hMeasBall r)).2 (hi i hle).
  exact: (@sobolev_taylor_integrated_polynomial_majorant R X mu hm (g i)
    M r (a i) i hMass' (ltW hr) (ha i) (hGnonneg i) (hNormG i hle) hI).
pose cP (i : 'I_k.+1) := projT1 (cid (hPolynomial i)).
have hP i := projT2 (cid (hPolynomial i)).
have hSegIntegral (x : X) : exists c : R, A x ->
    has_normed_stieltjes_integral (fun t : R^o => `|t|) (F k x) id 0 1 c /\
    is_measure_integral nu (real_total_integrand (G k x)) c%:E.
  case: (pselect (A x))=> hx; last by exists 0=> hx'; exfalso; exact: hx hx'.
  have [c hc] := @sobolev_taylor_joint_majorant_segment R m k b r (g k.+1)
    x hx (hGCont k.+1 (leqnn _)).
  by exists c.
pose rem x := projT1 (cid (hSegIntegral x)).
have hRem x := projT2 (cid (hSegIntegral x)).
have hSlice (t : T) : is_measure_measurable_function mu
  (partial_function_total (fun x : X => (g k.+1 (@affine_dilation R (R_n R m) b (1-t) x)
    : real_norm_metric_space (scalar_absolute_value_norm R)))).
  apply: (@sobolev_borel_scalar_norm_measurable R X mu hm hBorelRestricted).
  apply: (borel_function_composition _ (hHr k.+1 (leqnn _))).
  apply: continuous_borel_function.
  have hPair : continuous (fun x : X => (x,t)).
    apply: (@continuous_common_domain_pair X X T (@id X) (fun _ => t)).
    - by move=>x; exact: cvg_id.
    - exact: cst_continuous.
  move=>x; exact: continuous_comp (hPair x)
    (@sobolev_affine_segment_continuous R (R_n R m) _ hB b (x,t)).
have hSpaceBound : exists c : R,
    is_measure_integral mu (real_total_integrand rem) c%:E /\
    0 <= c <= (k.+1%:R / (k.+1%:R-m%:R/2)) *
      (Num.sqrt M * (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R)) * a k.+1).
  have hJoint := @sobolev_taylor_joint_majorant_measurable R m k b r (g k.+1)
    hr (hHr k.+1 (leqnn _)).
  have hBall r' : measure_measurable L [set x : X | NX (x-b) < r'].
    by rewrite -sobolev_ball_norm_notation; exact: hMeasBall.
  pose S := [set x : X | NX (x-b) < r].
  have hSA : S = A := esym (sobolev_ball_norm_notation r).
  rewrite -hSA.
  apply: (@sobolev_taylor_remainder_bound R m k b r M (a k.+1) (g k.+1) rem
    hr hm2 (ha _) _ hBall (hSqMeas _ (leqnn _)) (hGnonneg _) _).
  - by rewrite -/S hSA.
  - move=>t _; by rewrite -/S hSA; exact: hSlice.
  - by rewrite -/S hSA; exact: hi _ (leqnn _).
  - move: hJoint; by rewrite -/S hSA.
  - move=> x; rewrite -/S hSA; by move=>hx; exact: (hRem x hx).2.
have [cR [hIR /andP [_ hRBound]]] := hSpaceBound.
have hPoint : measure_almost_everywhere mu
    [set x | NY (f b) <=
      (\sum_(i < k.+1) (r^+i / Num.sqrt ((i`!)%:R : R)) * g i x) + rem x].
  apply/restricted_almost_everywhere_iff.
  apply: (@measure_almost_everywhere_mono R X L (euclidean_lebesgue_is_measure R m) setT _ _
    (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R m)))=>x _ hx.
  have hx' : NX (x-b) < r by move:hx; rewrite sobolev_ball_norm_notation.
  have hx'' : NX (b-x) <= r.
    by rewrite (real_seminorm_subtract (inner_norm_real_norm hB).1 b x); exact: ltW hx'.
  have hEnd : x+(b-x) = b by rewrite addrC subrK.
  rewrite -{1}hEnd.
  apply: (@sobolev_taylor_pointwise_bound R (R_n R m) Y NX NY
    (inner_norm_real_norm hB) (inner_norm_real_norm hC) Z ev ZN hZ A f D x (b-x)
    k (fun i => (r^+i / Num.sqrt ((i`!)%:R : R)) * g i x) (F k x) (rem x)
    hD (hClass k.+1 (leqnn _)) _ _ _ (hRem x hx).1).
  - move=>t ht; rewrite -sobolev_affine_segment_direction sobolev_ball_norm_notation.
    exact: sobolev_affine_segment_in_ball ht hx'.
  - by move=>i; exact: hTaylorAt i x (b-x) (ltnW (ltn_ord i)) hx hx''.
  - move=>t ht.
    have hAt : A (@affine_dilation R (R_n R m) b (1-t) x).
      rewrite sobolev_ball_norm_notation; exact: sobolev_affine_segment_in_ball ht hx'.
    rewrite -sobolev_affine_segment_direction.
    pose y := @affine_dilation R (R_n R m) b (1-t) x.
    pose z := @ev k.+1 [ffun _ : 'I_k.+1 => b-x] (D k.+1 y).
    have hTaylorTop := hTaylorAt k.+1 y (b-x) (leqnn _) hAt hx''.
    exact (@sobolev_taylor_remainder_pointwise R Y C hC k t
      (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R)) (g k.+1 y) z (andP ht).2 hTaylorTop).
exact: (@sobolev_taylor_assemble_integral_bounds R X mu hm m k r (NY (f b)) cR a cP
  (fun i x => (r^+i / Num.sqrt ((i`!)%:R : R)) * g i x) rem
  hr hm2 ha hMass' (fun i => (hP i).1) hIR hPoint (fun i => (hP i).2) hRBound).
Qed.
End FiniteSobolevTaylor.
