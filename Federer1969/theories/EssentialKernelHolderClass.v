(** Federer (1969), 5.2.8, p. 544, closing remark: "Combining the
    results of 5.2.7 with the above proposition (5) we find that if p is
    a positive integer, K is of class infinity and essentially
    homogeneous of degree p - m, chi has compact support and satisfies a
    Hölder condition, then chi * K is of class p."
    By 5.2.7, for each sequence of coordinate directions of length
    k < p, the iterated partial derivative of chi * K exists and equals
    chi * theta, where theta is the corresponding iterated partial
    derivative of K, of class infinity on R^m \ {0} and essentially
    homogeneous of degree p - m - k. If k < p - 1, then chi * theta is of
    class 1 by 5.2.7. If k = p - 1, then theta is essentially homogeneous
    of degree 1-m, and chi * theta is of class 1 by the argument of
    5.2.8(5). Hence chi * K is of class p. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates FiniteNormMetricPolish HomSpaceTopology HomSpaceNormTopology
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses
  NormDifferentialUP NormClassOneUP NormRegularity NormBoundedBilinearUP
  NormClassZeroWhole NormCompactFunctionBound NormHigherMultiPartialUP
  NormIteratedDirectionalUP RealPower EuclideanLebesgueDimensions
  EuclideanNormClosedBalls MetricClosedBalls PartialFunctionBasic
  MeasurableFunctionUP LocallyIntegrableVectorFieldUP
  ContinuousCompactFieldIntegral EssentialHomogeneityUP
  EssentialKernelConvolutionUP EssentialKernelLocalIntegral
  EssentialKernelConvolutionContinuity EssentialKernelFirstDifferentiation
  EssentialKernelIteratedDifferentiation EssentialKernelMultiPartialClass
  EssentialKernelOperatorConvolution KernelSphereVectorIntegral
  EssentialKernelHolderClassOne.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EssentialKernelHolderClass.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Hypotheses (hSepU : is_separable_normed_space hNU)
  (hSepV : is_separable_normed_space hNV) (hSepW : is_separable_normed_space hNW)
  (hCompleteU : is_complete_metric_space (real_norm_metric_space hNU))
  (hCompleteW : is_complete_metric_space (real_norm_metric_space hNW)).

(** Source for [essential_kernel_convolution_holder_class]: Federer
    5.2.8, p. 544, closing remark. Let p be a positive integer, let K be
    of class infinity on R^m \ {0} and essentially homogeneous of degree
    p - m, and let chi vanish outside B(0,r) and satisfy
    h_delta(chi) <= beta with 0 < delta < 1. Then the convolution chi * K
    of 5.2.7 is of class p. *)
Theorem essential_kernel_convolution_holder_class (f : X -> U) (K : X -> V)
    (g : X -> W) (p : nat) (r beta delta : R) :
  (0 < m)%N -> (0 < p)%N -> 0 <= r -> 0 < delta < 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  norm_class_all_orders hN hNV punctured K ->
  is_essentially_homogeneous_kernel N (p%:R - m%:R) K ->
  is_bilinear_kernel_convolution hNW B f K g ->
  norm_class hN hNW setT g p.
Proof.
move=> hDim hp hr hDelta01 hBeta hHolder hOff hK hHom hConv.
have [hDelta _] := andP hDelta01.
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
have hMeas := (continuous_euclidean_field_measurable_normed hNU hf0).1.
(* chi is bounded, being continuous with compact support *)
pose S := @metric_closed_ball R T 0 r.
have hCompact := @euclidean_norm_closed_ball_compact R m 0 r.
have [M [hM hNear]] := @norm_class_zero_compact_bounded R X U N NU hN hNU
  setT S f hCompact (fun _ _ => Logic.I) hf0.
have hEvery x : NU (f x) <= M.
  case: (pselect (S x))=> [hx|hx]; first exact: hNear x hx.
  have hFar : r < N x.
    rewrite ltNge; apply/negP=> hSmall; apply: hx.
    change (is_true (N (0 - x) <= r)).
    by rewrite sub0r (real_seminorm_negate hN.1).
  by rewrite (hOff x hFar) (real_seminorm_zero hNU.1); exact: ltW hM.
have hM0 : 0 <= M := ltW hM.
have hBB : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=> u v; rewrite mul1r.
have hDegree0 : 0 < m%:R + (p%:R - m%:R) :> R.
  by rewrite addrCA subrr addr0 ltr0n.
have hK0 := (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hLocal := essential_kernel_compact_norm_integral hNV hDim hDegree0 hK0 hHom.
have hG0 := essential_kernel_convolution_continuous hNU hDim hM0 hEvery hOff hBB
  hSepV hSepW hK0 hLocal hConv.
apply: (kernel_class_from_iterated_partials hNW hG0)=> nu hn.
pose s := [seq (@coordinate_basis R m) i | i <- nu].
have hSize : size s = size nu by rewrite /s size_map.
have hDs : ((size s)%:R : R) < m%:R + (p%:R - m%:R).
  by rewrite addrCA subrr addr0 ltr_nat hSize.
have [theta [q [hTheta [hThetaHom [hQ [_ hQWord]]]]]] :=
  essential_kernel_iterated_kernel hBB hDim hSepU hSepV hSepW hCompleteW hr hM0
    hEvery hOff hMeas hDs hK hHom hConv.
exists q; split; last exact hQWord.
case: (ltnP (size nu).+1 p)=> hlt.
- (* the degree of theta exceeds 1-m: 5.2.7 *)
  have hDeg1 : 1 < m%:R + (p%:R - m%:R - (size s)%:R) :> R.
    have h := hlt; rewrite -(ltr_nat R) -natr1 in h.
    rewrite hSize; move: h; move: ((size nu)%:R) (p%:R) (m%:R)=> a b c; lra.
  have [D [A [_ [hA _]]]] := essential_kernel_convolution_first_differentiation
    hDim hDeg1 hr hM0 hBB hEvery hOff hSepU hSepV hSepW hCompleteW hMeas
    hTheta hThetaHom hQ.
  by exists A.
- (* the degree of theta equals 1-m: the argument of 5.2.8(5) *)
  have hpn : p = (size nu).+1 by apply/eqP; rewrite eqn_leq hlt hn.
  have hDegEq : p%:R - m%:R - (size s)%:R = 1 - m%:R :> R.
    by rewrite hSize hpn -natr1; ring.
  rewrite hDegEq in hThetaHom.
  have hClass := essential_kernel_holder_class_one hB hPair hDim hr hDelta01
    hTheta hThetaHom hEvery hOff hBeta hHolder hSepU hSepV hSepW hCompleteU
    hCompleteW hQ.
  exact: (norm_class_firstP hN hNW _ q).1 hClass.
Qed.
End EssentialKernelHolderClass.

Section EssentialKernelHolderClassOperator.
Variable R : realType.
Variables m q : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R q).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation Z := (Hom Y Y).
Local Notation NZ := (hom_operator_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation hNZ := (hom_operator_norm_real_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation apply_operator := (fun (u : Y) (z : Z) => z u).

(** Source for [federer_5_2_8_class]: Federer 5.2.8, p. 544, closing
    remark, with K : R^m \ {0} -> Hom(R^q, R^q) for the Euclidean operator
    norm, chi : R^m -> R^q and the pairing <u, z> = z(u), where q is the
    dimension n-m in the book. If p is a positive integer, K is of class
    infinity and essentially homogeneous of degree p - m, and chi has
    compact support and satisfies the Hölder condition
    h_delta(chi) <= beta with 0 < delta < 1, then chi * K is of class p. *)
Theorem federer_5_2_8_class (K : X -> Z) (f : X -> Y) (g : X -> Y)
    (p : nat) (beta delta : R) :
  (0 < m)%N -> (0 < p)%N -> 0 < delta < 1 -> 0 <= beta ->
  (forall x y, NY (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (exists C : set (real_norm_metric_space hN), compact C /\
    forall x, ~ C x -> f x = 0) ->
  norm_class_all_orders hN hNZ (fun x : X => is_true (x != 0)) K ->
  is_essentially_homogeneous_kernel N (p%:R - m%:R) K ->
  is_bilinear_kernel_convolution hNY apply_operator f K g ->
  norm_class hN hNY setT g p.
Proof.
move=> hDim hp hDelta hBeta hHolder [C [hC hOff]] hK hHom hConv.
have hIdentity : norm_class_zero N N setT (fun x : X => x).
  apply: (@norm_continuous_whole_class_zero R X X N N hN hN (fun x => x)).
  by move=> x; exact: cvg_id.
have [radius [_ hRadius]] := @norm_class_zero_compact_bounded R X X N N hN hN
  setT C (fun x => x) hC (fun _ _ => Logic.I) hIdentity.
have hr : 0 <= Num.max radius 0 by rewrite le_max lexx orbT.
have hOutside x : Num.max radius 0 < N x -> f x = 0.
  move=> hx; apply: hOff=> hxC.
  have h := hRadius x hxC.
  by move: hx; rewrite gt_max=> /andP [hx _]; move: h; rewrite (lt_geF hx).
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@essential_kernel_convolution_holder_class R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair
  hSepY hSepZ hSepY hComplete hComplete f K g p (Num.max radius 0) beta delta
  hDim hp hr hDelta hBeta hHolder hOutside hK hHom hConv).
Qed.
End EssentialKernelHolderClassOperator.
